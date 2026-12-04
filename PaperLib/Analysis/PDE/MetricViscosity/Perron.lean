/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MetricViscosity.Comparison
public import PaperLib.Topology.Semicontinuity.Envelope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Perron Existence for Metric Hamilton–Jacobi Equations

Perron's method for metric viscosity solutions of `∂_t u + H(|\nabla u|) = 0` and
`∂_t u - H(|\nabla u|) = 0` in complete geodesic spaces under `ContinuousOn H (Ici 0)` and
Lipschitz initial data `u₀`, without convexity, monotonicity, coercivity, or `H 0 = 0`.

## Main declarations

- **Lipschitz time barriers**:
  `PaperLib.MetricViscosity.isMetricViscositySubsolution_sub_mul_time`,
  `PaperLib.MetricViscosity.isMetricViscositySupersolution_add_mul_time`.
- **Supremum stability under upper semicontinuous envelopes**:
  `PaperLib.MetricViscosity.isMetricViscositySubsolution_uscEnvelope_of_sSup`.
- **Perron subsolution family and envelope**:
  `PaperLib.MetricViscosity.metricPerronSubsolution`,
  `PaperLib.MetricViscosity.metricPerronSubsolution_def`,
  `PaperLib.MetricViscosity.metricPerronSup`,
  `PaperLib.MetricViscosity.metricPerronSup_def`,
  `PaperLib.MetricViscosity.uscEnvelope_metricPerronSup_eqOn`,
  `PaperLib.MetricViscosity.isMetricViscositySupersolution_lscEnvelope_metricPerronSup`.
- **General continuous-Hamiltonian well-posedness**:
  `PaperLib.MetricViscosity.existsUnique_isMetricViscositySolution`,
  `PaperLib.MetricViscosity.existsUnique_isNegativeMetricViscositySolution`.
- **Non-convex continuous Hamiltonian witness**:
  `PaperLib.MetricViscosity.exists_isMetricViscositySolution_sin`.

## References

- M. Bardi and I. Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of
  Hamilton-Jacobi-Bellman Equations*, Birkhäuser Boston, 1997, DOI 10.1007/978-0-8176-4755-1.
- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer Berlin Heidelberg, 2001, DOI 10.1007/978-3-642-61798-0.
- H. Ishii, *Perron’s method for Hamilton-Jacobi equations*, Duke Math. J. **55** (1987), no. 2,
  369–384, DOI 10.1215/s0012-7094-87-05521-9.
- M. G. Crandall, H. Ishii, and P.-L. Lions, *Uniqueness of viscosity solutions of Hamilton-Jacobi
  equations revisited*, J. Math. Soc. Japan **39** (1987), no. 4, 581–596,
  DOI 10.2969/jmsj/03940581.
- M. G. Crandall, H. Ishii, and P.-L. Lions, *User’s guide to viscosity solutions of second order
  partial differential equations*, Bull. Amer. Math. Soc. **27** (1992), no. 1, 1–67,
  DOI 10.1090/s0273-0979-1992-00266-5.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MetricViscosity
open TauCeti

/-! ### 1. Slope-envelope and Hamiltonian-envelope helpers -/

section PerronHelpers

private lemma upperSemicontinuousOn_congr' {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    {s : Set α} (h : EqOn f g s) (hf : UpperSemicontinuousOn f s) :
    UpperSemicontinuousOn g s := fun x hx c hc ↦ by
  have hc' : f x < c := by rwa [h hx]
  filter_upwards [hf x hx c hc', self_mem_nhdsWithin] with y hy hys
  rwa [← h hys]

private lemma deriv_add_continuousAt {X : Type*} [PseudoMetricSpace X]
    {ψ₁ ψ₂ : X × ℝ → ℝ} (hψ₁ : IsMetricTestFunction ψ₁) (hψ₂ : IsMetricTestFunction ψ₂)
    {p : X × ℝ} (hp : 0 < p.2) :
    ContinuousAt (fun q : X × ℝ ↦ deriv (fun t ↦ ψ₁ (q.1, t) + ψ₂ (q.1, t)) q.2) p := by
  have h1 := (isMetricTestFunction_def ψ₁).1 hψ₁
  have h2 := (isMetricTestFunction_def ψ₂).1 hψ₂
  have hcont : ContinuousOn (fun q : X × ℝ ↦ deriv (fun t ↦ ψ₁ (q.1, t) + ψ₂ (q.1, t)) q.2)
      (univ ×ˢ Ioi (0 : ℝ)) :=
    (h1.2.2.add h2.2.2).congr fun q hq ↦ deriv_add (h1.2.1 q hq.2) (h2.2.1 q hq.2)
  exact hcont.continuousAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ p.1, hp⟩)

private lemma upperSemicontinuousSlopeEnvelope_eventually_lt {X : Type*} [PseudoMetricSpace X]
    {ψ : X × ℝ → ℝ} (hψ : IsMetricTestFunction ψ) {p₀ : X × ℝ} (hp₀ : 0 < p₀.2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 p₀,
      upperSemicontinuousSlopeEnvelope ψ q ≤ upperSemicontinuousSlopeEnvelope ψ p₀ + ε := by
  have hne := hψ.ennrealUpperSemicontinuousSlopeEnvelope_ne_top hp₀
  set a := upperSemicontinuousSlopeEnvelope ψ p₀
  have hlt : ennrealUpperSemicontinuousSlopeEnvelope ψ p₀ < ENNReal.ofReal (a + ε) := by
    rw [← ENNReal.ofReal_toReal hne, ← upperSemicontinuousSlopeEnvelope_def]
    exact (ENNReal.ofReal_lt_ofReal_iff
      (by linarith [upperSemicontinuousSlopeEnvelope_nonneg ψ p₀])).2 (lt_add_of_pos_right a hε)
  rw [ennrealUpperSemicontinuousSlopeEnvelope_def] at hlt
  obtain ⟨U, hU, hUopen, hpU⟩ := _root_.mem_nhds_iff.1 (eventually_lt_of_limsup_lt hlt)
  filter_upwards [hUopen.mem_nhds hpU] with q hq
  have henn : ennrealUpperSemicontinuousSlopeEnvelope ψ q ≤ ENNReal.ofReal (a + ε) := by
    rw [ennrealUpperSemicontinuousSlopeEnvelope_def]
    refine limsup_le_of_le (h := ?_)
    filter_upwards [hUopen.mem_nhds hq] with r hr
    exact (hU hr).le
  rw [upperSemicontinuousSlopeEnvelope_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henn).trans_eq
    (ENNReal.toReal_ofReal (by linarith [upperSemicontinuousSlopeEnvelope_nonneg ψ p₀]))

private lemma upperSemicontinuousSlopeEnvelope_add_le {X : Type*} [PseudoMetricSpace X]
    {ψ₁ ψ₂ : X × ℝ → ℝ} (h₁ : IsMetricTestFunction ψ₁) (h₂ : IsMetricTestFunction ψ₂)
    {p : X × ℝ} (hp : 0 < p.2) :
    upperSemicontinuousSlopeEnvelope (ψ₁ + ψ₂) p ≤
      upperSemicontinuousSlopeEnvelope ψ₁ p + upperSemicontinuousSlopeEnvelope ψ₂ p := by
  have hne₁ := h₁.ennrealUpperSemicontinuousSlopeEnvelope_ne_top hp
  have hne₂ := h₂.ennrealUpperSemicontinuousSlopeEnvelope_ne_top hp
  have henn : ennrealUpperSemicontinuousSlopeEnvelope (ψ₁ + ψ₂) p ≤
      ennrealUpperSemicontinuousSlopeEnvelope ψ₁ p +
        ennrealUpperSemicontinuousSlopeEnvelope ψ₂ p := by
    rw [ennrealUpperSemicontinuousSlopeEnvelope_def, ennrealUpperSemicontinuousSlopeEnvelope_def,
      ennrealUpperSemicontinuousSlopeEnvelope_def]
    exact (limsup_le_limsup (Eventually.of_forall fun q : X × ℝ ↦
      ennrealMetricLocalSlope_add_le (fun x ↦ ψ₁ (x, q.2)) (fun x ↦ ψ₂ (x, q.2)) q.1)).trans
      (ENNReal.limsup_add_le' _ _)
  rw [upperSemicontinuousSlopeEnvelope_def, upperSemicontinuousSlopeEnvelope_def,
    upperSemicontinuousSlopeEnvelope_def]
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hne₁, hne₂⟩) henn).trans_eq
    (ENNReal.toReal_add hne₁ hne₂)

private lemma hasDerivAt_sub_sq (t₀ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ 2) (2 * (t - t₀)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
  have h2 := h1.fun_pow 2
  simpa [mul_one, pow_one] using h2

private lemma isMetricTestFunction_dist_sq_add_sq {X : Type*} [PseudoMetricSpace X]
    (p₀ : X × ℝ) :
    IsMetricTestFunction (fun q : X × ℝ ↦ dist q.1 p₀.1 ^ 2 + (q.2 - p₀.2) ^ 2) := by
  have hf_lip : LocallyLipschitz (fun x : X ↦ dist x p₀.1 ^ 2) := fun x ↦ by
    refine ⟨(2 * (dist x p₀.1 + 1)).toNNReal, Metric.ball x 1, Metric.ball_mem_nhds x one_pos,
      LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
    have ha' : dist a p₀.1 ≤ dist x p₀.1 + 1 :=
      (dist_triangle a x p₀.1).trans (by linarith [Metric.mem_ball.1 ha])
    have hb' : dist b p₀.1 ≤ dist x p₀.1 + 1 :=
      (dist_triangle b x p₀.1).trans (by linarith [Metric.mem_ball.1 hb])
    rw [Real.dist_eq, show dist a p₀.1 ^ 2 - dist b p₀.1 ^ 2 =
      (dist a p₀.1 + dist b p₀.1) * (dist a p₀.1 - dist b p₀.1) by ring, abs_mul,
      abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg), Real.coe_toNNReal _ (by positivity)]
    exact mul_le_mul (by linarith) (abs_dist_sub_le a b p₀.1) (abs_nonneg _) (by positivity)
  have hg_diff : ∀ t > 0, DifferentiableAt ℝ (fun t : ℝ ↦ (t - p₀.2) ^ 2) t := fun t _ ↦
    (hasDerivAt_sub_sq p₀.2 t).differentiableAt
  have hg_cont : ContinuousOn (deriv (fun t : ℝ ↦ (t - p₀.2) ^ 2)) (Ioi 0) := by
    have : deriv (fun t : ℝ ↦ (t - p₀.2) ^ 2) = fun t ↦ 2 * (t - p₀.2) :=
      funext fun t ↦ (hasDerivAt_sub_sq p₀.2 t).deriv
    rw [this]; fun_prop
  exact isMetricTestFunction_of_separable hf_lip hg_diff hg_cont

private lemma upperSemicontinuousSlopeEnvelope_dist_sq_add_sq_le {X : Type*} [PseudoMetricSpace X]
    (p₀ q : X × ℝ) :
    upperSemicontinuousSlopeEnvelope
        (fun w : X × ℝ ↦ dist w.1 p₀.1 ^ 2 + (w.2 - p₀.2) ^ 2) q ≤ 2 * dist q.1 p₀.1 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hnn : 0 ≤ 2 * dist q.1 p₀.1 + ε := by positivity
  have henn : ennrealUpperSemicontinuousSlopeEnvelope
      (fun w : X × ℝ ↦ dist w.1 p₀.1 ^ 2 + (w.2 - p₀.2) ^ 2) q ≤
        ENNReal.ofReal (2 * dist q.1 p₀.1 + ε) := by
    rw [ennrealUpperSemicontinuousSlopeEnvelope_def]
    refine limsup_le_of_le (h := ?_)
    filter_upwards [Metric.ball_mem_nhds q (show 0 < ε / 4 by positivity)] with w hw
    have hw1 : dist w.1 q.1 < ε / 4 := (le_max_left _ _).trans_lt (by
      simpa [Metric.mem_ball, Prod.dist_eq] using hw)
    rw [ennrealMetricLocalSlope_add_const, ennrealMetricLocalSlope_eq_localLipschitzConstant]
    have hlip : LipschitzOnWith (2 * dist q.1 p₀.1 + ε).toNNReal (fun x : X ↦ dist x p₀.1 ^ 2)
        (Metric.ball w.1 (ε / 4)) :=
      LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
        have ha' : dist a p₀.1 ≤ dist q.1 p₀.1 + ε / 2 := by
          linarith [dist_triangle a w.1 p₀.1, dist_triangle w.1 q.1 p₀.1, Metric.mem_ball.1 ha]
        have hb' : dist b p₀.1 ≤ dist q.1 p₀.1 + ε / 2 := by
          linarith [dist_triangle b w.1 p₀.1, dist_triangle w.1 q.1 p₀.1, Metric.mem_ball.1 hb]
        rw [Real.dist_eq, show dist a p₀.1 ^ 2 - dist b p₀.1 ^ 2 =
          (dist a p₀.1 + dist b p₀.1) * (dist a p₀.1 - dist b p₀.1) by ring, abs_mul,
          abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg), Real.coe_toNNReal _ hnn]
        exact mul_le_mul (by linarith) (abs_dist_sub_le a b p₀.1) (abs_nonneg _) (by positivity)
    have hle := hlip.localLipschitzConstant_le (Metric.ball_mem_nhds w.1 (by positivity))
    exact hle.trans_eq (ENNReal.ofReal_coe_nnreal.symm.trans (by rw [Real.coe_toNNReal _ hnn]))
  rw [upperSemicontinuousSlopeEnvelope_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henn).trans_eq (ENNReal.toReal_ofReal hnn)

private lemma hamiltonianSubEnvelope_tendsto_of_tendsto {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0))
    {a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a' p' : ℝ, 0 ≤ a' → 0 ≤ p' → a' ≤ a + δ → |p' - p| ≤ δ →
      hamiltonianSubEnvelope H a p - ε ≤ hamiltonianSubEnvelope H a' p' := by
  have huc : UniformContinuousOn H (Icc 0 (p + a + 2)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hH.mono fun q hq ↦ hq.1)
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  refine ⟨min (η / 3) (1 / 2), lt_min (by positivity) (by norm_num),
    fun a' p' ha' hp' ha'_le hp'_le ↦ ?_⟩
  rw [hamiltonianSubEnvelope_def H a' p']
  have hne : (Ici (0 : ℝ) ∩ Icc (p' - max a' 0) (p' + max a' 0)).Nonempty :=
    ⟨p', hp', by rw [max_eq_left ha']; exact ⟨by linarith, by linarith⟩⟩
  refine le_csInf (hne.image H) ?_
  rintro _ ⟨q, ⟨hq0, hql, hqu⟩, rfl⟩
  rw [max_eq_left ha'] at hql hqu
  set q₀ : ℝ := max (min q (p + a)) (max (p - a) 0)
  have hq₀_0 : 0 ≤ q₀ := (le_max_right (p - a) 0).trans (le_max_right _ _)
  have hq₀_le : q₀ ≤ p + a := max_le (min_le_right _ _) (max_le (by linarith) (by linarith))
  have hq₀_abs : |q₀ - p| ≤ a := by
    rw [abs_le]; constructor
    · linarith [le_max_left (p - a) 0, le_max_right (min q (p + a)) (max (p - a) 0)]
    · linarith
  have hq_dist : |q - q₀| < η := by
    have hpp : |p' - p| ≤ η / 3 := hp'_le.trans (min_le_left _ _)
    have haa : a' ≤ a + η / 3 := ha'_le.trans (by linarith [min_le_left (η / 3) (1 / 2)])
    rw [abs_le] at hpp
    rw [abs_lt]; constructor
    · have h1 : q₀ ≤ max q (max (p - a) 0) :=
        max_le ((min_le_left q (p + a)).trans (le_max_left _ _)) (le_max_right _ _)
      have hq0' : 0 ≤ q := hq0
      have h2 : max (p - a) 0 ≤ q + 2 * (η / 3) := max_le (by linarith) (by linarith)
      linarith [h1.trans (max_le (by linarith : q ≤ q + 2 * (η / 3)) h2)]
    · have h2 : min q (p + a) ≤ q₀ := le_max_left _ _
      rcases le_total q (p + a) with hle | hle
      · rw [min_eq_left hle] at h2; linarith
      · rw [min_eq_right hle] at h2; linarith
  have hq_mem : q ∈ Icc 0 (p + a + 2) := by
    have hpp := (abs_le.1 (hp'_le.trans (min_le_right _ _))).2
    have haa : a' ≤ a + 1 / 2 := ha'_le.trans (by linarith [min_le_right (η / 3) (1 / 2)])
    exact ⟨hq0, by linarith⟩
  have hq₀_mem : q₀ ∈ Icc 0 (p + a + 2) := ⟨hq₀_0, by linarith⟩
  have hHdiff := hη_uc q hq_mem q₀ hq₀_mem (by rwa [Real.dist_eq])
  rw [Real.dist_eq, abs_lt] at hHdiff
  linarith [hamiltonianSubEnvelope_le_apply hH ha hq₀_0 hq₀_abs]

private lemma hamiltonianSupEnvelope_tendsto_of_tendsto {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0))
    {a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a' p' : ℝ, 0 ≤ a' → 0 ≤ p' → a' ≤ a + δ → |p' - p| ≤ δ →
      hamiltonianSupEnvelope H a' p' ≤ hamiltonianSupEnvelope H a p + ε := by
  obtain ⟨δ, hδ, hle⟩ := hamiltonianSubEnvelope_tendsto_of_tendsto hH.neg ha hp hε
  refine ⟨δ, hδ, fun a' p' ha' hp' ha'_le hp'_le ↦ ?_⟩
  have h := hle a' p' ha' hp' ha'_le hp'_le
  rw [hamiltonianSubEnvelope_neg, hamiltonianSubEnvelope_neg] at h
  linarith

/-- Given two overlapping closed intervals around `p₁, p₂ ≥ 0` with `|p₁ - p₂| ≤ a₁ + a₂`, there
exists a common nonnegative point `q ≥ 0` within `a₁` of `p₁` and within `a₂` of `p₂`. -/
theorem exists_nonneg_abs_le_on_Icc {p₁ p₂ a₁ a₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hdiff : |p₁ - p₂| ≤ a₁ + a₂) :
    ∃ q : ℝ, 0 ≤ q ∧ |q - p₁| ≤ a₁ ∧ |q - p₂| ≤ a₂ := by
  rw [abs_le] at hdiff
  refine ⟨max (max (p₁ - a₁) (p₂ - a₂)) 0, le_max_right _ _, ?_, ?_⟩
  · rw [abs_le]; constructor
    · linarith [(le_max_left (p₁ - a₁) (p₂ - a₂)).trans (le_max_left _ 0)]
    · have : max (max (p₁ - a₁) (p₂ - a₂)) 0 ≤ p₁ + a₁ :=
        max_le (max_le (by linarith) (by linarith)) (by linarith)
      linarith
  · rw [abs_le]; constructor
    · linarith [(le_max_right (p₁ - a₁) (p₂ - a₂)).trans (le_max_left _ 0)]
    · have : max (max (p₁ - a₁) (p₂ - a₂)) 0 ≤ p₂ + a₂ :=
        max_le (max_le (by linarith) (by linarith)) (by linarith)
      linarith

private lemma lowerLocalSlope_le_add_of_isLocalMin_sub' {X : Type*} [PseudoMetricSpace X]
    {f g h : X → ℝ} {x : X} (hg : HasFiniteLocalSlope g x) (hh : HasFiniteLocalSlope h x)
    (hmin : IsLocalMin (fun y ↦ f y - (g y + h y)) x) :
    lowerLocalSlope f x ≤ metricLocalSlope g x + metricLocalSlope h x := by
  have henn : ennrealLowerLocalSlope f x ≤
      ennrealMetricLocalSlope g x + ennrealMetricLocalSlope h x := by
    rw [ennrealLowerLocalSlope_def, ennrealMetricLocalSlope_def, ennrealMetricLocalSlope_def]
    refine (limsup_le_limsup ?_).trans (ENNReal.limsup_add_le' _ _)
    filter_upwards [nhdsWithin_le_nhds hmin] with y (hy : f x - (g x + h x) ≤ f y - (g y + h y))
    have hdiff : f x - f y ≤ |g y - g x| + |h y - h x| := by
      linarith [abs_sub_comm (g y) (g x) ▸ le_abs_self (g x - g y),
        abs_sub_comm (h y) (h x) ▸ le_abs_self (h x - h y)]
    simp only [Pi.add_apply, ← ENNReal.add_div, edist_comm x y]
    refine ENNReal.div_le_div_right ((ENNReal.ofReal_le_ofReal hdiff).trans_eq ?_) _
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]; simp [edist_dist, Real.dist_eq]
  have hg' := (hasFiniteLocalSlope_def g x).1 hg
  have hh' := (hasFiniteLocalSlope_def h x).1 hh
  rw [lowerLocalSlope_def, metricLocalSlope_def, metricLocalSlope_def]
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hg', hh'⟩) henn).trans_eq
    (ENNReal.toReal_add hg' hh')

private lemma upperLocalSlope_le_add_of_isLocalMin_sub' {X : Type*} [PseudoMetricSpace X]
    {f g h : X → ℝ} {x : X} (hf : HasFiniteLocalSlope f x) (hh : HasFiniteLocalSlope h x)
    (hmin : IsLocalMin (fun y ↦ f y - (g y + h y)) x) :
    upperLocalSlope g x ≤ metricLocalSlope f x + metricLocalSlope h x := by
  have hmin' : IsLocalMin (fun y ↦ (-g) y - ((-f) y + h y)) x := by
    convert hmin using 1; ext y; simp only [Pi.neg_apply]; ring
  have hf' : HasFiniteLocalSlope (-f) x := by
    rw [hasFiniteLocalSlope_def, ennrealMetricLocalSlope_neg]
    exact (hasFiniteLocalSlope_def f x).1 hf
  have h1 := lowerLocalSlope_le_add_of_isLocalMin_sub' hf' hh hmin'
  rwa [lowerLocalSlope_neg, metricLocalSlope_neg] at h1

private lemma uscEnvelope_Ici_eq_Ioi {X : Type*} [TopologicalSpace X] {w : X × ℝ → ℝ}
    {p : X × ℝ} (hp : 0 < p.2) :
    uscEnvelope (univ ×ˢ Ici (0 : ℝ)) w p = uscEnvelope (univ ×ˢ Ioi (0 : ℝ)) w p := by
  set S₀ : Set (X × ℝ) := univ ×ˢ Ici (0 : ℝ)
  set S : Set (X × ℝ) := univ ×ˢ Ioi (0 : ℝ)
  have hS_open : IsOpen S := isOpen_univ.prod isOpen_Ioi
  have hpS : p ∈ S := ⟨mem_univ p.1, hp⟩
  have hS_sub : S ⊆ S₀ := fun _ hq ↦ ⟨mem_univ _, hq.2.le⟩
  rw [uscEnvelope_apply, uscEnvelope_apply]
  refine le_antisymm ?_ ?_
  · by_cases hne : (uscNbhdSet S w p).Nonempty
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨U, ⟨hU_open, hpU, hU_bdd⟩, rfl⟩
      have hUS_eq : (U ∩ S) ∩ S₀ = U ∩ S := by
        ext q; simp only [mem_inter_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hS_sub h.2⟩⟩
      have hmem : U ∩ S ∈ uscNbhdSet S₀ w p :=
        ⟨hU_open.inter hS_open, ⟨hpU, hpS⟩, by rwa [hUS_eq]⟩
      have hle := uscEnvelope_le_sSup (hS_sub hpS) hmem
      rw [uscEnvelope_apply, hUS_eq] at hle
      exact hle
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, image_empty, Real.sInf_empty]
      have hne0 : uscNbhdSet S₀ w p = ∅ := by
        ext U; simp only [mem_empty_iff_false, iff_false]
        intro ⟨hU_open, hpU, hU_bdd⟩
        have : U ∈ uscNbhdSet S w p :=
          ⟨hU_open, hpU, hU_bdd.mono (image_mono (inter_subset_inter_right U hS_sub))⟩
        rw [Set.not_nonempty_iff_eq_empty.1 hne] at this; exact this
      rw [hne0, image_empty, Real.sInf_empty]
  · by_cases hne0 : (uscNbhdSet S₀ w p).Nonempty
    · refine le_csInf (hne0.image _) ?_
      rintro _ ⟨U, ⟨hU_open, hpU, hU_bdd⟩, rfl⟩
      have hmem : U ∈ uscNbhdSet S w p :=
        ⟨hU_open, hpU, hU_bdd.mono (image_mono (inter_subset_inter_right U hS_sub))⟩
      have hle := uscEnvelope_le_sSup hpS hmem
      rw [uscEnvelope_apply] at hle
      exact hle.trans (csSup_le_csSup hU_bdd ⟨w p, p, ⟨hpU, hpS⟩, rfl⟩
        (image_mono (inter_subset_inter_right U hS_sub)))
    · rw [Set.not_nonempty_iff_eq_empty.1 hne0, image_empty, Real.sInf_empty]
      have hne : uscNbhdSet S w p = ∅ := by
        ext U; simp only [mem_empty_iff_false, iff_false]
        intro ⟨hU_open, hpU, hU_bdd⟩
        have hUS_eq : (U ∩ S) ∩ S₀ = U ∩ S := by
          ext q; simp only [mem_inter_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hS_sub h.2⟩⟩
        have : U ∩ S ∈ uscNbhdSet S₀ w p :=
          ⟨hU_open.inter hS_open, ⟨hpU, hpS⟩, by rwa [hUS_eq]⟩
        rw [Set.not_nonempty_iff_eq_empty.1 hne0] at this; exact this
      rw [hne, image_empty, Real.sInf_empty]

end PerronHelpers

/-! ### 2. Lipschitz time barriers -/

section TimeBarriers

variable {X : Type*} [PseudoMetricSpace X]

private lemma lowerLocalSlope_le_of_isLocalMax_lipschitz_sub {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) {g h : X → ℝ} {x : X}
    (hh : HasFiniteLocalSlope h x)
    (hmax : IsLocalMax (fun y ↦ u₀ y - (g y + h y)) x) :
    lowerLocalSlope g x ≤ (K : ℝ) + metricLocalSlope h x := by
  have henn : ennrealLowerLocalSlope g x ≤ (K : ℝ≥0∞) + ennrealMetricLocalSlope h x := by
    rw [ennrealLowerLocalSlope_def, ennrealMetricLocalSlope_def]
    have hconst : limsup (fun _ : X ↦ (K : ℝ≥0∞)) (𝓝[≠] x) ≤ (K : ℝ≥0∞) :=
      limsup_le_of_le (h := Eventually.of_forall fun _ ↦ le_rfl)
    refine ((limsup_le_limsup ?_).trans
      (ENNReal.limsup_add_le' (fun _ : X ↦ (K : ℝ≥0∞))
        (fun y ↦ edist (h y) (h x) / edist y x))).trans (add_le_add hconst le_rfl)
    filter_upwards [nhdsWithin_le_nhds hmax] with y (hy : u₀ y - (g y + h y) ≤ u₀ x - (g x + h x))
    have hlip : u₀ x - u₀ y ≤ (K : ℝ) * dist y x := by
      have := hu₀.dist_le_mul x y
      rw [Real.dist_eq, dist_comm x y] at this
      exact (le_abs_self _).trans this
    have hdiff : g x - g y ≤ (K : ℝ) * dist y x + |h y - h x| := by
      have hhabs : h y - h x ≤ |h y - h x| := le_abs_self _
      linarith
    have hdiv : ENNReal.ofReal (g x - g y) / edist x y ≤
        (K : ℝ≥0∞) + edist (h y) (h x) / edist y x := by
      rw [edist_comm x y]
      by_cases hed : edist y x = 0
      · have hdx : dist y x = 0 := by rw [dist_edist, hed, ENNReal.toReal_zero]
        have hlip0 : u₀ y = u₀ x := by
          have := hu₀.dist_le_mul y x; rw [hdx, mul_zero] at this; exact dist_le_zero.1 this
        by_cases hheq : edist (h y) (h x) = 0
        · have hh0 : h y = h x := by
            rw [edist_dist, ENNReal.ofReal_eq_zero] at hheq
            exact dist_le_zero.1 hheq
          have hgx : g x - g y ≤ 0 := by linarith
          rw [ENNReal.ofReal_eq_zero.2 hgx, ENNReal.zero_div]; exact bot_le
        · rw [hed, ENNReal.div_zero hheq, add_top]; exact le_top
      · have hle1 : ENNReal.ofReal (g x - g y) ≤
            (K : ℝ≥0∞) * edist y x + edist (h y) (h x) := by
          refine (ENNReal.ofReal_le_ofReal hdiff).trans ?_
          refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
          · rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal, ← edist_dist]
          · simp [edist_dist, Real.dist_eq]
        calc ENNReal.ofReal (g x - g y) / edist y x
            ≤ ((K : ℝ≥0∞) * edist y x + edist (h y) (h x)) / edist y x :=
              ENNReal.div_le_div_right hle1 _
          _ = (K : ℝ≥0∞) * edist y x / edist y x + edist (h y) (h x) / edist y x :=
              ENNReal.add_div
          _ ≤ (K : ℝ≥0∞) + edist (h y) (h x) / edist y x := by
              gcongr
              rw [ENNReal.mul_div_cancel_right hed (edist_ne_top y x)]
    exact hdiv
  have hfin : (K : ℝ≥0∞) + ennrealMetricLocalSlope h x ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, (hasFiniteLocalSlope_def h x).1 hh⟩
  rw [lowerLocalSlope_def, metricLocalSlope_def]
  exact (ENNReal.toReal_mono hfin henn).trans_eq (by
    rw [ENNReal.toReal_add ENNReal.coe_ne_top ((hasFiniteLocalSlope_def h x).1 hh),
      ENNReal.coe_toReal])

/-- **Lipschitz lower time barrier**: if `u₀` is `K`-Lipschitz and `H q ≤ M` for all `q ∈ [0, K]`,
then `(x, t) ↦ u₀ x - M * t` is a metric viscosity subsolution of `∂_t u + H(|\nabla u|) = 0`. -/
theorem isMetricViscositySubsolution_sub_mul_time {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0))
    {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀) {M : ℝ}
    (hM : ∀ q ∈ Icc (0 : ℝ) (K : ℝ), H q ≤ M) :
    IsMetricViscositySubsolution H (fun p : X × ℝ ↦ u₀ p.1 - M * p.2) := by
  rw [isMetricViscositySubsolution_def]
  have hcont : Continuous (fun p : X × ℝ ↦ u₀ p.1 - M * p.2) :=
    (hu₀.continuous.comp continuous_fst).sub (continuous_const.mul continuous_snd)
  refine ⟨hcont.continuousOn.upperSemicontinuousOn, fun ψ₁ ψ₂ hψ₁ hψ₂ p hp hmax ↦ ?_⟩
  have hψ₁' := (isLowerRegularTestFunction_def ψ₁).1 hψ₁
  have hψ₁_mt := (isMetricTestFunction_def ψ₁).1 hψ₁'.1
  have hψ₂_mt := (isMetricTestFunction_def ψ₂).1 hψ₂
  have hmax_t : IsLocalMax (fun t ↦ (u₀ p.1 - M * t) - (ψ₁ (p.1, t) + ψ₂ (p.1, t))) p.2 :=
    hmax.comp_continuous (continuous_const.prodMk continuous_id).continuousAt
  have hder_eq : deriv (fun t ↦ ψ₁ (p.1, t) + ψ₂ (p.1, t)) p.2 = -M := by
    have h0 := IsLocalMax.deriv_eq_zero hmax_t
    have hd1 : HasDerivAt (fun t : ℝ ↦ u₀ p.1 - M * t) (-M) p.2 := by
      have h := ((hasDerivAt_id p.2).const_mul M).const_sub (u₀ p.1)
      simpa [mul_one] using h
    have hd2 : DifferentiableAt ℝ (fun t ↦ ψ₁ (p.1, t) + ψ₂ (p.1, t)) p.2 :=
      (hψ₁_mt.2.1 p hp).fun_add (hψ₂_mt.2.1 p hp)
    rw [deriv_fun_sub hd1.differentiableAt hd2, hd1.deriv] at h0
    linarith
  have hmax_x : IsLocalMax (fun y ↦ u₀ y - (ψ₁ (y, p.2) + ψ₂ (y, p.2))) p.1 := by
    have h1 := hmax.comp_continuous (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [h1] with y hy
    dsimp only [Function.comp_apply, id_eq] at hy ⊢; linarith
  have hslope := lowerLocalSlope_le_of_isLocalMax_lipschitz_sub hu₀
    (hψ₂.hasFiniteLocalSlope hp) hmax_x
  rw [hψ₁'.2.1 p hp] at hslope
  set p₁ := metricLocalSlope (fun x ↦ ψ₁ (x, p.2)) p.1
  set a₂ := upperSemicontinuousSlopeEnvelope ψ₂ p
  have ha₂_ge : metricLocalSlope (fun x ↦ ψ₂ (x, p.2)) p.1 ≤ a₂ :=
    hψ₂.metricLocalSlope_le_upperSemicontinuousSlopeEnvelope hp
  set q := min p₁ (K : ℝ)
  have hq0 : 0 ≤ q := le_min (metricLocalSlope_nonneg _ _) K.coe_nonneg
  have hqK : q ≤ K := min_le_right _ _
  have hqp : |q - p₁| ≤ a₂ := by
    rw [abs_le]; constructor
    · rcases le_total p₁ K with hle | hle
      · have hqeq : q = p₁ := min_eq_left hle
        linarith [upperSemicontinuousSlopeEnvelope_nonneg ψ₂ p]
      · have hqeq : q = K := min_eq_right hle
        linarith
    · linarith [min_le_left p₁ (K : ℝ), upperSemicontinuousSlopeEnvelope_nonneg ψ₂ p]
  have hsub := hamiltonianSubEnvelope_le_apply hH
    (upperSemicontinuousSlopeEnvelope_nonneg ψ₂ p) hq0 hqp
  linarith [hM q ⟨hq0, hqK⟩]

/-- **Lipschitz upper time barrier**: if `u₀` is `K`-Lipschitz and `-M ≤ H q` for all `q ∈ [0, K]`,
then `(x, t) ↦ u₀ x + M * t` is a metric viscosity supersolution of `∂_t u + H(|\nabla u|) = 0`. -/
theorem isMetricViscositySupersolution_add_mul_time {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0))
    {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀) {M : ℝ}
    (hM : ∀ q ∈ Icc (0 : ℝ) (K : ℝ), -M ≤ H q) :
    IsMetricViscositySupersolution H (fun p : X × ℝ ↦ u₀ p.1 + M * p.2) := by
  rw [isMetricViscositySupersolution_iff_neg]
  have heq : -(fun p : X × ℝ ↦ u₀ p.1 + M * p.2) = fun p ↦ (-u₀) p.1 - M * p.2 := by
    ext p; simp only [Pi.neg_apply]; ring
  rw [heq]
  exact isMetricViscositySubsolution_sub_mul_time hH.neg hu₀.neg fun q hq ↦ by
    simp only [Pi.neg_apply]; linarith [hM q hq]

end TimeBarriers

/-! ### 3. Supremum stability under upper semicontinuous envelopes -/

section SupremumStability

private lemma deriv_quad_perturbation {X : Type*} [PseudoMetricSpace X]
    {ψ₁ ψ₂ : X × ℝ → ℝ} (hψ₁ : IsMetricTestFunction ψ₁) (hψ₂ : IsMetricTestFunction ψ₂)
    (p₀ : X × ℝ) (δ : ℝ) (xHat : X) {p : X × ℝ} (hp : 0 < p.2) :
    deriv (fun t ↦ ψ₁ (p.1, t) + (ψ₂ (p.1, t) +
      ((dist p.1 p₀.1 ^ 2 + (t - p₀.2) ^ 2) + (δ * dist p.1 xHat + 0)))) p.2 =
      deriv (fun t ↦ ψ₁ (p.1, t) + ψ₂ (p.1, t)) p.2 + 2 * (p.2 - p₀.2) := by
  have h1 := (isMetricTestFunction_def ψ₁).1 hψ₁
  have h2 := (isMetricTestFunction_def ψ₂).1 hψ₂
  have hd12 : DifferentiableAt ℝ (fun t ↦ ψ₁ (p.1, t) + ψ₂ (p.1, t)) p.2 :=
    (h1.2.1 p hp).fun_add (h2.2.1 p hp)
  have hdq : HasDerivAt (fun t : ℝ ↦ dist p.1 p₀.1 ^ 2 + (t - p₀.2) ^ 2 + (δ * dist p.1 xHat + 0))
      (2 * (p.2 - p₀.2)) p.2 := by
    have hsq := ((hasDerivAt_sub_sq p₀.2 p.2).const_add (dist p.1 p₀.1 ^ 2)).add_const
      (δ * dist p.1 xHat + 0)
    exact hsq
  have heq : (fun t ↦ ψ₁ (p.1, t) + (ψ₂ (p.1, t) +
      ((dist p.1 p₀.1 ^ 2 + (t - p₀.2) ^ 2) + (δ * dist p.1 xHat + 0)))) =
      fun t ↦ (ψ₁ (p.1, t) + ψ₂ (p.1, t)) +
        (dist p.1 p₀.1 ^ 2 + (t - p₀.2) ^ 2 + (δ * dist p.1 xHat + 0)) := by
    ext t; ring
  rw [heq, deriv_fun_add hd12 hdq.differentiableAt, hdq.deriv]

variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- **Supremum stability (Perron envelope stability)**: in a complete metric space, if `ℱ` is a
nonempty family of metric viscosity subsolutions of `∂_t u + H(|\nabla u|) = 0` that is pointwise
bounded above on `X × (0, ∞)` with locally bounded pointwise supremum `w`, then
`uscEnvelope (univ ×ˢ Ioi 0) w` is a metric viscosity subsolution. -/
theorem isMetricViscositySubsolution_uscEnvelope_of_sSup {H : ℝ → ℝ}
    (hH : ContinuousOn H (Ici 0)) {ℱ : Set (X × ℝ → ℝ)} (hℱ_ne : ℱ.Nonempty)
    (hℱ_sub : ∀ u ∈ ℱ, IsMetricViscositySubsolution H u)
    (hℱ_bdd : ∀ p : X × ℝ, 0 < p.2 → BddAbove ((fun u : X × ℝ → ℝ ↦ u p) '' ℱ))
    {w : X × ℝ → ℝ} (hw_eq : ∀ p : X × ℝ, 0 < p.2 → w p = sSup ((fun u : X × ℝ → ℝ ↦ u p) '' ℱ))
    (hw_bdd : _root_.IsLocallyBoundedOn w (univ ×ˢ Ioi (0 : ℝ))) :
    IsMetricViscositySubsolution H (uscEnvelope (univ ×ˢ Ioi (0 : ℝ)) w) := by
  set S : Set (X × ℝ) := univ ×ˢ Ioi (0 : ℝ)
  set W : X × ℝ → ℝ := uscEnvelope S w
  rw [isMetricViscositySubsolution_def]
  refine ⟨upperSemicontinuousOn_uscEnvelope hw_bdd, fun ψ₁ ψ₂ hψ₁ hψ₂ p₀ hp₀ hmax ↦ ?_⟩
  have hψ₁' := (isLowerRegularTestFunction_def ψ₁).1 hψ₁
  set p₁ := metricLocalSlope (fun x ↦ ψ₁ (x, p₀.2)) p₀.1
  set a₂ := upperSemicontinuousSlopeEnvelope ψ₂ p₀
  have hp₁_nn : 0 ≤ p₁ := metricLocalSlope_nonneg _ _
  have ha₂_nn : 0 ≤ a₂ := upperSemicontinuousSlopeEnvelope_nonneg ψ₂ p₀
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨η, hη, hH_cont⟩ := hamiltonianSubEnvelope_tendsto_of_tendsto hH ha₂_nn hp₁_nn hε3
  have hder_cont := deriv_add_continuousAt hψ₁'.1 hψ₂ hp₀
  have hsl_cont : ContinuousAt (fun q : X × ℝ ↦ metricLocalSlope (fun x ↦ ψ₁ (x, q.2)) q.1) p₀ :=
    hψ₁'.2.2.continuousAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ p₀.1, hp₀⟩)
  have ha₂_ev :=
    upperSemicontinuousSlopeEnvelope_eventually_lt hψ₂ hp₀ (show 0 < η / 3 by positivity)
  have hW_mem : S ∈ 𝓝 p₀ := (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ p₀.1, hp₀⟩
  have hloc_ev : ∀ᶠ q in 𝓝 p₀,
      W q - (ψ₁ q + ψ₂ q) ≤ W p₀ - (ψ₁ p₀ + ψ₂ p₀) ∧
      |deriv (fun t ↦ ψ₁ (q.1, t) + ψ₂ (q.1, t)) q.2 -
        deriv (fun t ↦ ψ₁ (p₀.1, t) + ψ₂ (p₀.1, t)) p₀.2| < ε / 3 ∧
      |metricLocalSlope (fun x ↦ ψ₁ (x, q.2)) q.1 - p₁| < η ∧
      upperSemicontinuousSlopeEnvelope ψ₂ q ≤ a₂ + η / 3 ∧
      0 < q.2 := by
    filter_upwards [hmax, Metric.tendsto_nhds.1 hder_cont.tendsto (ε / 3) hε3,
      Metric.tendsto_nhds.1 hsl_cont.tendsto η hη, ha₂_ev, hW_mem] with q h1 h2 h3 h4 h5
    exact ⟨h1, by rwa [Real.dist_eq] at h2, by rwa [Real.dist_eq] at h3, h4, h5.2⟩
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.1 hloc_ev
  obtain ⟨U_bdd, hU_bdd, M_bdd, hM_bdd⟩ :=
    _root_.isLocallyBoundedOn_real_iff.1 hw_bdd p₀ ⟨mem_univ p₀.1, hp₀⟩
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.1 hU_bdd
  have hψ_cont : ContinuousAt (fun q ↦ ψ₁ q + ψ₂ q) p₀ :=
    (hψ₁'.1.continuousOn.add hψ₂.continuousOn).continuousAt hW_mem
  set r : ℝ := min (min (r₀ / 2) (r₁ / 2)) (min (min (p₀.2 / 2) (η / 6)) (ε / 6))
  have hr : 0 < r := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
  have hr_r0 : r < r₀ := by
    have : r ≤ r₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hr_r1 : r < r₁ := by
    have : r ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hr_η : 2 * r ≤ η / 3 := by
    have : r ≤ η / 6 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    linarith
  have hr_ε : 2 * r ≤ ε / 3 := by
    have : r ≤ ε / 6 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  set δ : ℝ := min (r / 4) (η / 3)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  set γ : ℝ := r ^ 2 / 4
  have hγ : 0 < γ := by positivity
  obtain ⟨ρ, hρ, hρ_ψ⟩ := Metric.continuousAt_iff.1 hψ_cont (γ / 4) (by positivity)
  set r_in : ℝ := min (min (r / 2) ρ) (Real.sqrt (γ / 8))
  have hr_in : 0 < r_in := lt_min (lt_min (by positivity) hρ) (Real.sqrt_pos.2 (by positivity))
  have hball_U : Metric.ball p₀ r_in ⊆ U_bdd := fun q hq ↦ hr₁_sub <|
    (Metric.mem_ball.1 hq).trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans
      (by linarith))
  have hbdd_in : BddAbove (w '' (Metric.ball p₀ r_in ∩ S)) := ⟨M_bdd, by
    rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    exact (le_abs_self _).trans (hM_bdd q ⟨hball_U hq1, hq2⟩)⟩
  have hW_le_sup : W p₀ ≤ sSup (w '' (Metric.ball p₀ r_in ∩ S)) :=
    uscEnvelope_le_sSup (s := S) (x := p₀) ⟨mem_univ p₀.1, hp₀⟩
      (mem_uscNbhdSet_iff.2 ⟨Metric.isOpen_ball, Metric.mem_ball_self hr_in, hbdd_in⟩)
  have hne_in : (w '' (Metric.ball p₀ r_in ∩ S)).Nonempty :=
    ⟨w p₀, p₀, ⟨Metric.mem_ball_self hr_in, ⟨mem_univ p₀.1, hp₀⟩⟩, rfl⟩
  obtain ⟨_, ⟨q₁, ⟨hq₁_ball, hq₁_S⟩, rfl⟩, hq₁_val⟩ :=
    exists_lt_of_lt_csSup hne_in (show W p₀ - γ / 4 < sSup (w '' (Metric.ball p₀ r_in ∩ S)) by
      linarith)
  have hq₁_sSup : W p₀ - γ / 4 < sSup ((fun u : X × ℝ → ℝ ↦ u q₁) '' ℱ) := by
    rwa [← hw_eq q₁ hq₁_S.2]
  obtain ⟨_, ⟨u, hu, rfl⟩, hu_q₁⟩ := exists_lt_of_lt_csSup (hℱ_ne.image _) hq₁_sSup
  have hu_sub := (isMetricViscositySubsolution_def H u).1 (hℱ_sub u hu)
  set B_x : Set X := Metric.closedBall p₀.1 r
  have : CompleteSpace B_x := Metric.isClosed_closedBall.completeSpace_coe
  set I_t : Set ℝ := Icc (p₀.2 - r) (p₀.2 + r)
  have hmem_loc : ∀ m : B_x, ∀ t ∈ I_t, (m.1, t) ∈ Metric.ball p₀ r₀ := fun m t ht ↦ by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(Metric.mem_closedBall.1 m.2).trans_lt hr_r0, by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]⟩
  let Φ : B_x × ℝ → ℝ := fun z ↦
    u (z.1.1, z.2) - (ψ₁ (z.1.1, z.2) + ψ₂ (z.1.1, z.2)) -
      (dist z.1.1 p₀.1 ^ 2 + (z.2 - p₀.2) ^ 2)
  have hΦ_usc : UpperSemicontinuousOn Φ (univ ×ˢ I_t) := by
    have hmap : ContinuousOn (fun z : B_x × ℝ ↦ (z.1.1, z.2)) (univ ×ˢ I_t) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd |>.continuousOn
    have hsubS : MapsTo (fun z : B_x × ℝ ↦ (z.1.1, z.2)) (univ ×ˢ I_t) S := fun z hz ↦
      ⟨mem_univ _, (hr₀_sub (hmem_loc z.1 z.2 hz.2)).2.2.2.2⟩
    have h1 : UpperSemicontinuousOn (fun z : B_x × ℝ ↦ u (z.1.1, z.2)) (univ ×ˢ I_t) :=
      hu_sub.1.comp hmap hsubS
    have h2 : ContinuousOn (fun z : B_x × ℝ ↦
        -(ψ₁ (z.1.1, z.2) + ψ₂ (z.1.1, z.2)) + -(dist z.1.1 p₀.1 ^ 2 + (z.2 - p₀.2) ^ 2))
        (univ ×ˢ I_t) :=
      ((hψ₁'.1.continuousOn.add hψ₂.continuousOn).comp hmap hsubS).neg.add
        (by fun_prop : Continuous fun z : B_x × ℝ ↦
          -(dist z.1.1 p₀.1 ^ 2 + (z.2 - p₀.2) ^ 2)).continuousOn
    have heq : Φ = fun z ↦ u (z.1.1, z.2) +
        (-(ψ₁ (z.1.1, z.2) + ψ₂ (z.1.1, z.2)) + -(dist z.1.1 p₀.1 ^ 2 + (z.2 - p₀.2) ^ 2)) := by
      ext z; dsimp [Φ]; ring
    rw [heq]; exact h1.add h2.upperSemicontinuousOn
  have hΦ_le : ∀ m : B_x, ∀ t ∈ I_t,
      Φ (m, t) ≤ W p₀ - (ψ₁ p₀ + ψ₂ p₀) - (dist m.1 p₀.1 ^ 2 + (t - p₀.2) ^ 2) := fun m t ht ↦ by
    have hloc := hr₀_sub (hmem_loc m t ht)
    have hu_le_w : u (m.1, t) ≤ w (m.1, t) := by
      rw [hw_eq (m.1, t) hloc.2.2.2.2]
      exact le_csSup (hℱ_bdd (m.1, t) hloc.2.2.2.2) ⟨u, hu, rfl⟩
    have hw_le_W : w (m.1, t) ≤ W (m.1, t) := le_uscEnvelope hw_bdd ⟨mem_univ _, hloc.2.2.2.2⟩
    dsimp only [Φ]; linarith [hloc.1]
  have hΦ_bdd : BddAbove (Φ '' (univ ×ˢ I_t)) := ⟨W p₀ - (ψ₁ p₀ + ψ₂ p₀), by
    rintro _ ⟨⟨m, t⟩, ⟨_, ht⟩, rfl⟩
    have hsq : 0 ≤ dist m.1 p₀.1 ^ 2 + (t - p₀.2) ^ 2 := by positivity
    linarith [hΦ_le m t ht]⟩
  have hq₁_dist_lt : dist q₁ p₀ < r_in := Metric.mem_ball.1 hq₁_ball
  have hq₁_max : max (dist q₁.1 p₀.1) (dist q₁.2 p₀.2) < r_in := by
    rwa [Prod.dist_eq] at hq₁_dist_lt
  have hq₁_x : q₁.1 ∈ B_x := by
    rw [Metric.mem_closedBall]
    have h1 : dist q₁.1 p₀.1 < r_in := (le_max_left _ _).trans_lt hq₁_max
    have h2 : r_in ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hq₁_t : q₁.2 ∈ I_t := by
    have h1 : |q₁.2 - p₀.2| ≤ r / 2 := by
      have hlt : dist q₁.2 p₀.2 < r_in := (le_max_right _ _).trans_lt hq₁_max
      rw [Real.dist_eq] at hlt
      exact hlt.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [abs_le] at h1; exact ⟨by linarith, by linarith⟩
  have hq₁_ψ : |(ψ₁ q₁ + ψ₂ q₁) - (ψ₁ p₀ + ψ₂ p₀)| < γ / 4 := by
    have hlt : dist q₁ p₀ < ρ := hq₁_dist_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    simpa [Real.dist_eq] using hρ_ψ hlt
  have hq₁_sq : dist q₁.1 p₀.1 ^ 2 + (q₁.2 - p₀.2) ^ 2 ≤ γ / 4 := by
    have hrt : max (dist q₁.1 p₀.1) (dist q₁.2 p₀.2) ≤ Real.sqrt (γ / 8) :=
      hq₁_max.le.trans (min_le_right _ _)
    have h1 : dist q₁.1 p₀.1 ≤ Real.sqrt (γ / 8) := (le_max_left _ _).trans hrt
    have h2 : |q₁.2 - p₀.2| ≤ Real.sqrt (γ / 8) := by
      have := (le_max_right _ _).trans hrt
      rwa [Real.dist_eq] at this
    have h1sq : dist q₁.1 p₀.1 ^ 2 ≤ γ / 8 := by
      have hsq : dist q₁.1 p₀.1 ^ 2 ≤ Real.sqrt (γ / 8) ^ 2 := by
        nlinarith [dist_nonneg (x := q₁.1) (y := p₀.1), Real.sqrt_nonneg (γ / 8)]
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have h2sq : (q₁.2 - p₀.2) ^ 2 ≤ γ / 8 := by
      have hsq : |q₁.2 - p₀.2| ^ 2 ≤ Real.sqrt (γ / 8) ^ 2 := by
        nlinarith [abs_nonneg (q₁.2 - p₀.2), Real.sqrt_nonneg (γ / 8)]
      rw [sq_abs, Real.sq_sqrt (by positivity)] at hsq; exact hsq
    linarith
  have hΦ_q₁ : W p₀ - (ψ₁ p₀ + ψ₂ p₀) - γ < Φ (⟨q₁.1, hq₁_x⟩, q₁.2) := by
    dsimp only [Φ]; linarith [(abs_lt.1 hq₁_ψ).2]
  obtain ⟨mHat, tHat, htHat, hstep, hEk_max, _⟩ :=
    exists_max_sub_mul_dist_on_prod_compact_of_upperSemicontinuousOn
      (nonempty_Icc.2 (by linarith : p₀.2 - r ≤ p₀.2 + r)) isCompact_Icc
      hΦ_usc hΦ_bdd ⟨q₁.1, hq₁_x⟩ hq₁_t hδ
  have hΦ_hat_gt : W p₀ - (ψ₁ p₀ + ψ₂ p₀) - γ < Φ (mHat, tHat) := by
    have hnn : 0 ≤ δ * dist mHat ⟨q₁.1, hq₁_x⟩ := mul_nonneg hδ.le dist_nonneg
    linarith [hΦ_q₁, hstep]
  have hsq_lt : dist mHat.1 p₀.1 ^ 2 + (tHat - p₀.2) ^ 2 < r ^ 2 / 4 := by
    have hle := hΦ_le mHat tHat htHat
    dsimp only [γ] at hΦ_hat_gt
    linarith
  have hmHat_lt : dist mHat.1 p₀.1 < r := by
    have hsq : dist mHat.1 p₀.1 ^ 2 < r ^ 2 := by
      have h0 : 0 ≤ (tHat - p₀.2) ^ 2 := sq_nonneg _
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
      linarith
    by_contra hge; push Not at hge
    have : r ^ 2 ≤ dist mHat.1 p₀.1 ^ 2 := by
      rw [sq, sq]; exact mul_self_le_mul_self hr.le hge
    linarith
  have htHat_abs : |tHat - p₀.2| < r := by
    have hsq : |tHat - p₀.2| ^ 2 < r ^ 2 := by
      rw [sq_abs]
      have h0 : 0 ≤ dist mHat.1 p₀.1 ^ 2 := sq_nonneg _
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
      linarith
    by_contra hge; push Not at hge
    have : r ^ 2 ≤ |tHat - p₀.2| ^ 2 := by
      rw [sq, sq]; exact mul_self_le_mul_self hr.le hge
    linarith
  set pHat : X × ℝ := (mHat.1, tHat)
  have hpHat_loc := hr₀_sub (hmem_loc mHat tHat htHat)
  set ψ_q : X × ℝ → ℝ := fun q ↦ dist q.1 p₀.1 ^ 2 + (q.2 - p₀.2) ^ 2
  set ψ_d : X × ℝ → ℝ := fun q ↦ δ * dist q.1 mHat.1 + (0 : ℝ)
  set ψ₂' : X × ℝ → ℝ := ψ₂ + (ψ_q + ψ_d)
  have hψ_q : IsMetricTestFunction ψ_q := isMetricTestFunction_dist_sq_add_sq p₀
  have hψ_d : IsMetricTestFunction ψ_d := isMetricTestFunction_mul_dist_add hδ.le mHat.1
    (fun _ _ ↦ differentiableAt_const 0) (by simpa using continuousOn_const)
  have hψ₂' : IsMetricTestFunction ψ₂' := hψ₂.add (hψ_q.add hψ_d)
  have hmax_u : IsLocalMax (fun q ↦ u q - (ψ₁ q + ψ₂' q)) pHat := by
    have hU : Metric.ball p₀.1 r ×ˢ Ioo (p₀.2 - r) (p₀.2 + r) ∈ 𝓝 pHat :=
      prod_mem_nhds (Metric.isOpen_ball.mem_nhds hmHat_lt)
        (isOpen_Ioo.mem_nhds ⟨by linarith [(abs_lt.1 htHat_abs).1],
          by linarith [(abs_lt.1 htHat_abs).2]⟩)
    filter_upwards [hU] with q ⟨hq1, hq2⟩
    have hle := hEk_max ⟨q.1, (Metric.mem_ball.1 hq1).le⟩ q.2 ⟨hq2.1.le, hq2.2.le⟩
    change Φ (⟨q.1, _⟩, q.2) - δ * dist q.1 mHat.1 ≤ Φ (mHat, tHat) at hle
    dsimp only [Φ, ψ₂', ψ_q, ψ_d, Pi.add_apply] at hle ⊢
    rw [dist_self, mul_zero, add_zero]
    linarith
  have hineq := hu_sub.2 ψ₁ ψ₂' hψ₁ hψ₂' pHat hpHat_loc.2.2.2.2 hmax_u
  have hder_eq := deriv_quad_perturbation hψ₁'.1 hψ₂ p₀ δ mHat.1 hpHat_loc.2.2.2.2
  have ha'_le : upperSemicontinuousSlopeEnvelope ψ₂' pHat ≤ a₂ + η := by
    have h1 := upperSemicontinuousSlopeEnvelope_add_le hψ₂ (hψ_q.add hψ_d) hpHat_loc.2.2.2.2
    have h2 := upperSemicontinuousSlopeEnvelope_add_le hψ_q hψ_d hpHat_loc.2.2.2.2
    have hq_le := upperSemicontinuousSlopeEnvelope_dist_sq_add_sq_le p₀ pHat
    have hd_le := upperSemicontinuousSlopeEnvelope_mul_dist_add_le hδ.le mHat.1 (fun _ ↦ 0) pHat
    have hδ_η : δ ≤ η / 3 := min_le_right _ _
    linarith [hpHat_loc.2.2.2.1]
  have hH_ge := hH_cont (upperSemicontinuousSlopeEnvelope ψ₂' pHat)
    (metricLocalSlope (fun x ↦ ψ₁ (x, pHat.2)) pHat.1)
    (upperSemicontinuousSlopeEnvelope_nonneg ψ₂' pHat) (metricLocalSlope_nonneg _ _)
    ha'_le hpHat_loc.2.2.1.le
  have hder_diff := abs_lt.1 hpHat_loc.2.1
  have ht_diff := abs_lt.1 htHat_abs
  dsimp only [ψ₂', ψ_q, ψ_d, Pi.add_apply] at hineq
  rw [hder_eq] at hineq
  linarith

end SupremumStability

/-! ### 4. Perron subsolution family, bump lemma, and general well-posedness -/

section PerronExistence

variable {X : Type*} [MetricSpace X]

/-- The Perron family of USC metric viscosity subsolutions of `∂_t u + H(|\nabla u|) = 0` trapped
between the Lipschitz time barriers `u₀ x - M * t` and `u₀ x + M * t` on `X × [0, ∞)`. -/
def metricPerronSubsolution (H : ℝ → ℝ) (u₀ : X → ℝ) (M : ℝ) : Set (X × ℝ → ℝ) :=
  {u | UpperSemicontinuousOn u (univ ×ˢ Ici (0 : ℝ)) ∧
    IsMetricViscositySubsolution H u ∧
    ∀ x : X, ∀ t : ℝ, 0 ≤ t → u₀ x - M * t ≤ u (x, t) ∧ u (x, t) ≤ u₀ x + M * t}

/-- Definitional unfolding of `metricPerronSubsolution`. -/
theorem metricPerronSubsolution_def (H : ℝ → ℝ) (u₀ : X → ℝ) (M : ℝ) (u : X × ℝ → ℝ) :
    u ∈ metricPerronSubsolution H u₀ M ↔
      UpperSemicontinuousOn u (univ ×ˢ Ici (0 : ℝ)) ∧
      IsMetricViscositySubsolution H u ∧
      ∀ x : X, ∀ t : ℝ, 0 ≤ t → u₀ x - M * t ≤ u (x, t) ∧ u (x, t) ≤ u₀ x + M * t := by rfl

/-- The Perron pointwise supremum over `metricPerronSubsolution H u₀ M`. -/
def metricPerronSup (H : ℝ → ℝ) (u₀ : X → ℝ) (M : ℝ) (p : X × ℝ) : ℝ :=
  sSup ((fun u : X × ℝ → ℝ ↦ u p) '' metricPerronSubsolution H u₀ M)

/-- Definitional unfolding of `metricPerronSup`. -/
theorem metricPerronSup_def (H : ℝ → ℝ) (u₀ : X → ℝ) (M : ℝ) (p : X × ℝ) :
    metricPerronSup H u₀ M p =
      sSup ((fun u : X × ℝ → ℝ ↦ u p) '' metricPerronSubsolution H u₀ M) := by rfl

private lemma mem_metricPerronSubsolution_sub_mul_time {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0))
    {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀) {M : ℝ}
    (hM : ∀ q ∈ Icc (0 : ℝ) (K : ℝ), |H q| ≤ M) :
    (fun p : X × ℝ ↦ u₀ p.1 - M * p.2) ∈ metricPerronSubsolution H u₀ M := by
  have hM0 : 0 ≤ M := (abs_nonneg (H 0)).trans (hM 0 ⟨le_rfl, K.coe_nonneg⟩)
  refine ⟨((hu₀.continuous.comp continuous_fst).sub
      (continuous_const.mul continuous_snd)).continuousOn.upperSemicontinuousOn,
    isMetricViscositySubsolution_sub_mul_time hH hu₀
      (fun q hq ↦ (le_abs_self _).trans (hM q hq)),
    fun x t ht ↦ ⟨le_rfl, by nlinarith⟩⟩

private lemma bddAbove_metricPerronSubsolution {H : ℝ → ℝ} {u₀ : X → ℝ} {M : ℝ}
    {p : X × ℝ} (hp : 0 ≤ p.2) :
    BddAbove ((fun u : X × ℝ → ℝ ↦ u p) '' metricPerronSubsolution H u₀ M) :=
  ⟨u₀ p.1 + M * p.2, by rintro _ ⟨u, hu, rfl⟩; exact (hu.2.2 p.1 p.2 hp).2⟩

private lemma metricPerronSup_bounds {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0))
    {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀) {M : ℝ}
    (hM : ∀ q ∈ Icc (0 : ℝ) (K : ℝ), |H q| ≤ M) {x : X} {t : ℝ} (ht : 0 ≤ t) :
    u₀ x - M * t ≤ metricPerronSup H u₀ M (x, t) ∧
      metricPerronSup H u₀ M (x, t) ≤ u₀ x + M * t := by
  have hmem := mem_metricPerronSubsolution_sub_mul_time hH hu₀ hM
  have hbdd := bddAbove_metricPerronSubsolution (H := H) (u₀ := u₀) (M := M) (p := (x, t)) ht
  rw [metricPerronSup_def]
  exact ⟨le_csSup hbdd ⟨_, hmem, rfl⟩,
    csSup_le ⟨_, _, hmem, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact (hu.2.2 x t ht).2)⟩

private lemma isLocallyBoundedOn_metricPerronSup {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0))
    {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀) {M : ℝ}
    (hM : ∀ q ∈ Icc (0 : ℝ) (K : ℝ), |H q| ≤ M) :
    _root_.IsLocallyBoundedOn (metricPerronSup H u₀ M) (univ ×ˢ Ici (0 : ℝ)) := by
  rw [_root_.isLocallyBoundedOn_real_iff]
  intro p _
  have hM0 : 0 ≤ M := (abs_nonneg (H 0)).trans (hM 0 ⟨le_rfl, K.coe_nonneg⟩)
  refine ⟨Metric.ball p 1, Metric.ball_mem_nhds p one_pos,
    |u₀ p.1| + (K : ℝ) + M * (p.2 + 1), fun q ⟨hqb, hqS⟩ ↦ ?_⟩
  have hqb' : max (dist q.1 p.1) (dist q.2 p.2) < 1 := by
    have := Metric.mem_ball.1 hqb; rwa [Prod.dist_eq] at this
  have hqd : dist q.1 p.1 < 1 := (le_max_left _ _).trans_lt hqb'
  have hqt : |q.2 - p.2| < 1 := by
    have := (le_max_right _ _).trans_lt hqb'
    rwa [Real.dist_eq] at this
  have huq : |u₀ q.1| ≤ |u₀ p.1| + (K : ℝ) := by
    have hlip := hu₀.dist_le_mul q.1 p.1
    rw [Real.dist_eq] at hlip
    have : |u₀ q.1| - |u₀ p.1| ≤ |u₀ q.1 - u₀ p.1| := abs_sub_abs_le_abs_sub _ _
    have hK1 : (K : ℝ) * dist q.1 p.1 ≤ (K : ℝ) := by nlinarith [K.coe_nonneg]
    linarith
  have hqt' : q.2 ≤ p.2 + 1 := by linarith [(abs_lt.1 hqt).2]
  have hbd := metricPerronSup_bounds hH hu₀ hM hqS.2 (x := q.1)
  rw [abs_le]
  exact ⟨by nlinarith [(abs_le.1 huq).1, hbd.1], by nlinarith [(abs_le.1 huq).2, hbd.2]⟩

variable [CompleteSpace X]

/-- In a complete metric space, the Perron supremum `metricPerronSup H u₀ M` equals its own upper
semicontinuous envelope on `X × [0, ∞)` and belongs to `metricPerronSubsolution H u₀ M`. -/
theorem uscEnvelope_metricPerronSup_eqOn {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0))
    {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀) {M : ℝ}
    (hM : ∀ q ∈ Icc (0 : ℝ) (K : ℝ), |H q| ≤ M) :
    EqOn (uscEnvelope (univ ×ˢ Ici (0 : ℝ)) (metricPerronSup H u₀ M))
      (metricPerronSup H u₀ M) (univ ×ˢ Ici (0 : ℝ)) ∧
    metricPerronSup H u₀ M ∈ metricPerronSubsolution H u₀ M := by
  set S₀ : Set (X × ℝ) := univ ×ˢ Ici (0 : ℝ)
  set w := metricPerronSup H u₀ M
  set W₀ := uscEnvelope S₀ w
  have hw_bdd₀ := isLocallyBoundedOn_metricPerronSup hH hu₀ hM
  have hw_bdd : _root_.IsLocallyBoundedOn w (univ ×ˢ Ioi (0 : ℝ)) :=
    hw_bdd₀.mono fun _ hp ↦ ⟨mem_univ _, hp.2.le⟩
  have hmem0 := mem_metricPerronSubsolution_sub_mul_time hH hu₀ hM
  have hW_sub_Ioi := isMetricViscositySubsolution_uscEnvelope_of_sSup hH ⟨_, hmem0⟩
    (fun u hu ↦ hu.2.1) (fun p hp ↦ bddAbove_metricPerronSubsolution hp.le)
    (fun p _ ↦ metricPerronSup_def H u₀ M p) hw_bdd
  have hW₀_sub : IsMetricViscositySubsolution H W₀ :=
    (isMetricViscositySubsolution_congr_on_Ioi (H := H)
      fun p hp ↦ (uscEnvelope_Ici_eq_Ioi (w := w) hp).symm).1 hW_sub_Ioi
  have hW₀_mem : W₀ ∈ metricPerronSubsolution H u₀ M := by
    refine ⟨upperSemicontinuousOn_uscEnvelope hw_bdd₀, hW₀_sub, fun x t ht ↦ ⟨?_, ?_⟩⟩
    · exact (metricPerronSup_bounds hH hu₀ hM ht).1.trans (le_uscEnvelope hw_bdd₀ ⟨mem_univ x, ht⟩)
    · have hcont_u : Continuous (fun p : X × ℝ ↦ u₀ p.1 + M * p.2) :=
        (hu₀.continuous.comp continuous_fst).add (continuous_const.mul continuous_snd)
      exact uscEnvelope_le_of_upperSemicontinuousOn (s := S₀)
        hcont_u.continuousOn.upperSemicontinuousOn
        (fun p hp ↦ (metricPerronSup_bounds hH hu₀ hM hp.2).2) ⟨mem_univ x, ht⟩
  have heq : EqOn W₀ w S₀ := fun p hp ↦ le_antisymm
    (le_csSup (bddAbove_metricPerronSubsolution hp.2) ⟨W₀, hW₀_mem, rfl⟩)
    (le_uscEnvelope hw_bdd₀ hp)
  have hw_mem : w ∈ metricPerronSubsolution H u₀ M := by
    refine ⟨upperSemicontinuousOn_congr' heq hW₀_mem.1,
      (isMetricViscositySubsolution_congr_on_Ioi (H := H)
        fun p hp ↦ heq ⟨mem_univ p.1, hp.le⟩).1 hW₀_mem.2.1,
      fun x t ht ↦ metricPerronSup_bounds hH hu₀ hM ht⟩
  exact ⟨heq, hw_mem⟩

omit [CompleteSpace X] in
private lemma bump_subsolution_at {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0))
    {ψ₁ ψ₂ : X × ℝ → ℝ} (hψ₁ : IsUpperRegularTestFunction ψ₁) (hψ₂ : IsMetricTestFunction ψ₂)
    {p₀ : X × ℝ} {c_neg η r δ_b w₀ : ℝ}
    {q : X × ℝ} (hq_pos : 0 < q.2) (hq_ball : dist q p₀ < r)
    (hder_q : |deriv (fun t ↦ ψ₁ (q.1, t) + ψ₂ (q.1, t)) q.2 -
      deriv (fun t ↦ ψ₁ (p₀.1, t) + ψ₂ (p₀.1, t)) p₀.2| < c_neg / 3)
    (hH_q : hamiltonianSupEnvelope H (upperSemicontinuousSlopeEnvelope ψ₂ p₀ + η)
      (metricLocalSlope (fun x ↦ ψ₁ (x, q.2)) q.1) ≤
      hamiltonianSupEnvelope H (upperSemicontinuousSlopeEnvelope ψ₂ p₀)
        (metricLocalSlope (fun x ↦ ψ₁ (x, p₀.2)) p₀.1) + c_neg / 3)
    (ha₂_q : upperSemicontinuousSlopeEnvelope ψ₂ q ≤
      upperSemicontinuousSlopeEnvelope ψ₂ p₀ + η / 2)
    (hr_η : 2 * r ≤ η / 2) (hr_c : 2 * r < c_neg / 3)
    (hc_def : deriv (fun t ↦ ψ₁ (p₀.1, t) + ψ₂ (p₀.1, t)) p₀.2 +
      hamiltonianSupEnvelope H (upperSemicontinuousSlopeEnvelope ψ₂ p₀)
        (metricLocalSlope (fun x ↦ ψ₁ (x, p₀.2)) p₀.1) = -c_neg)
    {φ₁ φ₂ : X × ℝ → ℝ} (hφ₁ : IsLowerRegularTestFunction φ₁) (hφ₂ : IsMetricTestFunction φ₂)
    (hmax : IsLocalMax (fun z ↦
      (w₀ + (ψ₁ z + ψ₂ z) - (ψ₁ p₀ + ψ₂ p₀) + (δ_b - (dist z.1 p₀.1 ^ 2 + (z.2 - p₀.2) ^ 2))) -
        (φ₁ z + φ₂ z)) q) :
    deriv (fun t ↦ φ₁ (q.1, t) + φ₂ (q.1, t)) q.2 +
      hamiltonianSubEnvelope H (upperSemicontinuousSlopeEnvelope φ₂ q)
        (metricLocalSlope (fun x ↦ φ₁ (x, q.2)) q.1) ≤ 0 := by
  have hψ₁' := (isUpperRegularTestFunction_def ψ₁).1 hψ₁
  have hψ₁_mt := (isMetricTestFunction_def ψ₁).1 hψ₁'.1
  have hψ₂_mt := (isMetricTestFunction_def ψ₂).1 hψ₂
  have hφ₁' := (isLowerRegularTestFunction_def φ₁).1 hφ₁
  have hφ₁_mt := (isMetricTestFunction_def φ₁).1 hφ₁'.1
  have hφ₂_mt := (isMetricTestFunction_def φ₂).1 hφ₂
  have hmax_t : IsLocalMax (fun t ↦
      (w₀ + (ψ₁ (q.1, t) + ψ₂ (q.1, t)) - (ψ₁ p₀ + ψ₂ p₀) +
        (δ_b - (dist q.1 p₀.1 ^ 2 + (t - p₀.2) ^ 2))) - (φ₁ (q.1, t) + φ₂ (q.1, t))) q.2 :=
    hmax.comp_continuous (continuous_const.prodMk continuous_id).continuousAt
  have hder_eq : deriv (fun t ↦ φ₁ (q.1, t) + φ₂ (q.1, t)) q.2 =
      deriv (fun t ↦ ψ₁ (q.1, t) + ψ₂ (q.1, t)) q.2 - 2 * (q.2 - p₀.2) := by
    have h0 := IsLocalMax.deriv_eq_zero hmax_t
    have hd_ψ : DifferentiableAt ℝ (fun t ↦ ψ₁ (q.1, t) + ψ₂ (q.1, t)) q.2 :=
      (hψ₁_mt.2.1 q hq_pos).fun_add (hψ₂_mt.2.1 q hq_pos)
    have hd_φ : DifferentiableAt ℝ (fun t ↦ φ₁ (q.1, t) + φ₂ (q.1, t)) q.2 :=
      (hφ₁_mt.2.1 q hq_pos).fun_add (hφ₂_mt.2.1 q hq_pos)
    have hd_sq : HasDerivAt (fun t : ℝ ↦ (t - p₀.2) ^ 2) (2 * (q.2 - p₀.2)) q.2 :=
      hasDerivAt_sub_sq p₀.2 q.2
    have hd_b : HasDerivAt (fun t ↦ w₀ + (ψ₁ (q.1, t) + ψ₂ (q.1, t)) - (ψ₁ p₀ + ψ₂ p₀) +
        (δ_b - (dist q.1 p₀.1 ^ 2 + (t - p₀.2) ^ 2)))
        (deriv (fun t ↦ ψ₁ (q.1, t) + ψ₂ (q.1, t)) q.2 - 2 * (q.2 - p₀.2)) q.2 := by
      have h1 := (hd_ψ.hasDerivAt.const_add w₀).sub_const (ψ₁ p₀ + ψ₂ p₀)
      have h2 := (hd_sq.const_add (dist q.1 p₀.1 ^ 2)).const_sub δ_b
      simpa [sub_eq_add_neg] using h1.fun_add h2
    rw [deriv_fun_sub hd_b.differentiableAt hd_φ, hd_b.deriv] at h0
    linarith
  let h_rem : X → ℝ := fun y ↦ (ψ₂ (y, q.2) - dist y p₀.1 ^ 2) - φ₂ (y, q.2)
  have hmin_x : IsLocalMin (fun y ↦ φ₁ (y, q.2) - (ψ₁ (y, q.2) + h_rem y)) q.1 := by
    have h1 : IsLocalMin (fun y ↦
        -((w₀ + (ψ₁ (y, q.2) + ψ₂ (y, q.2)) - (ψ₁ p₀ + ψ₂ p₀) +
          (δ_b - (dist y p₀.1 ^ 2 + (q.2 - p₀.2) ^ 2))) - (φ₁ (y, q.2) + φ₂ (y, q.2)))) q.1 :=
      (hmax.comp_continuous (continuous_id.prodMk continuous_const).continuousAt).neg
    filter_upwards [h1] with y hy
    dsimp only [h_rem] at hy ⊢; linarith
  have hq_mt : IsMetricTestFunction (fun z : X × ℝ ↦ -(dist z.1 p₀.1 ^ 2 + (z.2 - p₀.2) ^ 2)) :=
    (isMetricTestFunction_dist_sq_add_sq p₀).neg
  have h_rem_eq : h_rem = fun y ↦ (ψ₂ (y, q.2) + (-(dist y p₀.1 ^ 2 + (q.2 - p₀.2) ^ 2) +
      (-φ₂) (y, q.2))) + (q.2 - p₀.2) ^ 2 := by
    ext y; dsimp only [h_rem, Pi.neg_apply]; ring
  have h_rem_mt : IsMetricTestFunction (ψ₂ + (fun z : X × ℝ ↦ -(dist z.1 p₀.1 ^ 2 +
      (z.2 - p₀.2) ^ 2)) + (-φ₂)) := (hψ₂.add hq_mt).add hφ₂.neg
  have h_rem_fin : HasFiniteLocalSlope h_rem q.1 := by
    rw [h_rem_eq, hasFiniteLocalSlope_def, ennrealMetricLocalSlope_add_const]
    have hf := (hasFiniteLocalSlope_def _ _).1 (h_rem_mt.hasFiniteLocalSlope hq_pos)
    simpa [Pi.add_apply, add_assoc] using hf
  have h_rem_slope : metricLocalSlope h_rem q.1 ≤
      upperSemicontinuousSlopeEnvelope φ₂ q + (upperSemicontinuousSlopeEnvelope ψ₂ p₀ + η) := by
    have h1 := h_rem_mt.metricLocalSlope_le_upperSemicontinuousSlopeEnvelope hq_pos
    have h2 := upperSemicontinuousSlopeEnvelope_add_le (hψ₂.add hq_mt) hφ₂.neg hq_pos
    have h3 := upperSemicontinuousSlopeEnvelope_add_le hψ₂ hq_mt hq_pos
    have h4 : upperSemicontinuousSlopeEnvelope
        (fun z : X × ℝ ↦ -(dist z.1 p₀.1 ^ 2 + (z.2 - p₀.2) ^ 2)) q ≤ 2 * dist q.1 p₀.1 := by
      have hneg : (fun z : X × ℝ ↦ -(dist z.1 p₀.1 ^ 2 + (z.2 - p₀.2) ^ 2)) =
          -(fun z : X × ℝ ↦ dist z.1 p₀.1 ^ 2 + (z.2 - p₀.2) ^ 2) := rfl
      rw [hneg, upperSemicontinuousSlopeEnvelope_neg]
      exact upperSemicontinuousSlopeEnvelope_dist_sq_add_sq_le p₀ q
    have hq_max : max (dist q.1 p₀.1) (dist q.2 p₀.2) < r := by rwa [Prod.dist_eq] at hq_ball
    have hq1_lt : dist q.1 p₀.1 < r := (le_max_left _ _).trans_lt hq_max
    have hml_eq : metricLocalSlope h_rem q.1 =
        metricLocalSlope (fun x ↦ (ψ₂ + (fun z : X × ℝ ↦ -(dist z.1 p₀.1 ^ 2 +
          (z.2 - p₀.2) ^ 2)) + (-φ₂)) (x, q.2)) q.1 := by
      rw [h_rem_eq, metricLocalSlope_add_const]
      congr 1; ext x; simp only [Pi.add_apply]; ring
    rw [hml_eq]
    rw [upperSemicontinuousSlopeEnvelope_neg] at h2
    linarith
  have hs1 := lowerLocalSlope_le_add_of_isLocalMin_sub'
    (hψ₁'.1.hasFiniteLocalSlope hq_pos) h_rem_fin hmin_x
  have hs2 := upperLocalSlope_le_add_of_isLocalMin_sub'
    (hφ₁'.1.hasFiniteLocalSlope hq_pos) h_rem_fin hmin_x
  rw [hφ₁'.2.1 q hq_pos] at hs1
  rw [hψ₁'.2.1 q hq_pos] at hs2
  have hdiff : |metricLocalSlope (fun x ↦ φ₁ (x, q.2)) q.1 -
      metricLocalSlope (fun x ↦ ψ₁ (x, q.2)) q.1| ≤
      upperSemicontinuousSlopeEnvelope φ₂ q + (upperSemicontinuousSlopeEnvelope ψ₂ p₀ + η) := by
    rw [abs_le]; constructor <;> linarith
  have hη_nn : 0 ≤ η := by linarith [(dist_nonneg.trans_lt hq_ball)]
  obtain ⟨q_mid, hq_mid0, hq_mid1, hq_mid2⟩ := exists_nonneg_abs_le_on_Icc
    (metricLocalSlope_nonneg (fun x ↦ φ₁ (x, q.2)) q.1)
    (metricLocalSlope_nonneg (fun x ↦ ψ₁ (x, q.2)) q.1)
    (upperSemicontinuousSlopeEnvelope_nonneg φ₂ q)
    (add_nonneg (upperSemicontinuousSlopeEnvelope_nonneg ψ₂ p₀) hη_nn) hdiff
  have hH_sub := hamiltonianSubEnvelope_le_apply hH
    (upperSemicontinuousSlopeEnvelope_nonneg φ₂ q) hq_mid0 hq_mid1
  have hH_sup := apply_le_hamiltonianSupEnvelope hH
    (add_nonneg (upperSemicontinuousSlopeEnvelope_nonneg ψ₂ p₀) hη_nn) hq_mid0 hq_mid2
  have hq2_lt : |q.2 - p₀.2| < r := by
    have hq_max : max (dist q.1 p₀.1) (dist q.2 p₀.2) < r := by rwa [Prod.dist_eq] at hq_ball
    have := (le_max_right _ _).trans_lt hq_max
    rwa [Real.dist_eq] at this
  linarith [(abs_lt.1 hder_q).2, (abs_lt.1 hq2_lt).1]

/-- **Perron bump lemma**: in a complete metric space, the lower semicontinuous envelope of the
Perron supremum `metricPerronSup H u₀ M` on `X × [0, ∞)` is a metric viscosity supersolution of
`∂_t u + H(|\nabla u|) = 0`. -/
theorem isMetricViscositySupersolution_lscEnvelope_metricPerronSup {H : ℝ → ℝ}
    (hH : ContinuousOn H (Ici 0)) {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀) {M : ℝ}
    (hM : ∀ q ∈ Icc (0 : ℝ) (K : ℝ), |H q| ≤ M) :
    IsMetricViscositySupersolution H
      (lscEnvelope (univ ×ˢ Ici (0 : ℝ)) (metricPerronSup H u₀ M)) := by
  classical
  set S₀ : Set (X × ℝ) := univ ×ˢ Ici (0 : ℝ)
  set w := metricPerronSup H u₀ M
  set w_lsc := lscEnvelope S₀ w
  have hw_bdd₀ := isLocallyBoundedOn_metricPerronSup hH hu₀ hM
  have ⟨_, hw_mem⟩ := uscEnvelope_metricPerronSup_eqOn hH hu₀ hM
  rw [isMetricViscositySupersolution_def]
  refine ⟨(lowerSemicontinuousOn_lscEnvelope hw_bdd₀).mono fun _ hp ↦ ⟨mem_univ _, hp.2.le⟩,
    fun ψ₁ ψ₂ hψ₁ hψ₂ p₀ hp₀ hmin ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hψ₁' := (isUpperRegularTestFunction_def ψ₁).1 hψ₁
  have h_lsc_le_u : ∀ p : X × ℝ, 0 ≤ p.2 → w_lsc p ≤ u₀ p.1 + M * p.2 := fun p hp ↦
    (lscEnvelope_le hw_bdd₀ ⟨mem_univ p.1, hp⟩).trans (metricPerronSup_bounds hH hu₀ hM hp).2
  by_cases htop : w_lsc p₀ = u₀ p₀.1 + M * p₀.2
  · have hmin_u : IsLocalMin (fun q ↦ (u₀ q.1 + M * q.2) - (ψ₁ q + ψ₂ q)) p₀ := by
      filter_upwards [hmin,
        (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ p₀.1, hp₀⟩] with q hq hqS
      have h1 := h_lsc_le_u q hqS.2.le
      linarith
    have hsup := (isMetricViscositySupersolution_def H _).1
      (isMetricViscositySupersolution_add_mul_time hH hu₀
        (fun q hq ↦ (abs_le.1 (hM q hq)).1))
    linarith [hsup.2 ψ₁ ψ₂ hψ₁ hψ₂ p₀ hp₀ hmin_u]
  have hstrict : w_lsc p₀ < u₀ p₀.1 + M * p₀.2 :=
    lt_of_le_of_ne (h_lsc_le_u p₀ hp₀.le) htop
  set gap : ℝ := (u₀ p₀.1 + M * p₀.2) - w_lsc p₀
  set p₁ := metricLocalSlope (fun x ↦ ψ₁ (x, p₀.2)) p₀.1
  set a₂ := upperSemicontinuousSlopeEnvelope ψ₂ p₀
  set c_neg : ℝ := -(deriv (fun t ↦ ψ₁ (p₀.1, t) + ψ₂ (p₀.1, t)) p₀.2 +
    hamiltonianSupEnvelope H a₂ p₁)
  have hc_neg : 0 < c_neg := by linarith
  obtain ⟨η, hη, hH_cont⟩ := hamiltonianSupEnvelope_tendsto_of_tendsto hH
    (upperSemicontinuousSlopeEnvelope_nonneg ψ₂ p₀)
    (metricLocalSlope_nonneg (fun x ↦ ψ₁ (x, p₀.2)) p₀.1)
    (show 0 < c_neg / 3 by positivity)
  have hS_mem : (univ ×ˢ Ioi (0 : ℝ) : Set (X × ℝ)) ∈ 𝓝 p₀ :=
    (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ p₀.1, hp₀⟩
  have hder_cont := deriv_add_continuousAt hψ₁'.1 hψ₂ hp₀
  have hsl_cont : ContinuousAt (fun q : X × ℝ ↦ metricLocalSlope (fun x ↦ ψ₁ (x, q.2)) q.1) p₀ :=
    hψ₁'.2.2.continuousAt hS_mem
  have ha₂_ev :=
    upperSemicontinuousSlopeEnvelope_eventually_lt hψ₂ hp₀ (show 0 < η / 2 by positivity)
  have hψ_cont : ContinuousAt (fun q ↦ ψ₁ q + ψ₂ q) p₀ :=
    (hψ₁'.1.continuousOn.add hψ₂.continuousOn).continuousAt hS_mem
  have hu_cont : ContinuousAt (fun q : X × ℝ ↦ u₀ q.1 + M * q.2) p₀ :=
    ((hu₀.continuous.comp continuous_fst).add (continuous_const.mul continuous_snd)).continuousAt
  have hloc_ev : ∀ᶠ q in 𝓝 p₀,
      w_lsc p₀ - (ψ₁ p₀ + ψ₂ p₀) ≤ w_lsc q - (ψ₁ q + ψ₂ q) ∧
      |deriv (fun t ↦ ψ₁ (q.1, t) + ψ₂ (q.1, t)) q.2 -
        deriv (fun t ↦ ψ₁ (p₀.1, t) + ψ₂ (p₀.1, t)) p₀.2| < c_neg / 3 ∧
      |metricLocalSlope (fun x ↦ ψ₁ (x, q.2)) q.1 - p₁| < η ∧
      upperSemicontinuousSlopeEnvelope ψ₂ q ≤ a₂ + η / 2 ∧
      |(ψ₁ q + ψ₂ q) - (ψ₁ p₀ + ψ₂ p₀)| < gap / 4 ∧
      |(u₀ q.1 + M * q.2) - (u₀ p₀.1 + M * p₀.2)| < gap / 4 ∧
      0 < q.2 := by
    filter_upwards [hmin,
      Metric.tendsto_nhds.1 hder_cont.tendsto (c_neg / 3) (by positivity),
      Metric.tendsto_nhds.1 hsl_cont.tendsto η hη, ha₂_ev,
      Metric.tendsto_nhds.1 hψ_cont.tendsto (gap / 4) (by positivity),
      Metric.tendsto_nhds.1 hu_cont.tendsto (gap / 4) (by positivity), hS_mem] with
        q h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, by rwa [Real.dist_eq] at h2, by rwa [Real.dist_eq] at h3, h4,
      by rwa [Real.dist_eq] at h5, by rwa [Real.dist_eq] at h6, h7.2⟩
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.1 hloc_ev
  set r : ℝ := min (min (r₀ / 2) (p₀.2 / 2)) (min (η / 4) (c_neg / 12))
  have hr : 0 < r := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  have hr_r0 : r < r₀ := by have : r ≤ r₀ / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have hr_η : 2 * r ≤ η / 2 := by
    have : r ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hr_c : 2 * r < c_neg / 3 := by
    have : r ≤ c_neg / 12 := (min_le_right _ _).trans (min_le_right _ _); linarith
  set δ_b : ℝ := min (r ^ 2 / 8) (gap / 4)
  have hδ_b : 0 < δ_b := lt_min (by positivity) (by positivity)
  let b : X × ℝ → ℝ := fun q ↦
    w_lsc p₀ + (ψ₁ q + ψ₂ q) - (ψ₁ p₀ + ψ₂ p₀) + (δ_b - (dist q.1 p₀.1 ^ 2 + (q.2 - p₀.2) ^ 2))
  let u_bump : X × ℝ → ℝ := fun q ↦ if q ∈ Metric.ball p₀ r then max (w q) (b q) else w q
  have hu_bump_in : ∀ {q : X × ℝ}, q ∈ Metric.ball p₀ r → u_bump q = max (w q) (b q) := fun hq ↦
    ite_eq_left_iff.2 fun hnot ↦ (hnot hq).elim
  have hu_bump_out : ∀ {q : X × ℝ}, q ∉ Metric.ball p₀ r → u_bump q = w q := fun hq ↦
    ite_eq_right_iff.2 fun hin ↦ (hq hin).elim
  have hb_lt_w : ∀ q ∈ Metric.ball p₀ r, r / 2 ≤ dist q p₀ → b q < w q := fun q hq hge ↦ by
    have hloc := hr₀_sub (Metric.ball_subset_ball hr_r0.le hq)
    have hsq : r ^ 2 / 4 ≤ dist q.1 p₀.1 ^ 2 + (q.2 - p₀.2) ^ 2 := by
      rw [Prod.dist_eq, le_max_iff] at hge
      rcases hge with h1 | h2
      · nlinarith [sq_nonneg (q.2 - p₀.2)]
      · rw [Real.dist_eq] at h2
        have : r ^ 2 / 4 ≤ |q.2 - p₀.2| ^ 2 := by nlinarith
        rw [sq_abs] at this; nlinarith [sq_nonneg (dist q.1 p₀.1)]
    have hwl : w_lsc q ≤ w q := lscEnvelope_le hw_bdd₀ ⟨mem_univ q.1, hloc.2.2.2.2.2.2.le⟩
    have hδr : δ_b ≤ r ^ 2 / 8 := min_le_left _ _
    dsimp only [b]; linarith [hloc.1]
  have hub_eq_w_out : ∀ q : X × ℝ, r / 2 < dist q p₀ → u_bump q = w q := fun q hgt ↦ by
    by_cases hq : q ∈ Metric.ball p₀ r
    · rw [hu_bump_in hq, max_eq_left (hb_lt_w q hq hgt.le).le]
    · exact hu_bump_out hq
  have hb_cont : ContinuousOn b (Metric.ball p₀ r) := by
    have hsubS : Metric.ball p₀ r ⊆ univ ×ˢ Ioi (0 : ℝ) := fun q hq ↦
      ⟨mem_univ q.1, (hr₀_sub (Metric.ball_subset_ball hr_r0.le hq)).2.2.2.2.2.2⟩
    have h1 : ContinuousOn (fun q ↦ w_lsc p₀ + (ψ₁ q + ψ₂ q) - (ψ₁ p₀ + ψ₂ p₀))
        (Metric.ball p₀ r) :=
      (continuousOn_const.add ((hψ₁'.1.continuousOn.add hψ₂.continuousOn).mono hsubS)).sub
        continuousOn_const
    have h2 : Continuous fun q : X × ℝ ↦ δ_b - (dist q.1 p₀.1 ^ 2 + (q.2 - p₀.2) ^ 2) := by
      fun_prop
    exact h1.add h2.continuousOn
  have hub_usc : UpperSemicontinuousOn u_bump S₀ := fun q hq c hc ↦ by
    change u_bump q < c at hc
    by_cases hq_in : dist q p₀ < r
    · have hball_nhds : Metric.ball p₀ r ∈ 𝓝 q := Metric.isOpen_ball.mem_nhds hq_in
      have hq_mem : q ∈ Metric.ball p₀ r := hq_in
      rw [hu_bump_in hq_mem, max_lt_iff] at hc
      have hb_ev : ∀ᶠ z in 𝓝[S₀] q, b z < c :=
        (hb_cont.continuousAt hball_nhds).upperSemicontinuousAt.upperSemicontinuousWithinAt
          S₀ c hc.2
      filter_upwards [hw_mem.1 q hq c hc.1, hb_ev, nhdsWithin_le_nhds hball_nhds] with
        z hz1 hz2 hz_ball
      change u_bump z < c
      rw [hu_bump_in hz_ball, max_lt_iff]; exact ⟨hz1, hz2⟩
    · have hout_nhds : {z : X × ℝ | r / 2 < dist z p₀} ∈ 𝓝 q :=
        (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
          (by linarith : r / 2 < dist q p₀)
      have hq_out : u_bump q = w q := hub_eq_w_out q (by linarith)
      rw [hq_out] at hc
      filter_upwards [hw_mem.1 q hq c hc, nhdsWithin_le_nhds hout_nhds] with z hz hzo
      change u_bump z < c
      rwa [hub_eq_w_out z hzo]
  have hub_mem : u_bump ∈ metricPerronSubsolution H u₀ M := by
    refine ⟨hub_usc, ?_, fun x t ht ↦ ⟨?_, ?_⟩⟩
    · rw [isMetricViscositySubsolution_def]
      refine ⟨hub_usc.mono fun _ hp ↦ ⟨mem_univ _, hp.2.le⟩, fun φ₁ φ₂ hφ₁ hφ₂ q hq_pos hmax ↦ ?_⟩
      by_cases hq_eq : u_bump q = w q
      · have hmax_w : IsLocalMax (fun z ↦ w z - (φ₁ z + φ₂ z)) q := by
          filter_upwards [hmax] with z hz
          have hw_le : w z ≤ u_bump z := by
            by_cases hz_ball : z ∈ Metric.ball p₀ r
            · rw [hu_bump_in hz_ball]; exact le_max_left _ _
            · rw [hu_bump_out hz_ball]
          linarith
        exact ((isMetricViscositySubsolution_def H w).1 hw_mem.2.1).2 φ₁ φ₂ hφ₁ hφ₂ q hq_pos hmax_w
      · have hq_ball : q ∈ Metric.ball p₀ r := by
          by_contra hnot; exact hq_eq (hu_bump_out hnot)
        have hq_b : u_bump q = b q := by
          rw [hu_bump_in hq_ball] at hq_eq ⊢
          rcases le_total (w q) (b q) with hle | hle
          · exact max_eq_right hle
          · exact (hq_eq (max_eq_left hle)).elim
        have hmax_b : IsLocalMax (fun z ↦ b z - (φ₁ z + φ₂ z)) q := by
          filter_upwards [hmax, Metric.isOpen_ball.mem_nhds hq_ball] with z hz hz_ball
          have hb_le : b z ≤ u_bump z := by rw [hu_bump_in hz_ball]; exact le_max_right _ _
          linarith
        have hloc := hr₀_sub (Metric.ball_subset_ball hr_r0.le hq_ball)
        have hH_q := hH_cont (a₂ + η) (metricLocalSlope (fun x ↦ ψ₁ (x, q.2)) q.1)
          (add_nonneg (upperSemicontinuousSlopeEnvelope_nonneg ψ₂ p₀) hη.le)
          (metricLocalSlope_nonneg _ _) le_rfl hloc.2.2.1.le
        exact bump_subsolution_at hH hψ₁ hψ₂ hq_pos hq_ball hloc.2.1 hH_q hloc.2.2.2.1 hr_η hr_c
          (by dsimp [c_neg]; ring) hφ₁ hφ₂ hmax_b
    · have hw_le : w (x, t) ≤ u_bump (x, t) := by
        by_cases hq : (x, t) ∈ Metric.ball p₀ r
        · rw [hu_bump_in hq]; exact le_max_left _ _
        · rw [hu_bump_out hq]
      exact (metricPerronSup_bounds hH hu₀ hM ht).1.trans hw_le
    · by_cases hq : (x, t) ∈ Metric.ball p₀ r
      · rw [hu_bump_in hq]
        refine max_le (metricPerronSup_bounds hH hu₀ hM ht).2 ?_
        have hloc := hr₀_sub (Metric.ball_subset_ball hr_r0.le hq)
        have hδg : δ_b ≤ gap / 4 := min_le_right _ _
        have hsq_nn : 0 ≤ dist x p₀.1 ^ 2 + (t - p₀.2) ^ 2 := by positivity
        dsimp only [b, gap] at hloc ⊢
        linarith [(abs_lt.1 hloc.2.2.2.2.1).2, (abs_lt.1 hloc.2.2.2.2.2.1).1]
      · rw [hu_bump_out hq]; exact (metricPerronSup_bounds hH hu₀ hM ht).2
  have hb_le_w : ∀ q ∈ Metric.ball p₀ r, b q ≤ w q := fun q hq ↦ by
    have h1 : b q ≤ u_bump q := by rw [hu_bump_in hq]; exact le_max_right _ _
    have h2 : u_bump q ≤ w q := by
      have hq_pos := (hr₀_sub (Metric.ball_subset_ball hr_r0.le hq)).2.2.2.2.2.2
      exact le_csSup (bddAbove_metricPerronSubsolution hq_pos.le) ⟨u_bump, hub_mem, rfl⟩
    exact h1.trans h2
  have hb_p₀ : b p₀ = w_lsc p₀ + δ_b := by simp [b]
  have hb_at : ContinuousAt b p₀ := hb_cont.continuousAt (Metric.ball_mem_nhds p₀ hr)
  have hnbhd : ∀ᶠ q in 𝓝 p₀, w_lsc p₀ + δ_b / 2 ≤ b q ∧ q ∈ Metric.ball p₀ r :=
    (hb_at.eventually (Ici_mem_nhds (by linarith : w_lsc p₀ + δ_b / 2 < b p₀))).and
      (Metric.ball_mem_nhds p₀ hr)
  obtain ⟨U, hU_sub, hU_open, hp₀U⟩ := _root_.mem_nhds_iff.1 hnbhd
  have hU_bdd : BddBelow (w '' (U ∩ S₀)) := ⟨w_lsc p₀ + δ_b / 2, by
    rintro _ ⟨q, ⟨hqU, _⟩, rfl⟩; exact (hU_sub hqU).1.trans (hb_le_w q (hU_sub hqU).2)⟩
  have hU_ne : (w '' (U ∩ S₀)).Nonempty :=
    ⟨w p₀, p₀, ⟨hp₀U, ⟨mem_univ p₀.1, hp₀.le⟩⟩, rfl⟩
  have hge : w_lsc p₀ + δ_b / 2 ≤ w_lsc p₀ :=
    (le_csInf hU_ne (by
      rintro _ ⟨q, ⟨hqU, _⟩, rfl⟩; exact (hU_sub hqU).1.trans (hb_le_w q (hU_sub hqU).2))).trans
      (sInf_le_lscEnvelope (s := S₀) (x := p₀) ⟨mem_univ p₀.1, hp₀.le⟩
        (mem_lscNbhdSet_iff.2 ⟨hU_open, hp₀U, hU_bdd⟩))
  linarith

variable [IsGeodesicSpace X]

/-- **General continuous-Hamiltonian well-posedness (`∂_t u + H(|\nabla u|) = 0`)**: in a complete
geodesic space, for every `ContinuousOn H (Ici 0)` and `K`-Lipschitz initial datum `u₀`, there
exists a unique (on `X × [0, ∞)`) continuous metric viscosity solution `u` with linear growth and
initial datum `u(·, 0) = u₀`. -/
theorem existsUnique_isMetricViscositySolution {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0))
    {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀) :
    ∃ u : X × ℝ → ℝ,
      ContinuousOn u (univ ×ˢ Ici (0 : ℝ)) ∧
      IsMetricViscositySolution H u ∧
      (∀ x : X, u (x, 0) = u₀ x) ∧
      (∀ x₀ : X, ∃ C₀ : ℝ, ∀ x : X, ∀ t : ℝ, 0 ≤ t →
        |u (x, t)| ≤ C₀ * (dist x₀ x + t + 1)) ∧
      (∀ v : X × ℝ → ℝ, ContinuousOn v (univ ×ˢ Ici (0 : ℝ)) → IsMetricViscositySolution H v →
        (∀ x : X, v (x, 0) = u₀ x) →
        (∃ x₀ : X, ∃ C₀ : ℝ, ∀ x : X, ∀ t : ℝ, 0 ≤ t →
          |v (x, t)| ≤ C₀ * (dist x₀ x + t + 1)) →
        ∀ x : X, ∀ t : ℝ, 0 ≤ t → v (x, t) = u (x, t)) := by
  have hcpt : IsCompact (Icc (0 : ℝ) (K : ℝ)) := isCompact_Icc
  have hcont_abs : ContinuousOn (fun q : ℝ ↦ |H q|) (Icc (0 : ℝ) (K : ℝ)) :=
    (hH.mono (Icc_subset_Ici_self : Icc (0 : ℝ) (K : ℝ) ⊆ Ici 0)).abs
  obtain ⟨M, hM_ub⟩ := (hcpt.image_of_continuousOn hcont_abs).bddAbove
  have hM : ∀ q ∈ Icc (0 : ℝ) (K : ℝ), |H q| ≤ M := fun q hq ↦ hM_ub ⟨q, hq, rfl⟩
  have hM0 : 0 ≤ M := (abs_nonneg (H 0)).trans (hM 0 ⟨le_rfl, K.coe_nonneg⟩)
  set S₀ : Set (X × ℝ) := univ ×ˢ Ici (0 : ℝ)
  set w := metricPerronSup H u₀ M
  set w_lsc := lscEnvelope S₀ w
  have hw_bdd₀ := isLocallyBoundedOn_metricPerronSup hH hu₀ hM
  have ⟨_, hw_mem⟩ := uscEnvelope_metricPerronSup_eqOn hH hu₀ hM
  have hw_lsc_sup := isMetricViscositySupersolution_lscEnvelope_metricPerronSup hH hu₀ hM
  have hw_lsc_lsc : LowerSemicontinuousOn w_lsc S₀ := lowerSemicontinuousOn_lscEnvelope hw_bdd₀
  have h_lsc_ge : ∀ x : X, ∀ t : ℝ, 0 ≤ t → u₀ x - M * t ≤ w_lsc (x, t) := fun x t ht ↦
    le_lscEnvelope_of_lowerSemicontinuousOn (s := S₀) (x := (x, t))
      (((hu₀.continuous.comp continuous_fst).sub
        (continuous_const.mul continuous_snd)).continuousOn.lowerSemicontinuousOn)
      (fun p hp ↦ (metricPerronSup_bounds hH hu₀ hM hp.2).1) ⟨mem_univ x, ht⟩
  have hbound_C : ∀ x₀ x : X, ∀ t : ℝ, 0 ≤ t →
      |u₀ x| + M * t ≤ (|u₀ x₀| + (K : ℝ) + M) * (dist x₀ x + t + 1) := fun x₀ x t ht ↦ by
    have hux : |u₀ x| ≤ |u₀ x₀| + (K : ℝ) * dist x₀ x := by
      have hlip := hu₀.dist_le_mul x₀ x; rw [Real.dist_eq] at hlip
      have : |u₀ x| - |u₀ x₀| ≤ |u₀ x₀ - u₀ x| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
      linarith
    nlinarith [dist_nonneg (x := x₀) (y := x), abs_nonneg (u₀ x₀), K.coe_nonneg]
  have hw_grow : ∀ x₀ : X, ∃ C₀ : ℝ, ∀ x : X, ∀ t : ℝ, 0 ≤ t →
      |w (x, t)| ≤ C₀ * (dist x₀ x + t + 1) := fun x₀ ↦
    ⟨|u₀ x₀| + (K : ℝ) + M, fun x t ht ↦ by
      have hbd : u₀ x - M * t ≤ w (x, t) ∧ w (x, t) ≤ u₀ x + M * t :=
        metricPerronSup_bounds hH hu₀ hM ht
      have h1 := hbound_C x₀ x t ht
      have h2 := abs_le.1 (le_rfl : |u₀ x| ≤ |u₀ x|)
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩⟩
  have hw_eq_lsc : EqOn w w_lsc S₀ := fun p hp ↦ le_antisymm
    (le_of_isMetricViscositySubsolution_of_isMetricViscositySupersolution_of_lipschitzWith
      hH hu₀ hw_mem.1 hw_mem.2.1 hw_lsc_lsc hw_lsc_sup p.1 (C₀ := |u₀ p.1| + (K : ℝ) + M)
      (fun a r hr ↦ by
        have hbd : w (a, r) ≤ u₀ a + M * r := (metricPerronSup_bounds hH hu₀ hM hr).2
        have h1 := hbound_C p.1 a r hr
        have h2 := le_abs_self (u₀ a)
        linarith)
      (fun b s hs ↦ by
        have h1 : u₀ b - M * s ≤ w_lsc (b, s) := h_lsc_ge b s hs
        have h2 := hbound_C p.1 b s hs
        have h3 := (abs_le.1 (le_rfl : |u₀ b| ≤ |u₀ b|)).1
        linarith)
      (fun a ↦ by simpa using (metricPerronSup_bounds hH hu₀ hM le_rfl).2)
      (fun b ↦ by simpa using h_lsc_ge b 0 le_rfl) p.1 hp.2)
    (lscEnvelope_le hw_bdd₀ hp)
  have hw_lsc_on : LowerSemicontinuousOn w S₀ := by
    rw [← upperSemicontinuousOn_neg_iff]
    exact upperSemicontinuousOn_congr' (fun p hp ↦ congr_arg Neg.neg (hw_eq_lsc hp).symm)
      (upperSemicontinuousOn_neg_iff.2 hw_lsc_lsc)
  have hw_cont : ContinuousOn w S₀ := fun p hp ↦
    continuousWithinAt_iff_lower_upperSemicontinuousWithinAt.2 ⟨hw_lsc_on p hp, hw_mem.1 p hp⟩
  have hw_sup : IsMetricViscositySupersolution H w := by
    rw [isMetricViscositySupersolution_iff_neg]
    exact (isMetricViscositySubsolution_congr_on_Ioi (H := -H)
      fun p hp ↦ congr_arg Neg.neg (hw_eq_lsc ⟨mem_univ p.1, hp.le⟩).symm).1
        ((isMetricViscositySupersolution_iff_neg H w_lsc).1 hw_lsc_sup)
  have hw_sol : IsMetricViscositySolution H w :=
    (isMetricViscositySolution_iff H w).2 ⟨hw_mem.2.1, hw_sup⟩
  have hw_init : ∀ x : X, w (x, 0) = u₀ x := fun x ↦ by
    have hbd := metricPerronSup_bounds hH hu₀ hM le_rfl (x := x)
    linarith
  refine ⟨w, hw_cont, hw_sol, hw_init, hw_grow, fun v hv_cont hv_sol hv_init hv_grow x t ht ↦ ?_⟩
  obtain ⟨x₀, C₁, hC₁⟩ := hv_grow
  obtain ⟨C₂, hC₂⟩ := hw_grow x₀
  set C := max C₁ C₂
  exact eq_of_isMetricViscositySolution hH hu₀ hv_cont hv_sol hw_cont hw_sol x₀ (C₀ := C)
    (fun a r hr ↦
      (hC₁ a r hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (fun b s hs ↦
      (hC₂ b s hs).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    hv_init hw_init x ht

/-- **General continuous-Hamiltonian well-posedness (`∂_t u - H(|\nabla u|) = 0`)**: in a complete
geodesic space, for every `ContinuousOn H (Ici 0)` and `K`-Lipschitz initial datum `u₀`, there
exists a unique (on `X × [0, ∞)`) continuous negative metric viscosity solution `u` with linear
growth and initial datum `u(·, 0) = u₀`. -/
theorem existsUnique_isNegativeMetricViscositySolution {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0))
    {K : ℝ≥0} {u₀ : X → ℝ} (hu₀ : LipschitzWith K u₀) :
    ∃ u : X × ℝ → ℝ,
      ContinuousOn u (univ ×ˢ Ici (0 : ℝ)) ∧
      IsNegativeMetricViscositySolution H u ∧
      (∀ x : X, u (x, 0) = u₀ x) ∧
      (∀ x₀ : X, ∃ C₀ : ℝ, ∀ x : X, ∀ t : ℝ, 0 ≤ t →
        |u (x, t)| ≤ C₀ * (dist x₀ x + t + 1)) ∧
      (∀ v : X × ℝ → ℝ, ContinuousOn v (univ ×ˢ Ici (0 : ℝ)) →
        IsNegativeMetricViscositySolution H v →
        (∀ x : X, v (x, 0) = u₀ x) →
        (∃ x₀ : X, ∃ C₀ : ℝ, ∀ x : X, ∀ t : ℝ, 0 ≤ t →
          |v (x, t)| ≤ C₀ * (dist x₀ x + t + 1)) →
        ∀ x : X, ∀ t : ℝ, 0 ≤ t → v (x, t) = u (x, t)) := by
  obtain ⟨u, hu_cont, hu_sol, hu_init, hu_grow, hu_uniq⟩ :=
    existsUnique_isMetricViscositySolution hH hu₀.neg
  refine ⟨-u, hu_cont.neg,
    (isNegativeMetricViscositySolution_iff_neg H (-u)).2 (by simpa using hu_sol),
    fun x ↦ by simp [hu_init x], fun x₀ ↦ ?_, fun v hv_cont hv_sol hv_init hv_grow x t ht ↦ ?_⟩
  · obtain ⟨C₀, hC₀⟩ := hu_grow x₀
    exact ⟨C₀, fun x t ht ↦ by simpa using hC₀ x t ht⟩
  · have hv_sol' : IsMetricViscositySolution H (-v) :=
      (isNegativeMetricViscositySolution_iff_neg H v).1 hv_sol
    obtain ⟨x₀, C₀, hC₀⟩ := hv_grow
    have h := hu_uniq (-v) hv_cont.neg hv_sol' (fun y ↦ by simp [hv_init y])
      ⟨x₀, C₀, fun y s hs ↦ by simpa using hC₀ y s hs⟩ x t ht
    simp only [Pi.neg_apply] at h ⊢
    linarith

end PerronExistence

section PerronWitnesses

/-- Non-convex continuous Hamiltonian witness on `ℝ`: `∂_t u + sin(|\nabla u|) = 0` with initial
datum `u₀(x) = |x|` admits a continuous linear-growth metric viscosity solution, demonstrating
that `existsUnique_isMetricViscositySolution` does not require convexity, monotonicity, or
coercivity of `H`. -/
theorem exists_isMetricViscositySolution_sin :
    ∃ u : ℝ × ℝ → ℝ,
      ContinuousOn u (univ ×ˢ Ici (0 : ℝ)) ∧
      IsMetricViscositySolution Real.sin u ∧
      (∀ x : ℝ, u (x, 0) = |x|) ∧
      (∀ x₀ : ℝ, ∃ C₀ : ℝ, ∀ x : ℝ, ∀ t : ℝ, 0 ≤ t →
        |u (x, t)| ≤ C₀ * (dist x₀ x + t + 1)) := by
  have hlip : LipschitzWith 1 (abs : ℝ → ℝ) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
  obtain ⟨u, h1, h2, h3, h4, _⟩ :=
    existsUnique_isMetricViscositySolution (X := ℝ) Real.continuous_sin.continuousOn hlip
  exact ⟨u, h1, h2, h3, h4⟩

end PerronWitnesses

end PaperLib.MetricViscosity
