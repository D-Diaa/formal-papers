module

public import PaperLib.Probability.RandomAssignment.Cavity
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.ZetaValues

/-!
# Exact Logistic Cavity Theory and the Zeta-Two Integral in Dimension One

At pseudo-dimension $d = 1$, the Mézard–Parisi cavity kernel $d (x + y)^{d - 1}$ collapses to $1$.
Differentiating any fixed point yields the reflection differential equation $f'(x) = -f(x) f(-x)$,
so $f(x) + f(-x) = c$ is constant and $f$ satisfies Verhulst's logistic ODE
$f'(x) = -f(x) (c - f(x))$. This module develops the closed-form truncated and full-line logistic
cavity profiles, proves existence and uniqueness of both truncated and full-line $d = 1$ cavity
solutions, evaluates the full-line logistic cavity entropy as $\zeta(2) = \pi^2 / 6$, and proves
unconditional dominated convergence of the truncated cavity entropy as $\lambda \to +\infty$.

## Main declarations

- `ProbabilityTheory.truncatedLogisticRate`, `ProbabilityTheory.truncatedLogistic`: unique rate
  $c_\lambda \in [1, 2]$ solving $c_\lambda = 1 + e^{-c_\lambda \lambda}$ for $\lambda \ge 0$ (with
  $c_\lambda = 1$ for $\lambda < 0$) and the truncated logistic profile
  $f_{1, \lambda}(x) = c_\lambda / (1 + e^{c_\lambda x})$.
- `ProbabilityTheory.isTruncatedCavitySolution_one_truncatedLogistic`,
  `ProbabilityTheory.eqOn_truncatedLogistic_of_isTruncatedCavitySolution_one`: unconditional
  existence and `Set.EqOn` uniqueness on $[-\lambda, \lambda]$ of $d = 1$ truncated cavity
  solutions for every $\lambda \in \mathbb{R}$.
- `ProbabilityTheory.aldousLogistic`, `ProbabilityTheory.isCavitySolution_one_aldousLogistic`,
  `ProbabilityTheory.eq_aldousLogistic_of_isCavitySolution_one`,
  `ProbabilityTheory.isCavitySolution_one_iff`: Aldous's full-line logistic profile
  $f_1(x) = 1 / (1 + e^x)$ and its global uniqueness among $d = 1$ cavity solutions.
- `ProbabilityTheory.cavityEntropy_one_aldousLogistic`,
  `ProbabilityTheory.negMulLog_truncatedLogistic_le`,
  `ProbabilityTheory.tendsto_truncatedCavityEntropy_one_truncatedLogistic`,
  `ProbabilityTheory.tendsto_truncatedCavityEntropy_one_of_isTruncatedCavitySolution`: Basel
  evaluation $\mathrm{Ent}_1(f_1) = \pi^2 / 6$, uniform exponential domination, and convergence of
  $\mathrm{Ent}_{1, \lambda}(g_\lambda) \to \pi^2 / 6$ along every $d = 1$ truncated solution
  family.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace ProbabilityTheory

section SharedLogisticODE

private lemma hasDerivAt_neg_log_one_add_exp_neg_mul (c y : ℝ) :
    HasDerivAt (fun t ↦ - log (1 + exp (-(c * t)))) (c / (1 + exp (c * y))) y := by
  have h1 : HasDerivAt (fun w : ℝ ↦ 1 + exp (-(c * w))) (exp (-(c * y)) * (-c)) y := by
    have hlin : HasDerivAt (fun w : ℝ ↦ - (c * w)) (-c) y := by
      simpa only [neg_mul, mul_one] using (hasDerivAt_id' y).const_mul (-c)
    exact hlin.exp.const_add 1
  have h2 : 1 + exp (-(c * y)) ≠ 0 := by positivity
  have h3 := (h1.log h2).neg
  convert h3 using 1
  rw [exp_neg]
  have hexp_ne : exp (c * y) ≠ 0 := (exp_pos _).ne'
  field_simp
  ring

private lemma continuous_primitive_of_mem_Icc_zero_one {g : ℝ → ℝ}
    (hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b)
    (hg_bdd : ∀ y : ℝ, g y ∈ Icc 0 1) (a : ℝ) :
    Continuous (fun u : ℝ ↦ ∫ y in a..u, g y) := by
  have hsub_le : ∀ u₁ u₂ : ℝ, u₁ ≤ u₂ →
      |(∫ y in a..u₂, g y) - (∫ y in a..u₁, g y)| ≤ u₂ - u₁ := fun u₁ u₂ hu ↦ by
    have hadj : (∫ y in a..u₂, g y) - (∫ y in a..u₁, g y) = ∫ y in u₁..u₂, g y := by
      linarith [intervalIntegral.integral_add_adjacent_intervals (hg_int a u₁) (hg_int u₁ u₂)]
    rw [hadj]
    have hnn : 0 ≤ ∫ y in u₁..u₂, g y :=
      intervalIntegral.integral_nonneg hu fun y _ ↦ (hg_bdd y).1
    have hle : ∫ y in u₁..u₂, g y ≤ u₂ - u₁ := by
      calc ∫ y in u₁..u₂, g y ≤ ∫ _y in u₁..u₂, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hu (hg_int u₁ u₂) intervalIntegrable_const
              fun y _ ↦ (hg_bdd y).2
        _ = u₂ - u₁ := by simp
    rwa [abs_of_nonneg hnn]
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).continuous
  rcases le_total x y with hxy | hyx
  · rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
      abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy), abs_sub_comm]
    exact hsub_le x y hxy
  · rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hsub_le y x hyx

private lemma eq_of_hasDerivAt_zero_on_convex {s : Set ℝ} (hs : Convex ℝ s)
    {S : ℝ → ℝ} (hS : ∀ x ∈ s, HasDerivAt S 0 x) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    S y = S x := by
  have hle := hs.norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun z hz ↦ (hS z hz).differentiableAt)
    (fun z hz ↦ by rw [(hS z hz).deriv, norm_zero]) hx hy
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

/-- Shared ODE classification for the reflection cavity equation $H'(x) = - H(-x) H(x)$ on any
symmetric convex subset $s \subseteq \mathbb{R}$ containing $0$: if $H > 0$ on $s$, then
$H(x) + H(-x) = c \coloneqq 2 H(0) > 0$ and $H(x) = c / (1 + e^{c x})$ for every $x \in s$. -/
private lemma eq_logistic_of_hasDerivAt_reflection {s : Set ℝ} (hs : Convex ℝ s)
    (h0 : (0 : ℝ) ∈ s) (hsym : ∀ x ∈ s, -x ∈ s) {H : ℝ → ℝ}
    (hpos : ∀ x ∈ s, 0 < H x) (hderiv : ∀ x ∈ s, HasDerivAt H (-H (-x) * H x) x) :
    (∀ x ∈ s, H x + H (-x) = 2 * H 0) ∧
      ∀ x ∈ s, H x = (2 * H 0) / (1 + exp ((2 * H 0) * x)) := by
  set c : ℝ := 2 * H 0
  have hc_pos : 0 < c := by dsimp [c]; linarith [hpos 0 h0]
  have hc_ne : c ≠ 0 := hc_pos.ne'
  let S : ℝ → ℝ := fun x ↦ H x + H (-x)
  have hS_deriv : ∀ x ∈ s, HasDerivAt S 0 x := fun x hx ↦ by
    have h1 := hderiv x hx
    have h2 : HasDerivAt (fun w : ℝ ↦ H (-w)) ((-H (-(-x)) * H (-x)) * (-1)) x :=
      (hderiv (-x) (hsym x hx)).comp x (hasDerivAt_id' x).neg
    exact (h1.add h2).congr_deriv (by rw [neg_neg]; ring)
  have hsum : ∀ x ∈ s, H x + H (-x) = c := fun x hx ↦ by
    have heq := eq_of_hasDerivAt_zero_on_convex hs hS_deriv h0 hx
    dsimp [S, c] at heq ⊢
    rw [neg_zero] at heq
    linarith
  have hode : ∀ x ∈ s, HasDerivAt H (-(c - H x) * H x) x := fun x hx ↦ by
    have hneg : H (-x) = c - H x := by linarith [hsum x hx]
    simpa only [hneg] using hderiv x hx
  let Φ : ℝ → ℝ := fun x ↦ ((H x)⁻¹ - c⁻¹) * exp (-(c * x))
  have hΦ_deriv : ∀ x ∈ s, HasDerivAt Φ 0 x := fun x hx ↦ by
    have hH_ne : H x ≠ 0 := (hpos x hx).ne'
    have hinv : HasDerivAt (fun w : ℝ ↦ (H w)⁻¹ - c⁻¹)
        (-(-(c - H x) * H x) / (H x) ^ 2) x :=
      ((hode x hx).inv hH_ne).sub_const c⁻¹
    have hexp : HasDerivAt (fun w : ℝ ↦ exp (-(c * w))) (exp (-(c * x)) * (-c)) x := by
      have hlin : HasDerivAt (fun w : ℝ ↦ - (c * w)) (-c) x := by
        simpa only [neg_mul, mul_one] using (hasDerivAt_id' x).const_mul (-c)
      exact hlin.exp
    refine (hinv.mul hexp).congr_deriv ?_
    field_simp
    ring
  refine ⟨hsum, fun x hx ↦ ?_⟩
  have hΦ_eq : Φ x = Φ 0 := eq_of_hasDerivAt_zero_on_convex hs hΦ_deriv h0 hx
  have hH0_ne : H 0 ≠ 0 := (hpos 0 h0).ne'
  have hΦ0 : Φ 0 = c⁻¹ := by
    dsimp [Φ, c]
    rw [mul_zero, neg_zero, exp_zero, mul_one]
    field_simp
    ring
  rw [hΦ0] at hΦ_eq
  have hinv_sub : (H x)⁻¹ - c⁻¹ = c⁻¹ * exp (c * x) := by
    calc (H x)⁻¹ - c⁻¹ = ((H x)⁻¹ - c⁻¹) * (exp (-(c * x)) * exp (c * x)) := by
          rw [← exp_add, neg_add_cancel, exp_zero, mul_one]
      _ = Φ x * exp (c * x) := by dsimp [Φ]; ring
      _ = c⁻¹ * exp (c * x) := by rw [hΦ_eq]
  have hinv_eq : (H x)⁻¹ = (1 + exp (c * x)) / c := by
    have hadd : (H x)⁻¹ = c⁻¹ + c⁻¹ * exp (c * x) := eq_add_of_sub_eq' hinv_sub
    rw [hadd]
    field_simp
  have hH_ne : H x ≠ 0 := (hpos x hx).ne'
  calc H x = ((H x)⁻¹)⁻¹ := (inv_inv (H x)).symm
    _ = ((1 + exp (c * x)) / c)⁻¹ := by rw [hinv_eq]
    _ = c / (1 + exp (c * x)) := inv_div _ _

end SharedLogisticODE

section TruncatedLogistic

/-- Existence of a rate $c \in [1, 2]$ solving $c = 1 + e^{-c \lambda}$ for $\lambda \ge 0$. -/
theorem exists_truncatedLogisticRate {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ c ∈ Icc (1 : ℝ) 2, c = 1 + exp (-(c * lam)) := by
  let g : ℝ → ℝ := fun c ↦ c - 1 - exp (-(c * lam))
  have hcont : ContinuousOn g (Icc 1 2) :=
    ((continuous_id.sub continuous_const).sub
      (continuous_exp.comp (continuous_neg.comp (continuous_id.mul continuous_const)))).continuousOn
  have hg1 : g 1 ≤ 0 := by
    simp only [g, sub_self, zero_sub, Left.neg_nonpos_iff]
    exact (exp_pos _).le
  have hg2 : 0 ≤ g 2 := by
    simp only [g]
    have hexp : exp (-(2 * lam)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    linarith
  obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont ⟨hg1, hg2⟩
  exact ⟨c, hc, by simp only [g] at hgc; linarith⟩

/-- Rate parameter $c_\lambda \in [1, 2]$ solving $c_\lambda = 1 + e^{-c_\lambda \lambda}$ for
$\lambda \ge 0$, and defaulting to $1$ for $\lambda < 0$. -/
noncomputable def truncatedLogisticRate (lam : ℝ) : ℝ :=
  if hlam : 0 ≤ lam then (exists_truncatedLogisticRate hlam).choose else 1

/-- Default value `truncatedLogisticRate lam = 1` for negative cutoffs $\lambda < 0$. -/
@[simp, grind =]
lemma truncatedLogisticRate_of_neg {lam : ℝ} (hlam : lam < 0) :
    truncatedLogisticRate lam = 1 := by
  rw [truncatedLogisticRate, dite_eq_right (not_le.mpr hlam)]

/-- Function-level unfolding of `truncatedLogisticRate`. -/
lemma truncatedLogisticRate_def :
    truncatedLogisticRate =
      fun lam ↦ if hlam : 0 ≤ lam then (exists_truncatedLogisticRate hlam).choose else 1 := rfl

/-- For $\lambda \ge 0$, `truncatedLogisticRate lam` lies in $[1, 2]$. -/
lemma truncatedLogisticRate_mem_Icc {lam : ℝ} (hlam : 0 ≤ lam) :
    truncatedLogisticRate lam ∈ Icc 1 2 := by
  rw [truncatedLogisticRate, dite_eq_left hlam]
  exact (exists_truncatedLogisticRate hlam).choose_spec.1

/-- Fixed-point equation $c_\lambda = 1 + e^{-c_\lambda \lambda}$ for $\lambda \ge 0$. -/
lemma truncatedLogisticRate_eq {lam : ℝ} (hlam : 0 ≤ lam) :
    truncatedLogisticRate lam = 1 + exp (-(truncatedLogisticRate lam * lam)) := by
  rw [truncatedLogisticRate, dite_eq_left hlam]
  exact (exists_truncatedLogisticRate hlam).choose_spec.2

/-- At cutoff $\lambda = 0$, `truncatedLogisticRate 0` equals $2$. -/
@[simp]
lemma truncatedLogisticRate_zero : truncatedLogisticRate 0 = 2 := by
  rw [truncatedLogisticRate_eq le_rfl, mul_zero, neg_zero, exp_zero]
  norm_num

/-- Strict positivity of `truncatedLogisticRate lam` for every $\lambda \in \mathbb{R}$. -/
@[simp]
lemma truncatedLogisticRate_pos (lam : ℝ) : 0 < truncatedLogisticRate lam := by
  by_cases hlam : 0 ≤ lam
  · exact zero_lt_one.trans_le (truncatedLogisticRate_mem_Icc hlam).1
  · simp [not_le.mp hlam]

/-- Global uniqueness of `truncatedLogisticRate lam` among all real roots of
$c = 1 + e^{-c \lambda}$ when $\lambda \ge 0$. -/
theorem eq_truncatedLogisticRate_of_eq {lam c : ℝ} (hlam : 0 ≤ lam)
    (hc : c = 1 + exp (-(c * lam))) :
    c = truncatedLogisticRate lam := by
  set c₀ := truncatedLogisticRate lam
  have hc₀ : c₀ = 1 + exp (-(c₀ * lam)) := truncatedLogisticRate_eq hlam
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hexp : exp (-(c₀ * lam)) ≤ exp (-(c * lam)) :=
      exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hlt.le hlam))
    linarith
  · have hexp : exp (-(c * lam)) ≤ exp (-(c₀ * lam)) :=
      exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hgt.le hlam))
    linarith

/-- Existence and uniqueness of a real solution $c \in \mathbb{R}$ to $c = 1 + e^{-c \lambda}$ for
$\lambda \ge 0$. -/
theorem existsUnique_truncatedLogisticRate {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃! c : ℝ, c = 1 + exp (-(c * lam)) :=
  ⟨truncatedLogisticRate lam, truncatedLogisticRate_eq hlam,
    fun _ hc ↦ eq_truncatedLogisticRate_of_eq hlam hc⟩

/-- Sharp open-interval bounds $1 < c_\lambda < 1 + e^{-\lambda}$ for $\lambda > 0$. -/
theorem truncatedLogisticRate_mem_Ioo {lam : ℝ} (hlam : 0 < lam) :
    truncatedLogisticRate lam ∈ Ioo 1 (1 + exp (-lam)) := by
  set c := truncatedLogisticRate lam
  have hc_eq : c = 1 + exp (-(c * lam)) := truncatedLogisticRate_eq hlam.le
  have hgt : 1 < c := by linarith [exp_pos (-(c * lam))]
  refine ⟨hgt, ?_⟩
  have hlt_exp : exp (-(c * lam)) < exp (-lam) := exp_lt_exp.mpr (by nlinarith)
  linarith

/-- Asymptotic limit $\lim_{\lambda \to +\infty} c_\lambda = 1$ of the truncated logistic rate. -/
theorem tendsto_truncatedLogisticRate_atTop :
    Tendsto truncatedLogisticRate atTop (𝓝 1) := by
  have hup : Tendsto (fun lam : ℝ ↦ 1 + exp (-lam)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with lam hlam
    exact (truncatedLogisticRate_mem_Icc hlam).1
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with lam hlam
    exact (truncatedLogisticRate_mem_Ioo hlam).2.le

/-- Truncated logistic cavity profile
$f_{1, \lambda}(x) = c_\lambda / (1 + e^{c_\lambda x})$ for $\lambda, x \in \mathbb{R}$. -/
noncomputable def truncatedLogistic (lam x : ℝ) : ℝ :=
  truncatedLogisticRate lam / (1 + exp (truncatedLogisticRate lam * x))

/-- Pointwise evaluation formula for `truncatedLogistic`. -/
@[simp, grind =]
lemma truncatedLogistic_apply (lam x : ℝ) :
    truncatedLogistic lam x =
      truncatedLogisticRate lam / (1 + exp (truncatedLogisticRate lam * x)) := rfl

/-- Function-level unfolding of `truncatedLogistic`. -/
lemma truncatedLogistic_def (lam : ℝ) :
    truncatedLogistic lam =
      fun x ↦ truncatedLogisticRate lam / (1 + exp (truncatedLogisticRate lam * x)) := rfl

/-- For every $\lambda \in \mathbb{R}$, `truncatedLogistic lam` is strictly decreasing on
$\mathbb{R}$. -/
theorem strictAnti_truncatedLogistic (lam : ℝ) : StrictAnti (truncatedLogistic lam) := by
  intro x₁ x₂ hx
  rw [truncatedLogistic_apply, truncatedLogistic_apply]
  have hc : 0 < truncatedLogisticRate lam := truncatedLogisticRate_pos lam
  have hexp : exp (truncatedLogisticRate lam * x₁) < exp (truncatedLogisticRate lam * x₂) :=
    exp_lt_exp.mpr (mul_lt_mul_of_pos_left hx hc)
  exact div_lt_div_of_pos_left hc (by positivity) (by linarith)

/-- Left-endpoint value $f_{1, \lambda}(-\lambda) = 1$ for $\lambda \ge 0$. -/
theorem truncatedLogistic_neg_self {lam : ℝ} (hlam : 0 ≤ lam) :
    truncatedLogistic lam (-lam) = 1 := by
  rw [truncatedLogistic_apply, mul_neg, ← truncatedLogisticRate_eq hlam]
  exact div_self (truncatedLogisticRate_pos lam).ne'

/-- Right-endpoint value $f_{1, \lambda}(\lambda) = e^{-c_\lambda \lambda}$ for $\lambda \ge 0$. -/
theorem truncatedLogistic_self {lam : ℝ} (hlam : 0 ≤ lam) :
    truncatedLogistic lam lam = exp (-(truncatedLogisticRate lam * lam)) := by
  set c := truncatedLogisticRate lam
  have hc_eq : c = 1 + exp (-(c * lam)) := truncatedLogisticRate_eq hlam
  rw [truncatedLogistic_apply]
  have hden : 0 < 1 + exp (c * lam) := by positivity
  rw [div_eq_iff hden.ne']
  calc c = 1 + exp (-(c * lam)) := hc_eq
    _ = exp (-(c * lam)) * exp (c * lam) + exp (-(c * lam)) := by
          rw [← exp_add, neg_add_cancel, exp_zero]
    _ = exp (-(c * lam)) * (1 + exp (c * lam)) := by ring

/-- On the half-open interval $(-\lambda, \lambda]$ for $\lambda > 0$, `truncatedLogistic lam`
takes values strictly inside $(0, 1)$. -/
theorem truncatedLogistic_mem_Ioo {lam x : ℝ} (hlam : 0 < lam) (hx : x ∈ Ioc (-lam) lam) :
    truncatedLogistic lam x ∈ Ioo 0 1 := by
  have hpos : 0 < truncatedLogistic lam x := by
    rw [truncatedLogistic_apply]
    exact div_pos (truncatedLogisticRate_pos lam) (by positivity)
  have hlt : truncatedLogistic lam x < 1 := by
    rw [← truncatedLogistic_neg_self hlam.le]
    exact strictAnti_truncatedLogistic lam hx.1
  exact ⟨hpos, hlt⟩

/-- For every $\lambda \in \mathbb{R}$, `truncatedLogistic lam` solves the $d = 1$ truncated
Mézard–Parisi cavity equation `IsTruncatedCavitySolution 1 lam`. -/
theorem isTruncatedCavitySolution_one_truncatedLogistic (lam : ℝ) :
    IsTruncatedCavitySolution 1 lam (truncatedLogistic lam) := by
  rcases le_or_gt 0 lam with hlam | hlam
  · rw [isTruncatedCavitySolution_iff]
    set c := truncatedLogisticRate lam
    have hc_pos : 0 < c := truncatedLogisticRate_pos lam
    have hc_eq : c = 1 + exp (-(c * lam)) := truncatedLogisticRate_eq hlam
    have hden_pos : ∀ y : ℝ, 0 < 1 + exp (c * y) := fun y ↦ by positivity
    have hcont : Continuous (truncatedLogistic lam) := by
      rw [truncatedLogistic_def]
      exact continuous_const.div
        (continuous_const.add (continuous_exp.comp (continuous_const.mul continuous_id)))
        fun y ↦ (hden_pos y).ne'
    have hmeas : AEStronglyMeasurable (truncatedLogistic lam)
        (volume.restrict (Icc (-lam) lam)) := hcont.aestronglyMeasurable
    have hrange : ∀ x ∈ Icc (-lam) lam, truncatedLogistic lam x ∈ Icc 0 1 := fun x hx ↦ by
      rw [truncatedLogistic_apply]
      refine ⟨div_nonneg hc_pos.le (hden_pos x).le, (div_le_one (hden_pos x)).mpr ?_⟩
      have hexp : exp (-(c * lam)) ≤ exp (c * x) :=
        exp_le_exp.mpr (by nlinarith [hx.1, hc_pos])
      linarith [hc_eq]
    refine ⟨hmeas, hrange, fun x hx ↦ ?_⟩
    rw [truncatedCavityOp_eq_intervalIntegral le_rfl hmeas hrange hx]
    have hsimp : (fun y : ℝ ↦ (1 : ℝ) * (x + y) ^ ((1 : ℝ) - 1) * truncatedLogistic lam y) =
        fun y ↦ c / (1 + exp (c * y)) := by
      ext y; simp [truncatedLogistic_apply, c]
    rw [hsimp]
    have hftc : ∫ y in (-x)..lam, c / (1 + exp (c * y)) =
        (-log (1 + exp (-(c * lam)))) - (-log (1 + exp (-(c * (-x))))) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ hasDerivAt_neg_log_one_add_exp_neg_mul c y)
        (hcont.intervalIntegrable _ _)
    rw [hftc]
    have hpos_lam : 0 < 1 + exp (-(c * lam)) := by positivity
    have hpos_x : 0 < 1 + exp (c * x) := hden_pos x
    have hlog : - ((-log (1 + exp (-(c * lam)))) - (-log (1 + exp (-(c * (-x)))))) =
        log ((1 + exp (-(c * lam))) / (1 + exp (c * x))) := by
      have hnx : - (c * (-x)) = c * x := by ring
      rw [hnx, log_div hpos_lam.ne' hpos_x.ne']
      ring
    rw [hlog, exp_log (div_pos hpos_lam hpos_x), truncatedLogistic_apply, ← hc_eq]
  · have hemp : Icc (-lam) lam = ∅ := Icc_eq_empty (by linarith)
    rw [isTruncatedCavitySolution_iff, hemp]
    simp [aestronglyMeasurable_zero_measure]

/-- Uniqueness on $[-\lambda, \lambda]$ of $d = 1$ truncated cavity solutions: for every
$\lambda \in \mathbb{R}$, any solution $f$ to `IsTruncatedCavitySolution 1 lam f` agrees with
`truncatedLogistic lam` on $[-\lambda, \lambda]$. -/
theorem eqOn_truncatedLogistic_of_isTruncatedCavitySolution_one {lam : ℝ} {f : ℝ → ℝ}
    (hf : IsTruncatedCavitySolution 1 lam f) :
    EqOn f (truncatedLogistic lam) (Icc (-lam) lam) := by
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · intro x hx
    exfalso
    linarith [hx.1, hx.2]
  · intro x hx
    have hx0 : x = 0 := by linarith [hx.1, hx.2]
    subst hx0
    rw [hf.fixed_point hx, truncatedCavityOp_of_le_neg 1 0 f (by norm_num),
      ← truncatedLogistic_neg_self (lam := 0) le_rfl, neg_zero]
  · -- Case `0 < lam`: bootstrap continuity via the indicator extension, then solve the ODE.
    have hfp_int : ∀ x ∈ Icc (-lam) lam, f x = exp (-∫ y in (-x)..lam, f y) := fun x hx ↦ by
      rw [hf.fixed_point hx,
        truncatedCavityOp_eq_intervalIntegral le_rfl hf.aestronglyMeasurable
          (fun y hy ↦ hf.mem_Icc hy) hx]
      congr 2
      exact intervalIntegral.integral_congr fun y _ ↦ by simp
    let f₀ : ℝ → ℝ := (Icc (-lam) lam).indicator f
    have hf₀_int : Integrable f₀ volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr hf.integrableOn
    have hf₀_bdd : ∀ y : ℝ, f₀ y ∈ Icc 0 1 := fun y ↦ by
      by_cases hy : y ∈ Icc (-lam) lam
      · simpa only [f₀, indicator_of_mem hy] using hf.mem_Icc hy
      · simp [f₀, indicator_of_notMem hy]
    have hprim_cont : Continuous (fun u : ℝ ↦ ∫ y in (-lam)..u, f₀ y) :=
      continuous_primitive_of_mem_Icc_zero_one
        (fun a b ↦ hf₀_int.intervalIntegrable) hf₀_bdd (-lam)
    have hf_eq_f₀ : ∀ x ∈ Icc (-lam) lam,
        ∫ y in (-x)..lam, f y = (∫ y in (-lam)..lam, f₀ y) - ∫ y in (-lam)..(-x), f₀ y := by
      intro x hx
      have hsub : Ioc (-x) lam ⊆ Icc (-lam) lam := fun y hy ↦ ⟨by linarith [hx.2, hy.1], hy.2⟩
      have heq_f₀ : ∫ y in (-x)..lam, f y = ∫ y in (-x)..lam, f₀ y := by
        rw [intervalIntegral.integral_of_le (by linarith [hx.1]),
          intervalIntegral.integral_of_le (by linarith [hx.1])]
        exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦
          (indicator_of_mem (hsub hy) f).symm
      rw [heq_f₀]
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (hf₀_int.intervalIntegrable (a := -lam) (b := -x))
        (hf₀_int.intervalIntegrable (a := -x) (b := lam))]
    have hf_contOn : ContinuousOn f (Icc (-lam) lam) := by
      refine Continuous.continuousOn
        (f := fun x : ℝ ↦ exp (-((∫ y in (-lam)..lam, f₀ y) - ∫ y in (-lam)..(-x), f₀ y)))
        ?_ |>.congr fun x hx ↦ ?_
      · exact continuous_exp.comp
          (continuous_neg.comp (continuous_const.sub (hprim_cont.comp continuous_neg)))
      · rw [hfp_int x hx, hf_eq_f₀ x hx]
    let clamp : ℝ → ℝ := fun y ↦ max (-lam) (min lam y)
    have hclamp_cont : Continuous clamp :=
      continuous_const.max (continuous_const.min continuous_id)
    have hclamp_mem : ∀ y : ℝ, clamp y ∈ Icc (-lam) lam := fun y ↦
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    let g : ℝ → ℝ := fun y ↦ f (clamp y)
    have hg_cont : Continuous g := hf_contOn.comp_continuous hclamp_cont hclamp_mem
    have hg_eq : ∀ y ∈ Icc (-lam) lam, g y = f y := fun y hy ↦ by
      dsimp [g, clamp]
      rw [min_eq_right hy.2, max_eq_right hy.1]
    let H : ℝ → ℝ := fun x ↦ exp (-∫ y in (-x)..lam, g y)
    have hH_eq : ∀ x ∈ Icc (-lam) lam, H x = f x := fun x hx ↦ by
      rw [hfp_int x hx]
      dsimp [H]
      congr 2
      rw [intervalIntegral.integral_of_le (by linarith [hx.1]),
        intervalIntegral.integral_of_le (by linarith [hx.1])]
      exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦
        hg_eq y ⟨by linarith [hx.2, hy.1], hy.2⟩
    have hH_pos : ∀ x ∈ Icc (-lam) lam, 0 < H x := fun x _ ↦ exp_pos _
    have hsym : ∀ x ∈ Icc (-lam) lam, -x ∈ Icc (-lam) lam := fun x hx ↦
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hH_deriv : ∀ x ∈ Icc (-lam) lam, HasDerivAt H (-H (-x) * H x) x := fun x hx ↦ by
      have hleft : HasDerivAt (fun u : ℝ ↦ ∫ y in u..lam, g y) (-g (-x)) (-x) :=
        intervalIntegral.integral_hasDerivAt_left (hg_cont.intervalIntegrable (-x) lam)
          (hg_cont.stronglyMeasurableAtFilter volume (𝓝 (-x))) hg_cont.continuousAt
      have hcomp : HasDerivAt (fun w : ℝ ↦ -∫ y in (-w)..lam, g y) (-g (-x)) x := by
        convert (hleft.comp x (hasDerivAt_id' x).neg).neg using 1 <;> [rfl; ring]
      have hexp := hcomp.exp
      rw [hg_eq (-x) (hsym x hx), ← hH_eq (-x) (hsym x hx)] at hexp
      exact hexp.congr_deriv (by dsimp [H]; ring)
    have h0_mem : (0 : ℝ) ∈ Icc (-lam) lam := ⟨by linarith, hpos.le⟩
    obtain ⟨_, hlog_form⟩ := eq_logistic_of_hasDerivAt_reflection
      (convex_Icc (-lam) lam) h0_mem hsym hH_pos hH_deriv
    set c : ℝ := 2 * H 0
    have hc_pos : 0 < c := by dsimp [c]; linarith [hH_pos 0 h0_mem]
    have hneg_lam_mem : -lam ∈ Icc (-lam) lam := ⟨le_rfl, by linarith⟩
    have hH_neg_lam : H (-lam) = 1 := by
      rw [hH_eq (-lam) hneg_lam_mem, hf.fixed_point hneg_lam_mem,
        truncatedCavityOp_of_le_neg 1 lam f le_rfl]
    have hc_root : c = 1 + exp (-(c * lam)) := by
      have h1 := hlog_form (-lam) hneg_lam_mem
      rw [hH_neg_lam, mul_neg] at h1
      have hden : (1 + exp (-(c * lam))) ≠ 0 := by positivity
      exact ((eq_div_iff hden).mp h1).symm.trans (one_mul _)
    have hc_eq : c = truncatedLogisticRate lam := eq_truncatedLogisticRate_of_eq hpos.le hc_root
    intro x hx
    rw [← hH_eq x hx, hlog_form x hx, hc_eq, truncatedLogistic_apply]

/-- Strict positivity $\mathrm{Ent}_{1, \lambda}(f_{1, \lambda}) > 0$ of the truncated logistic
cavity entropy for every $\lambda > 0$. -/
theorem truncatedCavityEntropy_one_truncatedLogistic_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < truncatedCavityEntropy 1 lam (truncatedLogistic lam) := by
  rw [truncatedCavityEntropy_apply, one_mul]
  have hsol := isTruncatedCavitySolution_one_truncatedLogistic lam
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (-lam) lam)] fun x ↦ negMulLog (truncatedLogistic lam x) :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun x hx ↦
      negMulLog_nonneg (hsol.mem_Icc hx).1 (hsol.mem_Icc hx).2)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hsol.integrableOn_negMulLog]
  have hsub : Ioc (-lam) lam ⊆ Function.support (fun x ↦ negMulLog (truncatedLogistic lam x)) ∩
      Icc (-lam) lam := fun x hx ↦ by
    refine ⟨Function.mem_support.mpr ?_, Ioc_subset_Icc_self hx⟩
    have hmem := truncatedLogistic_mem_Ioo hlam hx
    have hpos : 0 < negMulLog (truncatedLogistic lam x) := by
      rw [negMulLog_def]
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hmem.1) (log_neg hmem.1 hmem.2)
    exact hpos.ne'
  have hvol : 0 < volume (Ioc (-lam) lam) := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  exact hvol.trans_le (measure_mono hsub)

/-- Active-interval witness: for every $\lambda > 0$, $(-\lambda, \lambda)$ is nonempty and
`truncatedLogistic lam` is a $d = 1$ truncated cavity solution that is not almost-everywhere zero
on $[-\lambda, \lambda]$. -/
theorem exists_active_isTruncatedCavitySolution_one {lam : ℝ} (hlam : 0 < lam) :
    ∃ (_ : (Ioo (-lam) lam).Nonempty) (f : ℝ → ℝ)
      (_ : ¬ (f =ᵐ[volume.restrict (Icc (-lam) lam)] 0)),
      IsTruncatedCavitySolution 1 lam f := by
  have hpos : ∀ x : ℝ, 0 < truncatedLogistic lam x := fun x ↦ by
    rw [truncatedLogistic_apply]
    exact div_pos (truncatedLogisticRate_pos lam) (by positivity)
  refine ⟨⟨0, neg_lt_zero.mpr hlam, hlam⟩, truncatedLogistic lam, ?_,
    isTruncatedCavitySolution_one_truncatedLogistic lam⟩
  intro hae
  have hfalse : ∀ᵐ _x ∂volume.restrict (Icc (-lam) lam), False := by
    filter_upwards [hae] with x hx
    exact (hpos x).ne' hx
  rw [ae_iff] at hfalse
  simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ,
    Real.volume_Icc] at hfalse
  have hlen : 0 < ENNReal.ofReal (lam - -lam) := ENNReal.ofReal_pos.mpr (by linarith)
  exact hlen.ne' hfalse

end TruncatedLogistic

section AldousLogistic

/-- Aldous's full-line logistic cavity profile $f_1(x) = 1 / (1 + e^x)$ on $\mathbb{R}$. -/
noncomputable def aldousLogistic (x : ℝ) : ℝ :=
  1 / (1 + exp x)

/-- Pointwise evaluation formula for `aldousLogistic`. -/
@[simp, grind =]
lemma aldousLogistic_apply (x : ℝ) : aldousLogistic x = 1 / (1 + exp x) := rfl

/-- Function-level unfolding of `aldousLogistic`. -/
lemma aldousLogistic_def : aldousLogistic = fun x ↦ 1 / (1 + exp x) := rfl

/-- Relation between `aldousLogistic` and `Real.sigmoid`: $f_1(x) = \sigma(-x) = 1 - \sigma(x)$. -/
lemma aldousLogistic_eq_sigmoid_neg (x : ℝ) : aldousLogistic x = sigmoid (-x) := by
  rw [aldousLogistic_apply, sigmoid_def, neg_neg, one_div]

/-- Aldous's logistic profile solves the $d = 1$ full-line Mézard–Parisi cavity equation
`IsCavitySolution 1 aldousLogistic`. -/
theorem isCavitySolution_one_aldousLogistic : IsCavitySolution 1 aldousLogistic := by
  simpa only [aldousLogistic_def, one_div] using isCavitySolution_one_inv_one_add_exp

/-- Global uniqueness of `aldousLogistic`: every $d = 1$ full-line cavity solution equals
`aldousLogistic`. -/
theorem eq_aldousLogistic_of_isCavitySolution_one {f : ℝ → ℝ}
    (hf : IsCavitySolution 1 f) : f = aldousLogistic := by
  obtain ⟨hrange, hint_raw, hfp_raw⟩ := (isCavitySolution_iff_integrableOn le_rfl f).mp hf
  have hint : ∀ u : ℝ, IntegrableOn f (Ioi u) volume := fun u ↦ by
    have h := hint_raw (-u)
    simp only [neg_neg, sub_self, rpow_zero, one_mul] at h
    exact h
  have hfp : ∀ x : ℝ, f x = exp (-∫ y in Ioi (-x), f y) := fun x ↦ by
    rw [hfp_raw x]
    simp
  have hint_ivl : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦ by
    rw [intervalIntegrable_iff]
    have hsub : uIoc a b ⊆ Ioi (min a b - 1) := fun y hy ↦ mem_Ioi.mpr (by linarith [hy.1])
    exact (hint (min a b - 1)).mono_set hsub
  have hsplit_ioi : ∀ u : ℝ,
      ∫ y in Ioi u, f y = (∫ y in Ioi (0 : ℝ), f y) - ∫ y in (0 : ℝ)..u, f y := fun u ↦ by
    rcases le_total 0 u with hu | hu
    · have hunion : Ioi (0 : ℝ) = Ioc 0 u ∪ Ioi u := (Ioc_union_Ioi_eq_Ioi hu).symm
      have hdisj : Disjoint (Ioc 0 u) (Ioi u) :=
        Set.disjoint_left.mpr fun _ hy1 hy2 ↦ not_lt_of_ge hy1.2 (mem_Ioi.mp hy2)
      have hint_ioc : IntegrableOn f (Ioc 0 u) volume :=
        (hint 0).mono_set Ioc_subset_Ioi_self
      have heq : ∫ y in Ioi (0 : ℝ), f y = (∫ y in Ioc 0 u, f y) + ∫ y in Ioi u, f y := by
        conv_lhs => rw [hunion]
        exact setIntegral_union hdisj measurableSet_Ioi hint_ioc (hint u)
      rw [intervalIntegral.integral_of_le hu]
      linarith
    · have hunion : Ioi u = Ioc u 0 ∪ Ioi (0 : ℝ) := (Ioc_union_Ioi_eq_Ioi hu).symm
      have hdisj : Disjoint (Ioc u 0) (Ioi (0 : ℝ)) :=
        Set.disjoint_left.mpr fun _ hy1 hy2 ↦ not_lt_of_ge hy1.2 (mem_Ioi.mp hy2)
      have hint_ioc : IntegrableOn f (Ioc u 0) volume :=
        (hint u).mono_set Ioc_subset_Ioi_self
      have heq : ∫ y in Ioi u, f y = (∫ y in Ioc u 0, f y) + ∫ y in Ioi (0 : ℝ), f y := by
        conv_lhs => rw [hunion]
        exact setIntegral_union hdisj measurableSet_Ioi hint_ioc (hint 0)
      rw [intervalIntegral.integral_symm u 0, intervalIntegral.integral_of_le hu]
      linarith
  have hprim_cont : Continuous (fun u : ℝ ↦ ∫ y in (0 : ℝ)..u, f y) :=
    continuous_primitive_of_mem_Icc_zero_one hint_ivl hrange 0
  have hf_cont : Continuous f := by
    have hfun : f = fun x : ℝ ↦
        exp (-((∫ y in Ioi (0 : ℝ), f y) - ∫ y in (0 : ℝ)..(-x), f y)) :=
      funext fun x ↦ by rw [hfp x, hsplit_ioi (-x)]
    rw [hfun]
    exact continuous_exp.comp
      (continuous_neg.comp (continuous_const.sub (hprim_cont.comp continuous_neg)))
  have hf_deriv : ∀ x ∈ (univ : Set ℝ), HasDerivAt f (-f (-x) * f x) x := fun x _ ↦ by
    have hright : HasDerivAt (fun u : ℝ ↦ ∫ y in (0 : ℝ)..u, f y) (f (-x)) (-x) :=
      intervalIntegral.integral_hasDerivAt_right (hint_ivl 0 (-x))
        (hf_cont.stronglyMeasurableAtFilter volume (𝓝 (-x))) hf_cont.continuousAt
    have hinner : HasDerivAt
        (fun w : ℝ ↦ -((∫ y in Ioi (0 : ℝ), f y) - ∫ y in (0 : ℝ)..(-w), f y))
        (-f (-x)) x := by
      have h1 := hright.comp x (hasDerivAt_id' x).neg
      have h2 := (hasDerivAt_const x (∫ y in Ioi (0 : ℝ), f y)).sub h1
      convert h2.neg using 1 <;> [rfl; ring]
    have hexp := hinner.exp
    have hfeq : (fun w : ℝ ↦ exp (-((∫ y in Ioi (0 : ℝ), f y) - ∫ y in (0 : ℝ)..(-w), f y))) =
        f := funext fun w ↦ by rw [hfp w, hsplit_ioi (-w)]
    have hfx : exp (-((∫ y in Ioi (0 : ℝ), f y) - ∫ y in (0 : ℝ)..(-x), f y)) = f x :=
      congrFun hfeq x
    rw [hfeq, hfx] at hexp
    exact hexp.congr_deriv (by ring)
  obtain ⟨hsum, hlog_form⟩ := eq_logistic_of_hasDerivAt_reflection
    convex_univ (mem_univ 0) (fun _ _ ↦ mem_univ _) (fun x _ ↦ hf.pos le_rfl x) hf_deriv
  have hc_one : 2 * f 0 = 1 := by
    have hlim1 : Tendsto (fun x : ℝ ↦ f x + f (-x)) atTop (𝓝 (2 * f 0)) :=
      (tendsto_const_nhds (x := 2 * f 0)).congr fun x ↦ (hsum x (mem_univ x)).symm
    have hlim2 : Tendsto (fun x : ℝ ↦ f x + f (-x)) atTop (𝓝 (0 + 1)) :=
      (hf.tendsto_atTop le_rfl).add ((hf.tendsto_atBot le_rfl).comp tendsto_neg_atTop_atBot)
    simpa using tendsto_nhds_unique hlim1 hlim2
  ext x
  rw [hlog_form x (mem_univ x), hc_one, one_mul, aldousLogistic_apply]

/-- Complete characterization of $d = 1$ full-line Mézard–Parisi cavity solutions. -/
theorem isCavitySolution_one_iff {f : ℝ → ℝ} :
    IsCavitySolution 1 f ↔ f = aldousLogistic :=
  ⟨eq_aldousLogistic_of_isCavitySolution_one, fun h ↦ h ▸ isCavitySolution_one_aldousLogistic⟩

end AldousLogistic

section LogisticCavityEntropy

/-- Series identity $\mathrm{Ent}_1(f_1) = \sum_{n = 0}^\infty \frac{1}{(n + 1)^2}$ for the
full-line cavity entropy of Aldous's logistic profile. -/
theorem cavityEntropy_one_aldousLogistic_eq_tsum :
    cavityEntropy 1 aldousLogistic = ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ 2) := by
  rw [cavityEntropy_apply, one_mul]
  have hint_tot : Integrable (fun x ↦ negMulLog (aldousLogistic x)) volume :=
    isCavitySolution_one_aldousLogistic.integrable_negMulLog le_rfl
  have hsol_mem : ∀ x : ℝ, aldousLogistic x ∈ Icc 0 1 :=
    isCavitySolution_one_aldousLogistic.mem_Icc
  have hnn_tot : ∀ x : ℝ, 0 ≤ negMulLog (aldousLogistic x) := fun x ↦
    negMulLog_nonneg (hsol_mem x).1 (hsol_mem x).2
  let g : ℕ → ℝ → ℝ := fun n x ↦ (1 - sigmoid x) * ((sigmoid x) ^ (n + 1) / (n + 1 : ℝ))
  have hg_nn : ∀ (n : ℕ) (x : ℝ), 0 ≤ g n x := fun n x ↦
    mul_nonneg (sub_nonneg.mpr (sigmoid_le_one x))
      (div_nonneg (pow_nonneg (sigmoid_nonneg x) _) (by positivity))
  have hg_cont : ∀ n : ℕ, Continuous (g n) := fun n ↦
    (continuous_const.sub continuous_sigmoid).mul
      ((continuous_sigmoid.pow (n + 1)).div_const _)
  have hsum_pt : ∀ x : ℝ, HasSum (fun n : ℕ ↦ g n x) (negMulLog (aldousLogistic x)) := fun x ↦ by
    have habs : |sigmoid x| < 1 := by
      rw [abs_of_pos (sigmoid_pos x)]
      exact sigmoid_lt_one x
    have hlog := (hasSum_pow_div_log_of_abs_lt_one habs).mul_left (1 - sigmoid x)
    have hald : aldousLogistic x = 1 - sigmoid x := by
      rw [aldousLogistic_eq_sigmoid_neg, sigmoid_neg]
    have hval : (1 - sigmoid x) * (-log (1 - sigmoid x)) = negMulLog (aldousLogistic x) := by
      rw [hald, negMulLog_def]
      ring
    rwa [hval] at hlog
  have hg_int : ∀ n : ℕ, Integrable (g n) volume := fun n ↦ by
    refine hint_tot.mono' (hg_cont n).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn n x)]
    simpa using sum_le_hasSum ({n} : Finset ℕ) (fun k _ ↦ hg_nn k x) (hsum_pt x)
  have hg_val : ∀ n : ℕ, ∫ x : ℝ, g n x = 1 / ((n + 1 : ℝ) ^ 2) := fun n ↦ by
    let F : ℝ → ℝ := fun x ↦ (sigmoid x) ^ (n + 1) / ((n + 1 : ℝ) ^ 2)
    have hn_ne : (n + 1 : ℝ) ≠ 0 := by positivity
    have hF_deriv : ∀ x : ℝ, HasDerivAt F (g n x) x := fun x ↦ by
      have hp : HasDerivAt (fun w : ℝ ↦ (sigmoid w) ^ (n + 1))
          ((n + 1 : ℝ) * (sigmoid x) ^ n * (sigmoid x * (1 - sigmoid x))) x := by
        convert (hasDerivAt_sigmoid x).pow (n + 1) using 1
        simp
      refine (hp.div_const ((n + 1 : ℝ) ^ 2)).congr_deriv ?_
      dsimp [g]
      rw [pow_succ]
      field_simp
      ring
    have hF_bot : Tendsto F atBot (𝓝 0) := by
      have hp : Tendsto (fun x : ℝ ↦ (sigmoid x) ^ (n + 1)) atBot (𝓝 (0 ^ (n + 1))) :=
        tendsto_sigmoid_atBot.pow (n + 1)
      simpa [F] using hp.div_const ((n + 1 : ℝ) ^ 2)
    have hF_top : Tendsto F atTop (𝓝 (1 / ((n + 1 : ℝ) ^ 2))) := by
      have hp : Tendsto (fun x : ℝ ↦ (sigmoid x) ^ (n + 1)) atTop (𝓝 (1 ^ (n + 1))) :=
        tendsto_sigmoid_atTop.pow (n + 1)
      simpa [F] using hp.div_const ((n + 1 : ℝ) ^ 2)
    simpa using integral_of_hasDerivAt_of_tendsto hF_deriv (hg_int n) hF_bot hF_top
  have hzeta_summable : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ 2)) := by
    have hz := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa [Nat.cast_add, Nat.cast_one] using hz.summable
  have hlint_eq : ∫⁻ x : ℝ, ENNReal.ofReal (negMulLog (aldousLogistic x)) =
      ENNReal.ofReal (∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ 2)) := by
    have hpt_enn : ∀ x : ℝ, ENNReal.ofReal (negMulLog (aldousLogistic x)) =
        ∑' n : ℕ, ENNReal.ofReal (g n x) := fun x ↦ by
      rw [← (hsum_pt x).tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hg_nn n x) (hsum_pt x).summable]
    simp_rw [hpt_enn]
    rw [lintegral_tsum fun n ↦ (hg_cont n).measurable.ennreal_ofReal.aemeasurable]
    have hterm : ∀ n : ℕ, ∫⁻ x : ℝ, ENNReal.ofReal (g n x) =
        ENNReal.ofReal (1 / ((n + 1 : ℝ) ^ 2)) := fun n ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hg_int n)
        (Eventually.of_forall fun x ↦ hg_nn n x), hg_val n]
    simp_rw [hterm]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hzeta_summable).symm
  have hint_nn : 0 ≤ ∫ x : ℝ, negMulLog (aldousLogistic x) := integral_nonneg hnn_tot
  have htsum_nn : 0 ≤ ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ 2) :=
    tsum_nonneg fun _ ↦ by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint_tot (Eventually.of_forall hnn_tot)] at hlint_eq
  exact (ENNReal.toReal_ofReal hint_nn).symm.trans
    (congrArg ENNReal.toReal hlint_eq |>.trans (ENNReal.toReal_ofReal htsum_nn))

/-- Exact Basel evaluation $\mathrm{Ent}_1(f_1) = \pi^2 / 6$ of the full-line cavity entropy of
Aldous's logistic solution. -/
theorem cavityEntropy_one_aldousLogistic :
    cavityEntropy 1 aldousLogistic = π ^ 2 / 6 := by
  rw [cavityEntropy_one_aldousLogistic_eq_tsum]
  have hz := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at hz
  exact hz.tsum_eq

/-- Uniform exponential domination $0 \le \eta(f_{1, \lambda}(x)) \le 4 e^{-|x| / 2}$ for all
$x \in [-\lambda, \lambda]$. -/
theorem negMulLog_truncatedLogistic_le {lam x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    negMulLog (truncatedLogistic lam x) ≤ 4 * exp (-|x| / 2) := by
  have hlam : 0 ≤ lam := by linarith [hx.1, hx.2]
  set c := truncatedLogisticRate lam
  have hc_mem : c ∈ Icc 1 2 := truncatedLogisticRate_mem_Icc hlam
  have hf_nn : 0 ≤ truncatedLogistic lam x :=
    ((isTruncatedCavitySolution_one_truncatedLogistic lam).mem_Icc hx).1
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0]
    have hfx_le : truncatedLogistic lam x ≤ (2 * exp (-x / 2)) ^ 2 := by
      rw [truncatedLogistic_apply]
      have hexp_le : exp x ≤ 1 + exp (c * x) := by
        have h1 : exp x ≤ exp (c * x) := exp_le_exp.mpr (by nlinarith [hc_mem.1])
        linarith
      calc c / (1 + exp (c * x)) ≤ 2 / exp x := by
            refine div_le_div₀ zero_le_two hc_mem.2 (exp_pos x) hexp_le
        _ = 2 * exp (-x) := by rw [exp_neg, div_eq_mul_inv]
        _ ≤ 4 * exp (-x) := by linarith [exp_pos (-x)]
        _ = (2 * exp (-x / 2)) ^ 2 := by
            have hsq : (exp (-x / 2)) ^ 2 = exp (-x) := by
              rw [← exp_nat_mul]; congr 1; ring
            rw [mul_pow, hsq]; ring
    have hsqrt_le : √(truncatedLogistic lam x) ≤ 2 * exp (-x / 2) :=
      (sqrt_le_sqrt hfx_le).trans_eq (sqrt_sq (by positivity))
    exact (negMulLog_le_two_mul_sqrt hf_nn).trans (by linarith)
  · rw [abs_of_neg hx0, neg_neg]
    have h1_sub : 1 - truncatedLogistic lam x ≤ exp (c * x) := by
      rw [truncatedLogistic_apply]
      have hden : 0 < 1 + exp (c * x) := by positivity
      have hsub : 1 - c / (1 + exp (c * x)) = (1 - c + exp (c * x)) / (1 + exp (c * x)) := by
        field_simp; ring
      rw [hsub, div_le_iff₀ hden]
      have hexp_nn : 0 ≤ exp (c * x) := (exp_pos _).le
      nlinarith [hc_mem.1, sq_nonneg (exp (c * x))]
    have hexp_le : exp (c * x) ≤ 4 * exp (x / 2) := by
      have hle : exp (c * x) ≤ exp (x / 2) := exp_le_exp.mpr (by nlinarith [hc_mem.1])
      linarith [exp_pos (x / 2)]
    exact (negMulLog_le_one_sub_self hf_nn).trans (h1_sub.trans hexp_le)

private lemma integrable_four_mul_exp_neg_abs_div_two :
    Integrable (fun x : ℝ ↦ 4 * exp (-|x| / 2)) volume := by
  have hint_ioi : IntegrableOn (fun x : ℝ ↦ exp (-(1 / 2) * x)) (Ioi 0) volume := by
    let G : ℝ → ℝ := fun x ↦ - 2 * exp (-(1 / 2) * x)
    have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt G (exp (-(1 / 2) * x)) x := fun x _ ↦ by
      have hraw := (((hasDerivAt_id' x).const_mul (-(1 / 2 : ℝ))).exp).const_mul (-2 : ℝ)
      exact hraw.congr_deriv (by ring)
    have hlim : Tendsto G atTop (𝓝 0) := by
      have hexp : Tendsto (fun x : ℝ ↦ exp (-(1 / 2) * x)) atTop (𝓝 0) :=
        tendsto_exp_comp_nhds_zero.mpr
          (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
      simpa [G] using hexp.const_mul (-2)
    exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun _ _ ↦ (exp_pos _).le) hlim
  have hint_pos : IntegrableOn (fun x : ℝ ↦ 4 * exp (-|x| / 2)) (Ioi 0) volume := by
    refine IntegrableOn.congr_fun (hint_ioi.const_mul 4) (fun x hx ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos (mem_Ioi.mp hx)]
    ring_nf
  have hint_neg : IntegrableOn (fun x : ℝ ↦ 4 * exp (-|x| / 2)) (Iic 0) volume := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by ext x; simp
    have hon_ici : IntegrableOn (fun x : ℝ ↦ 4 * exp (-|x| / 2)) (Ici 0) volume :=
      Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hint_pos
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding
      (f := fun x : ℝ ↦ 4 * exp (-|x| / 2)) (s := Iic 0)
    rw [hpre] at hcomp
    refine hcomp.mp ?_
    simpa [Function.comp_def, abs_neg] using hon_ici
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hint_neg.union hint_pos

/-- Dominated convergence of the truncated logistic cavity entropy
$\lim_{\lambda \to +\infty} \mathrm{Ent}_{1, \lambda}(f_{1, \lambda}) = \pi^2 / 6$. -/
theorem tendsto_truncatedCavityEntropy_one_truncatedLogistic :
    Tendsto (fun lam ↦ truncatedCavityEntropy 1 lam (truncatedLogistic lam))
      atTop (𝓝 (π ^ 2 / 6)) := by
  rw [← cavityEntropy_one_aldousLogistic, cavityEntropy_apply, one_mul]
  let F : ℝ → ℝ → ℝ := fun lam x ↦
    (Icc (-lam) lam).indicator (fun y ↦ negMulLog (truncatedLogistic lam y)) x
  have hF_eq : ∀ lam : ℝ, truncatedCavityEntropy 1 lam (truncatedLogistic lam) =
      ∫ x : ℝ, F lam x := fun lam ↦ by
    rw [truncatedCavityEntropy_apply, one_mul, ← integral_indicator measurableSet_Icc]
  simp_rw [hF_eq]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ ↦ 4 * exp (-|x| / 2)) ?_ ?_ integrable_four_mul_exp_neg_abs_div_two ?_
  · refine Eventually.of_forall fun lam ↦ ?_
    have hcont : Continuous (fun y : ℝ ↦ negMulLog (truncatedLogistic lam y)) := by
      refine continuous_negMulLog.comp ?_
      rw [truncatedLogistic_def]
      exact continuous_const.div
        (continuous_const.add (continuous_exp.comp (continuous_const.mul continuous_id)))
        fun y ↦ (by positivity : 0 < 1 + exp (truncatedLogisticRate lam * y)).ne'
    exact hcont.aestronglyMeasurable.indicator measurableSet_Icc
  · refine Eventually.of_forall fun lam ↦ Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ Icc (-lam) lam
    · simp only [F, indicator_of_mem hx]
      have hmem := (isTruncatedCavitySolution_one_truncatedLogistic lam).mem_Icc hx
      rw [Real.norm_eq_abs, abs_of_nonneg (negMulLog_nonneg hmem.1 hmem.2)]
      exact negMulLog_truncatedLogistic_le hx
    · simp only [F, indicator_of_notMem hx, norm_zero]
      positivity
  · refine Eventually.of_forall fun x ↦ ?_
    have hlim_val : Tendsto (fun lam : ℝ ↦ negMulLog (truncatedLogistic lam x))
        atTop (𝓝 (negMulLog (aldousLogistic x))) := by
      have hfrac : Tendsto (fun lam : ℝ ↦ truncatedLogistic lam x)
          atTop (𝓝 (aldousLogistic x)) := by
        have hnum := tendsto_truncatedLogisticRate_atTop
        have hden : Tendsto (fun lam : ℝ ↦ 1 + exp (truncatedLogisticRate lam * x))
            atTop (𝓝 (1 + exp (1 * x))) :=
          tendsto_const_nhds.add
            ((continuous_exp.tendsto (1 * x)).comp (hnum.mul_const x))
        have hdiv : Tendsto (fun lam : ℝ ↦ truncatedLogisticRate lam /
            (1 + exp (truncatedLogisticRate lam * x))) atTop (𝓝 (1 / (1 + exp (1 * x)))) :=
          (hnum.div hden (by positivity)).congr fun _ ↦ rfl
        simpa only [truncatedLogistic_apply, aldousLogistic_apply, one_mul] using hdiv
      exact (continuous_negMulLog.tendsto _).comp hfrac
    refine hlim_val.congr' ?_
    filter_upwards [Ici_mem_atTop |x|] with lam hlam
    have hx_mem : x ∈ Icc (-lam) lam := abs_le.mp hlam
    simp only [F, indicator_of_mem hx_mem]

/-- Along every family $(\mathrm{sol}_\lambda)_{\lambda > 0}$ of $d = 1$ truncated cavity
solutions, $\lim_{\lambda \to +\infty} \mathrm{Ent}_{1, \lambda}(\mathrm{sol}_\lambda) =
\pi^2 / 6$. -/
theorem tendsto_truncatedCavityEntropy_one_of_isTruncatedCavitySolution
    {sol : ℝ → ℝ → ℝ}
    (hsol : ∀ {lam : ℝ}, 0 < lam → IsTruncatedCavitySolution 1 lam (sol lam)) :
    Tendsto (fun lam ↦ truncatedCavityEntropy 1 lam (sol lam)) atTop (𝓝 (π ^ 2 / 6)) := by
  refine tendsto_truncatedCavityEntropy_one_truncatedLogistic.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with lam hlam
  exact (truncatedCavityEntropy_congr_eqOn 1 lam
    (eqOn_truncatedLogistic_of_isTruncatedCavitySolution_one (hsol hlam))).symm

end LogisticCavityEntropy

end ProbabilityTheory
