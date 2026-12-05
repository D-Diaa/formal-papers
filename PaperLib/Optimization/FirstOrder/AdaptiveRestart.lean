/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.RestartedFastGradient
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Adaptive Restart of Accelerated Gradient Methods under Sublevel Quadratic Growth

Sublevel local quadratic growth on closed convex sets, projected-gradient descent and residual
suboptimality bounds on Hilbert spaces, and the adaptive restart accelerated projected-gradient
method (`AdaRes`) of Fercoq and Qu with logarithmic complexity under unknown quadratic growth
modulus, proved under standard Lean axioms.

## Literature

* Olivier Fercoq and Zheng Qu, "Adaptive restart of accelerated gradient methods under local
  quadratic growth condition", *IMA Journal of Numerical Analysis* 39(4):2069–2095 (2019).

## Main declarations

* `Optimization.HasSublevelQuadraticGrowthOn`, `Optimization.metricProjGradStep`,
  `Optimization.metricProjGradStep_descent`, `Optimization.metricProjGradStep_sub_le_of_sublevelQG`,
  `Optimization.metricProjGradStep_sub_le_eps_of_sublevelQG`.
* `Optimization.adaResEpochSteps`, `Optimization.adaResInnerStep`,
  `Optimization.rfgmEpoch_sub_le_of_sublevelQG`,
  `Optimization.norm_metricProjGradStep_iterate_adaResInnerStep_sq_le`, `Optimization.AdaResOutput`,
  `Optimization.adaResFeasible`, `Optimization.adaRes`, `Optimization.adaRes_mem`,
  `Optimization.adaResFeasible_stage_le`, `Optimization.adaRes_stage_le`,
  `Optimization.adaRes_sub_le`, `Optimization.adaRes_sub_le_max`,
  `Optimization.adaResFeasible_steps_le_of_le`, `Optimization.adaRes_steps_le_of_le`,
  `Optimization.adaRes_steps_le_of_gt`, `Optimization.adaRes_steps_le_of_gt_coarse`.
* `Optimization.not_hasSublevelQuadraticGrowthOn_pow_four_div_four`.
-/

public section

noncomputable section

open Set
open scoped NNReal RealInnerProductSpace

namespace Optimization

open PaperLib.Optimization (HasQuadraticGrowthOn rfgmEpoch rfgmEpoch_def rfgmEpoch_mem)
open Real TauCeti

section SublevelQuadraticGrowth

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Sublevel `μ`-quadratic growth of `f : H → ℝ` on `P : Set H` at threshold `v : ℝ`. -/
def HasSublevelQuadraticGrowthOn (f : H → ℝ) (P : Set H) (v μ : ℝ) : Prop :=
  0 < μ ∧ Convex ℝ P ∧ IsClosed P ∧ (∃ xStar ∈ P, ∀ y ∈ P, f xStar ≤ f y) ∧
    ∀ z ∈ P, f z ≤ v →
      ∃ xBar ∈ P, (∀ y ∈ P, f xBar ≤ f y) ∧ μ / 2 * ‖z - xBar‖ ^ 2 ≤ f z - f xBar

/-- Defining formula for `Optimization.HasSublevelQuadraticGrowthOn`. -/
theorem hasSublevelQuadraticGrowthOn_def (f : H → ℝ) (P : Set H) (v μ : ℝ) :
    HasSublevelQuadraticGrowthOn f P v μ =
      (0 < μ ∧ Convex ℝ P ∧ IsClosed P ∧ (∃ xStar ∈ P, ∀ y ∈ P, f xStar ≤ f y) ∧
        ∀ z ∈ P, f z ≤ v →
          ∃ xBar ∈ P, (∀ y ∈ P, f xBar ≤ f y) ∧ μ / 2 * ‖z - xBar‖ ^ 2 ≤ f z - f xBar) := by rfl

@[simp, grind =]
theorem hasSublevelQuadraticGrowthOn_iff {f : H → ℝ} {P : Set H} {v μ : ℝ} :
    HasSublevelQuadraticGrowthOn f P v μ ↔
      0 < μ ∧ Convex ℝ P ∧ IsClosed P ∧ (∃ xStar ∈ P, ∀ y ∈ P, f xStar ≤ f y) ∧
        ∀ z ∈ P, f z ≤ v →
          ∃ xBar ∈ P, (∀ y ∈ P, f xBar ≤ f y) ∧ μ / 2 * ‖z - xBar‖ ^ 2 ≤ f z - f xBar := by rfl

namespace HasSublevelQuadraticGrowthOn

variable {f : H → ℝ} {P : Set H} {v v' μ μ' : ℝ}

/-- Positivity of `μ`. -/
theorem pos (h : HasSublevelQuadraticGrowthOn f P v μ) : 0 < μ := h.1

/-- Convexity of `P`. -/
theorem convex (h : HasSublevelQuadraticGrowthOn f P v μ) : Convex ℝ P := h.2.1

/-- Closedness of `P`. -/
theorem isClosed (h : HasSublevelQuadraticGrowthOn f P v μ) : IsClosed P := h.2.2.1

/-- Existence of a global minimizer on `P`. -/
theorem exists_minimizer (h : HasSublevelQuadraticGrowthOn f P v μ) :
    ∃ xStar ∈ P, ∀ y ∈ P, f xStar ≤ f y := h.2.2.2.1

/-- Nonemptiness of `P`. -/
theorem nonempty (h : HasSublevelQuadraticGrowthOn f P v μ) : P.Nonempty :=
  let ⟨xStar, hxStar, _⟩ := h.exists_minimizer; ⟨xStar, hxStar⟩

/-- Sublevel quadratic growth witness for `z ∈ P` with `f z ≤ v`. -/
theorem exists_isMinOn_of_le (h : HasSublevelQuadraticGrowthOn f P v μ) {z : H} (hz : z ∈ P)
    (hfz : f z ≤ v) :
    ∃ xBar ∈ P, (∀ y ∈ P, f xBar ≤ f y) ∧ μ / 2 * ‖z - xBar‖ ^ 2 ≤ f z - f xBar :=
  h.2.2.2.2 z hz hfz

/-- Monotonicity of `HasSublevelQuadraticGrowthOn` in `0 < μ' ≤ μ`. -/
theorem mono_mu (h : HasSublevelQuadraticGrowthOn f P v μ) (hμ' : 0 < μ') (hle : μ' ≤ μ) :
    HasSublevelQuadraticGrowthOn f P v μ' := by
  refine ⟨hμ', h.convex, h.isClosed, h.exists_minimizer, fun z hz hfz ↦ ?_⟩
  obtain ⟨xBar, hxBar, hmin, hg⟩ := h.exists_isMinOn_of_le hz hfz
  exact ⟨xBar, hxBar, hmin, (by gcongr : μ' / 2 * ‖z - xBar‖ ^ 2 ≤ μ / 2 * _).trans hg⟩

/-- Monotonicity of `HasSublevelQuadraticGrowthOn` under lowering the threshold `v' ≤ v`. -/
theorem mono_level (h : HasSublevelQuadraticGrowthOn f P v μ) (hv : v' ≤ v) :
    HasSublevelQuadraticGrowthOn f P v' μ :=
  ⟨h.pos, h.convex, h.isClosed, h.exists_minimizer,
    fun _ hz hfz ↦ h.exists_isMinOn_of_le hz (hfz.trans hv)⟩

end HasSublevelQuadraticGrowthOn

/-- Global `HasQuadraticGrowthOn` implies `HasSublevelQuadraticGrowthOn` at every level `v`. -/
theorem HasQuadraticGrowthOn.hasSublevelQuadraticGrowthOn {f : H → ℝ} {P : Set H} {μ : ℝ}
    (h : HasQuadraticGrowthOn f P μ) (hmin : ∃ xStar ∈ P, ∀ y ∈ P, f xStar ≤ f y) (v : ℝ) :
    HasSublevelQuadraticGrowthOn f P v μ :=
  ⟨h.pos, h.convex, h.isClosed, hmin, fun _ hz _ ↦ h.exists_isMinOn hz⟩

end SublevelQuadraticGrowth

section ProjectedGradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {f : H → ℝ} {g : H → H} {P : Set H} {L v μ ε : ℝ}

/-- Projected-gradient operator `Π_P(y - (1 / L) • g y)` onto `P` with step size `1 / L`. -/
def metricProjGradStep (g : H → H) (P : Set H) (L : ℝ) (y : H) : H :=
  metricProj P (y - (1 / L) • g y)

/-- Defining formula for `Optimization.metricProjGradStep`. -/
theorem metricProjGradStep_def (g : H → H) (P : Set H) (L : ℝ) :
    metricProjGradStep g P L = fun y ↦ metricProj P (y - (1 / L) • g y) := by rfl

@[simp, grind =]
theorem metricProjGradStep_apply (g : H → H) (P : Set H) (L : ℝ) (y : H) :
    metricProjGradStep g P L y = metricProj P (y - (1 / L) • g y) := by rfl

/-- Feasibility of `metricProjGradStep` on nonempty closed convex `P`. -/
theorem metricProjGradStep_mem (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P)
    (g : H → H) (L : ℝ) (y : H) : metricProjGradStep g P L y ∈ P :=
  metricProj_mem hne hclosed hconv _

/-- Consistency with `TauCeti.proxGradStep` for `TauCeti.erealIndicator P` (`0 < L`). -/
theorem proxGradStep_erealIndicator_eq_metricProjGradStep (hne : P.Nonempty) (hclosed : IsClosed P)
    (hconv : Convex ℝ P) (g : H → H) (hL : 0 < L) (y : H) :
    proxGradStep g (TauCeti.erealIndicator P) (toNNReal (1 / L)) y =
      metricProjGradStep g P L y := by
  set γ : ℝ≥0 := toNNReal (1 / L); have hγ : 0 < γ := toNNReal_pos.2 (one_div_pos.2 hL)
  have hψ := isProper_erealIndicator_iff.2 hne
  have hlsc := lowerSemicontinuous_erealIndicator_iff.2 hclosed
  have hepi := convex_epigraph_erealIndicator_iff.2 hconv
  rw [proxGradStep_def, metricProjGradStep_apply, coe_toNNReal _ (one_div_nonneg.2 hL.le)]
  set z := y - (1 / L) • g y; set p := proximalMap (TauCeti.erealIndicator P) γ z
  have hpP : p ∈ P :=
    not_not.1 (TauCeti.erealIndicator_eq_top_iff.not.1 (apply_proximalMap_ne_top hψ hepi hlsc hγ z))
  refine (eq_metricProj_iff hne hclosed hconv).2 ⟨hpP, fun w hw ↦ ?_⟩
  have hmin := moreauEnvelope_add_div_le_toReal_add_div hψ hepi hlsc hγ z (z := w) (by simp [hw])
  rw [moreauEnvelope_eq_toReal_add_div hψ hepi hlsc hγ z, TauCeti.erealIndicator_of_mem hpP,
    TauCeti.erealIndicator_of_mem hw, EReal.toReal_zero, zero_add, zero_add, ← add_div,
    div_le_div_iff_of_pos_right (by positivity)] at hmin
  linarith [show ‖z - w‖ ^ 2 = ‖z - p‖ ^ 2 - 2 * ⟪z - p, w - p⟫ + ‖w - p‖ ^ 2 by
    rw [show z - w = (z - p) - (w - p) by abel, norm_sub_sq_real]]

private lemma inner_grad_metricProjGradStep_le (hne : P.Nonempty) (hclosed : IsClosed P)
    (hconv : Convex ℝ P) (g : H → H) (hL : 0 < L) (y : H) {w : H} (hw : w ∈ P) :
    ⟪g y, metricProjGradStep g P L y - w⟫ ≤
      L * ⟪y - metricProjGradStep g P L y, metricProjGradStep g P L y - w⟫ := by
  set xP := metricProjGradStep g P L y; have := hL.ne'
  have hvi := inner_sub_metricProj_le_zero hne hclosed hconv (y - (1 / L) • g y) hw
  change ⟪(y - (1 / L) • g y) - xP, w - xP⟫ ≤ 0 at hvi
  rw [show (y - (1 / L) • g y) - xP = (y - xP) - (1 / L) • g y by abel,
    inner_sub_left, real_inner_smul_left] at hvi
  have hmul := mul_nonpos_of_nonneg_of_nonpos hL.le hvi
  rw [show L * (⟪y - xP, w - xP⟫ - 1 / L * ⟪g y, w - xP⟫) =
      L * ⟪y - xP, w - xP⟫ - ⟪g y, w - xP⟫ by field_simp] at hmul
  rw [show xP - w = -(w - xP) by abel, inner_neg_right, inner_neg_right]; linarith

/-- Sufficient descent `f x⁺ ≤ f y - (L / 2) * ‖x⁺ - y‖ ^ 2` at feasible `y ∈ P` (`0 < L`). -/
theorem metricProjGradStep_descent (hclosed : IsClosed P) (hconv : Convex ℝ P) (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f g) {y : H} (hy : y ∈ P) :
    f (metricProjGradStep g P L y) ≤ f y - L / 2 * ‖metricProjGradStep g P L y - y‖ ^ 2 := by
  have hvi := inner_grad_metricProjGradStep_le ⟨y, hy⟩ hclosed hconv g hL y hy
  rw [show y - metricProjGradStep g P L y = -(metricProjGradStep g P L y - y) by abel,
    inner_neg_left, real_inner_self_eq_norm_sq] at hvi
  linarith [hsmooth.apply_le_add_inner_add_div_norm_sq y (metricProjGradStep g P L y)]

/-- Squared projected-gradient step bound `‖x⁺ - y‖ ^ 2 ≤ (2 / L) * (f y - f xStar)` on `P`. -/
theorem norm_metricProjGradStep_sub_sq_le (hclosed : IsClosed P) (hconv : Convex ℝ P) (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f g) {y xStar : H} (hy : y ∈ P)
    (hmin : ∀ w ∈ P, f xStar ≤ f w) :
    ‖metricProjGradStep g P L y - y‖ ^ 2 ≤ 2 / L * (f y - f xStar) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hL]
  linarith [metricProjGradStep_descent hclosed hconv hL hsmooth hy,
    hmin _ (metricProjGradStep_mem ⟨y, hy⟩ hclosed hconv g L y)]

/-- Residual suboptimality bound `f x⁺ - f xStar ≤ (3 * L ^ 2 / μ) * ‖x⁺ - y‖ ^ 2` under
convexity, `L`-smoothness, and sublevel `μ`-quadratic growth (`μ ≤ L`) when `f x⁺ ≤ v`. -/
theorem metricProjGradStep_sub_le_of_sublevelQG (hf_conv : ConvexOn ℝ univ f) (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f g) (hQG : HasSublevelQuadraticGrowthOn f P v μ)
    (hμL : μ ≤ L) {y xStar : H} (hxStar : xStar ∈ P) (hmin : ∀ w ∈ P, f xStar ≤ f w)
    (hv : f (metricProjGradStep g P L y) ≤ v) :
    f (metricProjGradStep g P L y) - f xStar ≤
      3 * L ^ 2 / μ * ‖metricProjGradStep g P L y - y‖ ^ 2 := by
  set xP := metricProjGradStep g P L y; have hμ := hQG.pos; have := hμ.ne'
  obtain ⟨xBar, hxBar, hmin_bar, hg⟩ :=
    hQG.exists_isMinOn_of_le (metricProjGradStep_mem hQG.nonempty hQG.isClosed hQG.convex g L y) hv
  have hup := hsmooth.apply_le_add_inner_add_div_norm_sq y xP
  have hcvx := hf_conv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt y) xBar
  have hlin : ⟪g y, xP - y⟫ - ⟪g y, xBar - y⟫ = ⟪g y, xP - xBar⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  have hvi := inner_grad_metricProjGradStep_le hQG.nonempty hQG.isClosed hQG.convex g hL y hxBar
  have hcs : L * ⟪y - xP, xP - xBar⟫ ≤ L * ‖xP - y‖ * ‖xP - xBar‖ := by
    have h1 := real_inner_le_norm (y - xP) (xP - xBar); rw [norm_sub_rev] at h1; nlinarith
  have hyoung : L * ‖xP - y‖ * ‖xP - xBar‖ ≤
      L ^ 2 / μ * ‖xP - y‖ ^ 2 + μ / 4 * ‖xP - xBar‖ ^ 2 := by
    have hq : 0 ≤ (2 * L * ‖xP - y‖ - μ * ‖xP - xBar‖) ^ 2 := sq_nonneg _
    have heq : 4 * μ * (L ^ 2 / μ * ‖xP - y‖ ^ 2 + μ / 4 * ‖xP - xBar‖ ^ 2) =
        4 * L ^ 2 * ‖xP - y‖ ^ 2 + μ ^ 2 * ‖xP - xBar‖ ^ 2 := by field_simp
    exact le_of_mul_le_mul_left (by nlinarith) (by positivity : 0 < 4 * μ)
  rw [le_antisymm (hmin_bar xStar hxStar) (hmin xBar hxBar)] at hg hcvx
  have hmid : f xP - f xStar ≤ (2 * (L ^ 2 / μ) + L) * ‖xP - y‖ ^ 2 := by
    have h1 : μ / 4 * ‖xP - xBar‖ ^ 2 = (1 / 2 : ℝ) * (μ / 2 * ‖xP - xBar‖ ^ 2) := by ring
    have h2 : (2 * (L ^ 2 / μ) + L) * ‖xP - y‖ ^ 2 =
        2 * (L ^ 2 / μ * ‖xP - y‖ ^ 2) + L * ‖xP - y‖ ^ 2 := by ring
    linarith
  exact hmid.trans (mul_le_mul_of_nonneg_right (by
    linarith [(le_div_iff₀ hμ).2 (by nlinarith : L * μ ≤ L ^ 2),
      show 3 * L ^ 2 / μ = 3 * (L ^ 2 / μ) by ring]) (sq_nonneg _))

/-- Stopping certificate: if `L ^ 2 * ‖x⁺ - y‖ ^ 2 ≤ ε * μ / 8` (`0 ≤ ε`, `μ ≤ L`), then
`f x⁺ - f xStar ≤ ε`. -/
theorem metricProjGradStep_sub_le_eps_of_sublevelQG (hf_conv : ConvexOn ℝ univ f) (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f g) (hQG : HasSublevelQuadraticGrowthOn f P v μ)
    (hμL : μ ≤ L) {y xStar : H} (hxStar : xStar ∈ P) (hmin : ∀ w ∈ P, f xStar ≤ f w)
    (hv : f (metricProjGradStep g P L y) ≤ v) (hε : 0 ≤ ε)
    (hstop : L ^ 2 * ‖metricProjGradStep g P L y - y‖ ^ 2 ≤ ε * μ / 8) :
    f (metricProjGradStep g P L y) - f xStar ≤ ε := by
  have hres := metricProjGradStep_sub_le_of_sublevelQG hf_conv hL hsmooth hQG hμL hxStar hmin hv
  have hmul : 3 * L ^ 2 / μ * ‖metricProjGradStep g P L y - y‖ ^ 2 ≤ 3 / 8 * ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hQG.pos]; linarith
  linarith

end ProjectedGradient

section AdaptiveRestart

/-- Inner accelerated projected-gradient epoch length `max 1 ⌈2 √(e / μRel) - 1⌉` (Fercoq–Qu). -/
def adaResEpochSteps (μRel : ℝ) : ℕ := max 1 ⌈2 * √(exp 1 / μRel) - 1⌉₊

/-- Defining formula for `Optimization.adaResEpochSteps`. -/
theorem adaResEpochSteps_def (μRel : ℝ) :
    adaResEpochSteps μRel = max 1 ⌈2 * √(exp 1 / μRel) - 1⌉₊ := by rfl

/-- `adaResEpochSteps μRel` is always at least `1`. -/
theorem one_le_adaResEpochSteps (μRel : ℝ) : 1 ≤ adaResEpochSteps μRel := le_max_left _ _

/-- For `0 < μRel ≤ 1`, `adaResEpochSteps μRel` equals `⌈2 √(e / μRel) - 1⌉`. -/
theorem adaResEpochSteps_eq_ceil {μRel : ℝ} (hpos : 0 < μRel) (hle : μRel ≤ 1) :
    adaResEpochSteps μRel = ⌈2 * √(exp 1 / μRel) - 1⌉₊ := by
  rw [adaResEpochSteps_def, max_eq_right_iff, Nat.one_le_iff_ne_zero]
  have hdiv : 1 < exp 1 / μRel := (one_lt_div hpos).2 (by linarith [one_lt_exp_iff.2 zero_lt_one])
  exact (Nat.ceil_pos.2 (by linarith [(lt_sqrt zero_le_one).2 (by simpa using hdiv)])).ne'

/-- Upper bound `(adaResEpochSteps μRel : ℝ) ≤ 2 * √(e / μRel)` for `0 < μRel ≤ 4 * e`. -/
theorem adaResEpochSteps_le_two_mul_sqrt {μRel : ℝ} (hpos : 0 < μRel) (hle : μRel ≤ 4 * exp 1) :
    (adaResEpochSteps μRel : ℝ) ≤ 2 * √(exp 1 / μRel) := by
  have hdiv : 1 / 4 ≤ exp 1 / μRel := (div_le_div_iff₀ (by norm_num) hpos).2 (by linarith)
  have hsq : 1 / 2 ≤ √(exp 1 / μRel) := (le_sqrt (by norm_num) (by positivity)).2 (by linarith)
  rw [adaResEpochSteps_def, Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith)
    (by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * √(exp 1 / μRel) - 1)])

/-- Momentum weight lower bound `e / μRel ≤ nesterovWeight (adaResEpochSteps μRel - 1) ^ 2`. -/
theorem exp_one_div_le_nesterovWeight_sq {μRel : ℝ} (hpos : 0 < μRel) :
    exp 1 / μRel ≤ nesterovWeight (adaResEpochSteps μRel - 1) ^ 2 := by
  have hwt := half_add_two_le_nesterovWeight (adaResEpochSteps μRel - 1)
  rw [Nat.cast_sub (one_le_adaResEpochSteps μRel), Nat.cast_one] at hwt
  have hceil : 2 * √(exp 1 / μRel) - 1 ≤ (adaResEpochSteps μRel : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hsq := pow_le_pow_left₀ (sqrt_nonneg _)
    (by linarith : √(exp 1 / μRel) ≤ nesterovWeight (adaResEpochSteps μRel - 1)) 2
  rwa [sq_sqrt (by positivity)] at hsq

/-- Contraction bound `1 / (nesterovWeight (adaResEpochSteps μRel - 1) ^ 2 * μRel) ≤ e⁻¹`. -/
theorem inv_nesterovWeight_sq_mul_le_exp_neg_one {μRel : ℝ} (hpos : 0 < μRel) :
    1 / (nesterovWeight (adaResEpochSteps μRel - 1) ^ 2 * μRel) ≤ exp (-1) := by
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (exp_pos 1)
    ((div_le_iff₀ hpos).1 (exp_one_div_le_nesterovWeight_sq hpos))

private lemma ceil_log_mono {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) : ⌈log x⌉₊ ≤ ⌈log y⌉₊ := by
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [Nat.ceil_eq_zero.2 ((eq_or_lt_of_le hx0).elim (fun h ↦ by simp [← h])
      (fun h ↦ log_nonpos h.le hx1))]; exact Nat.zero_le _
  · exact Nat.ceil_mono (log_le_log (zero_lt_one.trans hx1) hxy)

private lemma mul_exp_neg_ceil_log_le {A : ℝ} (hA : 0 ≤ A) : A * exp (-(⌈log A⌉₊ : ℝ)) ≤ 1 := by
  rcases le_or_gt A 1 with hA1 | hA1
  · have hexp1 : exp (-(⌈log A⌉₊ : ℝ)) ≤ 1 := exp_le_one_iff.2 (by simp)
    nlinarith [exp_nonneg (-(⌈log A⌉₊ : ℝ))]
  · have hA_le : A ≤ exp (⌈log A⌉₊ : ℝ) :=
      (exp_log (zero_lt_one.trans hA1)).symm.trans_le (exp_le_exp.2 (Nat.le_ceil _))
    have h2 := mul_le_mul_of_nonneg_right hA_le (exp_nonneg (-(⌈log A⌉₊ : ℝ)))
    rwa [← exp_add, add_neg_cancel, exp_zero] at h2

private lemma sqrt_two_pow (k : ℕ) : √((2 : ℝ) ^ k) = (√2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, sqrt_mul (by positivity), ih, pow_succ]

section EpochNormed

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Monotone safeguarded inner epoch of `AdaRes`. -/
def adaResInnerStep (f : H → ℝ) (g : H → H) (P : Set H) (L μRel : ℝ) (y : H) : H :=
  if f (rfgmEpoch g P L (adaResEpochSteps μRel) y) ≤ f y then
    rfgmEpoch g P L (adaResEpochSteps μRel) y else y

/-- Defining formula for `Optimization.adaResInnerStep`. -/
theorem adaResInnerStep_def (f : H → ℝ) (g : H → H) (P : Set H) (L μRel : ℝ) (y : H) :
    adaResInnerStep f g P L μRel y = if f (rfgmEpoch g P L (adaResEpochSteps μRel) y) ≤ f y then
      rfgmEpoch g P L (adaResEpochSteps μRel) y else y := by rfl

/-- Objective monotonicity `f (adaResInnerStep f g P L μRel y) ≤ f y`. -/
theorem apply_adaResInnerStep_le (f : H → ℝ) (g : H → H) (P : Set H) (L μRel : ℝ) (y : H) :
    f (adaResInnerStep f g P L μRel y) ≤ f y := by
  rw [adaResInnerStep_def]; split_ifs with h; exacts [h, le_rfl]

end EpochNormed

section EpochHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {f : H → ℝ} {g : H → H} {P : Set H} {L v μP μ0 μs ε : ℝ}

/-- Feasibility invariance of `adaResInnerStep` on closed convex `P` (`0 < L`). -/
theorem adaResInnerStep_mem (hconv : Convex ℝ P) (hclosed : IsClosed P) (hL : 0 < L) {y : H}
    (hy : y ∈ P) : adaResInnerStep f g P L μs y ∈ P := by
  rw [adaResInnerStep_def]; split_ifs; exacts [rfgmEpoch_mem hconv hclosed hL hy, hy]

private lemma iterate_adaResInnerStep_mem_le (f : H → ℝ) (g : H → H) (μs : ℝ)
    (hconv : Convex ℝ P) (hclosed : IsClosed P) (hL : 0 < L) {ys : H} (hys : ys ∈ P) (t : ℕ) :
    (adaResInnerStep f g P L μs)^[t] ys ∈ P ∧
      f ((adaResInnerStep f g P L μs)^[t] ys) ≤ f ys := by
  induction t with
  | zero => exact ⟨hys, le_rfl⟩
  | succ _ ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨adaResInnerStep_mem hconv hclosed hL ih.1,
      (apply_adaResInnerStep_le f g P L μs _).trans ih.2⟩

private lemma fista_epoch_lyapunov_le (hf_conv : ConvexOn ℝ univ f) (hclosed : IsClosed P)
    (hconv : Convex ℝ P) (hL : 0 < L) (hsmooth : HasLipschitzGrad L f g) {y xBar : H}
    (hy : y ∈ P) (hxBar : xBar ∈ P) (hmin_bar : ∀ w ∈ P, f xBar ≤ f w) (μs : ℝ) :
    2 * (1 / L) * nesterovWeight (adaResEpochSteps μs - 1) ^ 2 *
        (f (rfgmEpoch g P L (adaResEpochSteps μs) y) - f xBar) ≤
      2 * (1 / L) * (f (metricProjGradStep g P L y) - f xBar) +
        ‖metricProjGradStep g P L y - xBar‖ ^ 2 ∧
    f (rfgmEpoch g P L (adaResEpochSteps μs) y) - f xBar ≤
      ‖y - xBar‖ ^ 2 / (2 * (1 / L) * nesterovWeight (adaResEpochSteps μs - 1) ^ 2) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (one_le_adaResEpochSteps μs)
  have hm_eq : m = adaResEpochSteps μs - 1 := by omega
  set γ : ℝ≥0 := toNNReal (1 / L); have hγ_pos : 0 < γ := toNNReal_pos.2 (one_div_pos.2 hL)
  have hγ_coe : (γ : ℝ) = 1 / L := coe_toNNReal _ (one_div_nonneg.2 hL.le)
  have hγL : (γ : ℝ) * L ≤ 1 := by rw [hγ_coe, one_div_mul_cancel hL.ne']
  have hψ := isProper_erealIndicator_iff.2 ⟨y, hy⟩
  have hlsc := lowerSemicontinuous_erealIndicator_iff.2 hclosed
  have hepi := convex_epigraph_erealIndicator_iff.2 hconv
  have htraj := isAcceleratedProxGradSeq_fista g (TauCeti.erealIndicator P) γ
    isNesterovWeightSeq_nesterovWeight y
  have hmin : ∀ w : H, TauCeti.erealIndicator P w ≠ ⊤ →
      compositeObj f (TauCeti.erealIndicator P) xBar ≤
        compositeObj f (TauCeti.erealIndicator P) w := fun w hw ↦ by
    have hwP : w ∈ P := not_not.1 (TauCeti.erealIndicator_eq_top_iff.not.1 hw)
    simp [compositeObj_def, hxBar, hwP, hmin_bar w hwP]
  have hsm := fun w u ↦ hsmooth.apply_le_add_inner_add_div_norm_sq u w
  have hcv := fun u z ↦ hf_conv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt u) z
  have h1 := antitone_nesterovLyapunov_of_isMin hψ hlsc hepi hγ_pos hsm hcv hγL htraj
    (by simp [hxBar]) hmin (Nat.succ_pos m)
  have hfista := compositeObj_sub_le_div_two_mul_sq_of_isMin hψ hlsc hepi hγ_pos hsm hcv hγL htraj
    (by simp [hxBar]) hmin m
  have hx1_eq :
      fistaX g (TauCeti.erealIndicator P) γ nesterovWeight y 1 = metricProjGradStep g P L y := by
    rw [fistaX_succ, fistaY_zero]
    exact proxGradStep_erealIndicator_eq_metricProjGradStep ⟨y, hy⟩ hclosed hconv g hL y
  rw [nesterovLyapunov_succ, nesterovLyapunov_succ, nesterovWeight_zero, one_pow, mul_one,
    nesterovAnchor_one nesterovWeight_zero, hx1_eq, ← hm, ← rfgmEpoch_def, hm_eq, hγ_coe] at h1
  rw [← hm, ← rfgmEpoch_def, fistaX_zero, hm_eq, hγ_coe] at hfista
  have hrf_mem : rfgmEpoch g P L (adaResEpochSteps μs) y ∈ P :=
    rfgmEpoch_mem hconv hclosed hL hy
  simp only [compositeObj_def, TauCeti.erealIndicator_of_mem hrf_mem,
    TauCeti.erealIndicator_of_mem hxBar,
    TauCeti.erealIndicator_of_mem (metricProjGradStep_mem ⟨y, hy⟩ hclosed hconv g L y),
    EReal.toReal_zero, add_zero] at h1 hfista
  have hsq_nn : 0 ≤ ‖nesterovAnchor (fistaX g (TauCeti.erealIndicator P) γ nesterovWeight y)
      nesterovWeight (adaResEpochSteps μs) - xBar‖ ^ 2 := sq_nonneg _
  exact ⟨by linarith, hfista⟩

private lemma rfgmEpoch_sub_le_ratio (hf_conv : ConvexOn ℝ univ f) (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f g) (hQG : HasSublevelQuadraticGrowthOn f P v (μP * L))
    (hμs_pos : 0 < μs) {y xStar : H} (hy : y ∈ P) (hfy : f y ≤ v)
    (hxStar : xStar ∈ P) (hmin : ∀ w ∈ P, f xStar ≤ f w) :
    f (rfgmEpoch g P L (adaResEpochSteps μs) y) - f xStar ≤
        1 / (nesterovWeight (adaResEpochSteps μs - 1) ^ 2 * μP) * (f y - f xStar) ∧
      f (rfgmEpoch g P L (adaResEpochSteps μs) y) - f xStar ≤
        (μs / (exp 1 * μP)) * (f y - f xStar) := by
  have hμP_pos : 0 < μP := pos_of_mul_pos_left hQG.pos hL.le
  obtain ⟨xBar, hxBar, hmin_bar, hg⟩ := hQG.exists_isMinOn_of_le hy hfy
  have hfista := (fista_epoch_lyapunov_le hf_conv hQG.isClosed hQG.convex hL hsmooth hy
    hxBar hmin_bar μs).2
  rw [le_antisymm (hmin_bar xStar hxStar) (hmin xBar hxBar)] at hfista hg
  set w2 := nesterovWeight (adaResEpochSteps μs - 1) ^ 2
  have := (sq_pos_of_pos (nesterovWeight_pos (adaResEpochSteps μs - 1))).ne'
  have := hL.ne'; have := hμP_pos.ne'; have := hμs_pos.ne'
  have hfirst := (hfista.trans (div_le_div_of_nonneg_right
    (by rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith :
      ‖y - xBar‖ ^ 2 ≤ 2 / (μP * L) * (f y - f xStar)) (by positivity))).trans_eq
    (by field_simp : (2 / (μP * L) * (f y - f xStar)) / (2 * (1 / L) * w2) =
      1 / (w2 * μP) * (f y - f xStar))
  have hinv := inv_nesterovWeight_sq_mul_le_exp_neg_one hμs_pos; rw [exp_neg, ← one_div] at hinv
  exact ⟨hfirst, hfirst.trans (mul_le_mul_of_nonneg_right (((by field_simp :
    1 / (w2 * μP) = μs / μP * (1 / (w2 * μs))).trans_le
      (mul_le_mul_of_nonneg_left hinv (by positivity))).trans_eq (by field_simp))
    (sub_nonneg.2 (hmin y hy)))⟩

/-- Single-epoch contraction of `rfgmEpoch` under `HasSublevelQuadraticGrowthOn`. -/
theorem rfgmEpoch_sub_le_of_sublevelQG (hf_conv : ConvexOn ℝ univ f) (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f g) (hQG : HasSublevelQuadraticGrowthOn f P v (μP * L))
    (hμs_pos : 0 < μs) (hμs_le : μs ≤ μP) {y xStar : H} (hy : y ∈ P) (hfy : f y ≤ v)
    (hxStar : xStar ∈ P) (hmin : ∀ w ∈ P, f xStar ≤ f w) :
    f (rfgmEpoch g P L (adaResEpochSteps μs) y) - f xStar ≤
        1 / (nesterovWeight (adaResEpochSteps μs - 1) ^ 2 * μs) * (f y - f xStar) ∧
      f (rfgmEpoch g P L (adaResEpochSteps μs) y) - f xStar ≤ exp (-1) * (f y - f xStar) := by
  have hfirst := (rfgmEpoch_sub_le_ratio hf_conv hL hsmooth hQG hμs_pos hy hfy hxStar hmin).1.trans
    (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le
      (mul_pos (sq_pos_of_pos (nesterovWeight_pos _)) hμs_pos)
      (mul_le_mul_of_nonneg_left hμs_le (sq_nonneg _))) (sub_nonneg.2 (hmin y hy)))
  exact ⟨hfirst, hfirst.trans (mul_le_mul_of_nonneg_right
    (inv_nesterovWeight_sq_mul_le_exp_neg_one hμs_pos) (sub_nonneg.2 (hmin y hy)))⟩

private lemma iterate_adaResInnerStep_sub_le_ratio (hf_conv : ConvexOn ℝ univ f) (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f g) (hQG : HasSublevelQuadraticGrowthOn f P v (μP * L))
    (hμs_pos : 0 < μs) (hμs_le : μs ≤ exp 1 * μP) {ys xStar : H} (hys : ys ∈ P)
    (hfys : f ys ≤ v) (hxStar : xStar ∈ P) (hmin : ∀ w ∈ P, f xStar ≤ f w) (t : ℕ) :
    f ((adaResInnerStep f g P L μs)^[t] ys) - f xStar ≤
      (μs / (exp 1 * μP)) ^ t * (f ys - f xStar) := by
  have hμP_pos : 0 < μP := pos_of_mul_pos_left hQG.pos hL.le
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hm, hle⟩ := iterate_adaResInnerStep_mem_le f g μs hQG.convex hQG.isClosed hL hys t
    have hone := (rfgmEpoch_sub_le_ratio hf_conv hL hsmooth hQG hμs_pos hm (hle.trans hfys)
      hxStar hmin).2
    refine (?_ : f (adaResInnerStep f g P L μs ((adaResInnerStep f g P L μs)^[t] ys)) - f xStar ≤
      (μs / (exp 1 * μP)) * (f ((adaResInnerStep f g P L μs)^[t] ys) - f xStar)).trans
        ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq (by rw [← mul_assoc, pow_succ']))
    rw [adaResInnerStep_def]; split_ifs with h; · exact hone
    exact absurd (by nlinarith [(div_le_one (by positivity)).2 hμs_le, sub_nonneg.2 (hmin _ hm)]) h

private lemma iterate_adaResInnerStep_sub_le (hf_conv : ConvexOn ℝ univ f) (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f g) (hQG : HasSublevelQuadraticGrowthOn f P v (μP * L))
    (hμs_pos : 0 < μs) (hμs_le : μs ≤ μP) {ys xStar : H} (hys : ys ∈ P) (hfys : f ys ≤ v)
    (hxStar : xStar ∈ P) (hmin : ∀ w ∈ P, f xStar ≤ f w) (t : ℕ) :
    f ((adaResInnerStep f g P L μs)^[t] ys) - f xStar ≤ exp (-(t : ℝ)) * (f ys - f xStar) := by
  have hμP_pos : 0 < μP := lt_of_lt_of_le hμs_pos hμs_le
  have hratio : μs / (exp 1 * μP) ≤ exp (-1) := by
    rw [exp_neg, ← one_div, div_le_div_iff₀ (by positivity) (exp_pos 1)]
    nlinarith [exp_pos 1]
  exact (iterate_adaResInnerStep_sub_le_ratio hf_conv hL hsmooth hQG hμs_pos
    (hμs_le.trans (le_mul_of_one_le_left hμP_pos.le (one_le_exp zero_le_one)))
    hys hfys hxStar hmin t).trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (by positivity) hratio t).trans_eq
      (by rw [← exp_nat_mul]; congr 1; ring)) (sub_nonneg.2 (hmin ys hys)))

/-- Observable gradient-mapping decay certificate across epochs when `0 < μs ≤ μP ≤ 1`. -/
theorem norm_metricProjGradStep_iterate_adaResInnerStep_sq_le (hf_conv : ConvexOn ℝ univ f)
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f g)
    (hQG : HasSublevelQuadraticGrowthOn f P v (μP * L))
    (hμs_pos : 0 < μs) (hμs_le : μs ≤ μP) (hμP_le : μP ≤ 1) {ys xStar : H} (hys : ys ∈ P)
    (hfys : f ys ≤ v) (hxStar : xStar ∈ P) (hmin : ∀ w ∈ P, f xStar ≤ f w) (t : ℕ) :
    ‖metricProjGradStep g P L ((adaResInnerStep f g P L μs)^[t] ys) -
        (adaResInnerStep f g P L μs)^[t] ys‖ ^ 2 ≤
      (16 / μs) * ‖metricProjGradStep g P L ys - ys‖ ^ 2 * exp (-(t : ℝ)) := by
  have hμP_pos : 0 < μP := lt_of_lt_of_le hμs_pos hμs_le
  cases t with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.cast_zero, neg_zero, exp_zero, mul_one]
    nlinarith [(one_le_div hμs_pos).2 (by linarith [hμs_le.trans hμP_le] : μs ≤ 16),
      sq_nonneg ‖metricProjGradStep g P L ys - ys‖]
  | succ m =>
    set x1 := metricProjGradStep g P L ys; set w2 := nesterovWeight (adaResEpochSteps μs - 1) ^ 2
    have hx1_mem := metricProjGradStep_mem ⟨ys, hys⟩ hQG.isClosed hQG.convex g L ys
    have hx1_v : f x1 ≤ v := by
      linarith [metricProjGradStep_descent hQG.isClosed hQG.convex hL hsmooth hys,
        show 0 ≤ L / 2 * ‖x1 - ys‖ ^ 2 by positivity]
    obtain ⟨xBar, hxBar, hmin_bar, hg⟩ := hQG.exists_isMinOn_of_le hx1_mem hx1_v
    have hlyap := (fista_epoch_lyapunov_le hf_conv hQG.isClosed hQG.convex hL hsmooth hys
      hxBar hmin_bar μs).1
    rw [le_antisymm (hmin_bar xStar hxStar) (hmin xBar hxBar)] at hlyap hg
    have hnn := sub_nonneg.2 (hmin x1 hx1_mem)
    have hw2_pos : 0 < w2 := sq_pos_of_pos (nesterovWeight_pos _)
    have := hL.ne'; have := hμs_pos.ne'; have := hw2_pos.ne'; have := hμP_pos.ne'
    have hprod : 2 * (1 / L) * w2 * (f (rfgmEpoch g P L (adaResEpochSteps μs) ys) - f xStar) ≤
        4 / (μs * L) * (f x1 - f xStar) := by
      have hnorm : ‖x1 - xBar‖ ^ 2 ≤ 2 / (μs * L) * (f x1 - f xStar) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith [show μs * L / 2 * ‖x1 - xBar‖ ^ 2 ≤ μP * L / 2 * ‖x1 - xBar‖ ^ 2 by gcongr]
      have htwo : 2 * (1 / L) ≤ 2 / (μs * L) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_left zero_le_two (by positivity)
          (by nlinarith [hμs_le.trans hμP_le])
      linarith [mul_le_mul_of_nonneg_right htwo hnn,
        show 4 / (μs * L) * (f x1 - f xStar) =
          2 / (μs * L) * (f x1 - f xStar) + 2 / (μs * L) * (f x1 - f xStar) by ring]
    have hfirst : f (adaResInnerStep f g P L μs ys) - f xStar ≤
        2 * exp (-1) * (f x1 - f xStar) := by
      have hrf : f (adaResInnerStep f g P L μs ys) ≤
          f (rfgmEpoch g P L (adaResEpochSteps μs) ys) := by
        rw [adaResInnerStep_def]; split_ifs with h; · exact le_rfl
        have := (rfgmEpoch_sub_le_of_sublevelQG hf_conv hL hsmooth hQG hμs_pos hμs_le
          hys hfys hxStar hmin).2
        have hexp_le : exp (-1) ≤ 1 := exp_le_one_iff.2 (by norm_num)
        exact absurd (by nlinarith [sub_nonneg.2 (hmin ys hys)]) h
      exact (sub_le_sub_right hrf _).trans ((((le_div_iff₀' (by positivity :
        0 < 2 * (1 / L) * w2)).2 hprod).trans_eq (by field_simp; ring :
        (4 / (μs * L) * (f x1 - f xStar)) / (2 * (1 / L) * w2) =
          2 * (1 / (w2 * μs)) * (f x1 - f xStar))).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (inv_nesterovWeight_sq_mul_le_exp_neg_one hμs_pos)
          zero_le_two) hnn))
    have htail := iterate_adaResInnerStep_sub_le hf_conv hL hsmooth hQG hμs_pos hμs_le
      (adaResInnerStep_mem hQG.convex hQG.isClosed hL hys)
      ((apply_adaResInnerStep_le f g P L μs ys).trans hfys) hxStar hmin m
    have hres := (metricProjGradStep_sub_le_of_sublevelQG hf_conv hL hsmooth hQG (by nlinarith)
      hxStar hmin hx1_v).trans (mul_le_mul_of_nonneg_right
      ((by field_simp : 3 * L ^ 2 / (μP * L) = 3 * L / μP).trans_le
        (div_le_div_of_nonneg_left (by positivity) hμs_pos hμs_le)) (sq_nonneg _))
    have hf_yt : f ((adaResInnerStep f g P L μs)^[m + 1] ys) - f xStar ≤
        6 * L / μs * ‖x1 - ys‖ ^ 2 * exp (-((m + 1 : ℕ) : ℝ)) := by
      rw [Function.iterate_succ_apply]
      exact (htail.trans (mul_le_mul_of_nonneg_left (hfirst.trans (mul_le_mul_of_nonneg_left
        hres (by positivity))) (exp_nonneg _))).trans_eq (by
          rw [show exp (-((m + 1 : ℕ) : ℝ)) = exp (-(m : ℝ)) * exp (-1) by
            rw [← exp_add, Nat.cast_add, Nat.cast_one]; congr 1; ring]; ring)
    exact (((norm_metricProjGradStep_sub_sq_le hQG.isClosed hQG.convex hL hsmooth
      (iterate_adaResInnerStep_mem_le f g μs hQG.convex hQG.isClosed hL hys (m + 1)).1
      hmin).trans (mul_le_mul_of_nonneg_left hf_yt (by positivity))).trans_eq (by field_simp; ring :
      2 / L * (6 * L / μs * ‖x1 - ys‖ ^ 2 * exp (-((m + 1 : ℕ) : ℝ))) =
      (12 / μs) * ‖x1 - ys‖ ^ 2 * exp (-((m + 1 : ℕ) : ℝ)))).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hμs_pos.le)
        (sq_nonneg _)) (exp_nonneg _))

private def adaResContinue (f : H → ℝ) (g : H → H) (P : Set H) (L μs ε : ℝ) (ys : H) (t : ℕ) :
    Prop :=
  let yt := (adaResInnerStep f g P L μs)^[t] ys
  ‖metricProjGradStep g P L yt - yt‖ ^ 2 ≤
      (16 / μs) * ‖metricProjGradStep g P L ys - ys‖ ^ 2 * exp (-(t : ℝ)) ∧
    ε * μs / 8 < L * ‖metricProjGradStep g P L yt - yt‖ ^ 2

private lemma not_adaResContinue_of_bound (f : H → ℝ) (g : H → H) (P : Set H) {R : ℝ}
    (hL : 0 < L) (hμs : 0 < μs) (hε : 0 < ε) {ys : H}
    (hR : ‖metricProjGradStep g P L ys - ys‖ ^ 2 ≤ R) :
    ¬ adaResContinue f g P L μs ε ys ⌈log (128 * L * R / (ε * μs ^ 2))⌉₊ := by
  set B := 128 * L * R / (ε * μs ^ 2); rintro ⟨hdec, hgt⟩; have := hμs.ne'; have := hε.ne'
  have hmul : ε * μs / 8 < (ε * μs / 8) * (B * exp (-(⌈log B⌉₊ : ℝ))) :=
    (hgt.trans_le (mul_le_mul_of_nonneg_left (hdec.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hR (by positivity)) (exp_nonneg _))) hL.le)).trans_eq
      (by simp only [B]; field_simp; ring)
  linarith [(lt_mul_iff_one_lt_right (by positivity : 0 < ε * μs / 8)).1 hmul,
    mul_exp_neg_ceil_log_le (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL.le)
      ((sq_nonneg _).trans hR)) (by positivity) : 0 ≤ B)]

private def adaResStageEpochs (f : H → ℝ) (g : H → H) (P : Set H) (L μs ε : ℝ) (ys : H) : ℕ := by
  classical exact if h : ∃ t : ℕ, ¬ adaResContinue f g P L μs ε ys t then Nat.find h else 0

private lemma adaResStageEpochs_spec_and_le {ys : H} {T : ℕ}
    (hnot : ¬ adaResContinue f g P L μs ε ys T) :
    ¬ adaResContinue f g P L μs ε ys (adaResStageEpochs f g P L μs ε ys) ∧
      adaResStageEpochs f g P L μs ε ys ≤ T := by
  classical
  have hex : ∃ t, ¬ adaResContinue f g P L μs ε ys t := ⟨T, hnot⟩
  rw [adaResStageEpochs]; split_ifs; exact ⟨Nat.find_spec hex, Nat.find_min' hex hnot⟩

private def adaResStageStart (f : H → ℝ) (g : H → H) (P : Set H) (L μ0 ε : ℝ) (yInit : H) : ℕ → H
  | 0 => yInit
  | s + 1 => (adaResInnerStep f g P L (μ0 / 2 ^ s))^[adaResStageEpochs f g P L (μ0 / 2 ^ s) ε
      (adaResStageStart f g P L μ0 ε yInit s)] (adaResStageStart f g P L μ0 ε yInit s)

private lemma adaResStageStart_mem_le (f : H → ℝ) (g : H → H) (μ0 ε : ℝ) (hconv : Convex ℝ P)
    (hclosed : IsClosed P) (hL : 0 < L) {yInit : H} (hyInit : yInit ∈ P) (s : ℕ) :
    adaResStageStart f g P L μ0 ε yInit s ∈ P ∧
      f (adaResStageStart f g P L μ0 ε yInit s) ≤ f yInit := by
  induction s with
  | zero => exact ⟨hyInit, le_rfl⟩
  | succ s ih =>
    obtain ⟨hm, hle⟩ := iterate_adaResInnerStep_mem_le f g (μ0 / 2 ^ s) hconv hclosed hL ih.1 _
    exact ⟨hm, hle.trans ih.2⟩

private def adaResStageHalts (f : H → ℝ) (g : H → H) (P : Set H) (L μ0 ε : ℝ) (yInit : H)
    (s : ℕ) : Prop :=
  let yEnd := adaResStageStart f g P L μ0 ε yInit (s + 1)
  L * ‖metricProjGradStep g P L yEnd - yEnd‖ ^ 2 ≤ ε * (μ0 / 2 ^ s) / 8

/-- Output bundle of the adaptive restart accelerated projected-gradient solver. -/
structure AdaResOutput (H : Type*) where
  /-- Returned approximate minimizer in `P`. -/
  sol : H
  /-- Total number of projection / accelerated proximal-gradient steps executed. -/
  steps : ℕ
  /-- Halting stage index `s` corresponding to guess `μ_s = μ0 / 2 ^ s`. -/
  stage : ℕ

/-- Adaptive restart solver starting directly from a feasible initial iterate `yInit ∈ P`. -/
def adaResFeasible (f : H → ℝ) (g : H → H) (P : Set H) (L μ0 ε : ℝ) (yInit : H) :
    AdaResOutput H := by
  classical
  exact
    let s := if h : ∃ k : ℕ, adaResStageHalts f g P L μ0 ε yInit k then Nat.find h else 0
    { sol := metricProjGradStep g P L (adaResStageStart f g P L μ0 ε yInit (s + 1))
      steps := ∑ k ∈ Finset.range (s + 1),
        adaResStageEpochs f g P L (μ0 / 2 ^ k) ε (adaResStageStart f g P L μ0 ε yInit k) *
          adaResEpochSteps (μ0 / 2 ^ k)
      stage := s }

/-- Adaptive restart accelerated projected-gradient method (`AdaRes`, Fercoq and Qu). -/
def adaRes (f : H → ℝ) (g : H → H) (P : Set H) (L μ0 ε : ℝ) (y0 : H) : AdaResOutput H :=
  let out := adaResFeasible f g P L μ0 ε (metricProj P y0)
  { sol := out.sol, steps := 1 + out.steps, stage := out.stage }

/-- Defining formula for `Optimization.adaRes`. -/
theorem adaRes_def (f : H → ℝ) (g : H → H) (P : Set H) (L μ0 ε : ℝ) (y0 : H) :
    adaRes f g P L μ0 ε y0 =
      let out := adaResFeasible f g P L μ0 ε (metricProj P y0)
      { sol := out.sol, steps := 1 + out.steps, stage := out.stage } := by rfl

/-- Feasibility of the solution returned by `adaResFeasible` on nonempty closed convex `P`. -/
theorem adaResFeasible_mem (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P)
    (f : H → ℝ) (g : H → H) (L μ0 ε : ℝ) (yInit : H) :
    (adaResFeasible f g P L μ0 ε yInit).sol ∈ P := metricProjGradStep_mem hne hclosed hconv g L _

/-- Feasibility of the solution returned by `adaRes` on nonempty closed convex `P`. -/
theorem adaRes_mem (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P)
    (f : H → ℝ) (g : H → H) (L μ0 ε : ℝ) (y0 : H) :
    (adaRes f g P L μ0 ε y0).sol ∈ P :=
  adaResFeasible_mem hne hclosed hconv f g L μ0 ε (metricProj P y0)

/-- Immediate stage-`0` halting characterization of `adaResFeasible` when `yInit` already
satisfies `L * ‖metricProjGradStep g P L yInit - yInit‖ ^ 2 ≤ ε * μ0 / 8`. -/
theorem adaResFeasible_eq_of_stop_zero (f : H → ℝ) (g : H → H) (P : Set H) (L μ0 ε : ℝ)
    (yInit : H) (hstop : L * ‖metricProjGradStep g P L yInit - yInit‖ ^ 2 ≤ ε * μ0 / 8) :
    adaResFeasible f g P L μ0 ε yInit =
      { sol := metricProjGradStep g P L yInit, steps := 0, stage := 0 } := by
  classical
  have he : adaResStageEpochs f g P L μ0 ε yInit = 0 :=
    Nat.le_zero.1 (adaResStageEpochs_spec_and_le (T := 0) fun ⟨_, hgt⟩ ↦ by
      simp only [Function.iterate_zero_apply] at hgt; linarith).2
  have hh0 : adaResStageHalts f g P L μ0 ε yInit 0 := by
    simpa [adaResStageHalts, adaResStageStart, he] using hstop
  have hs0 : (if h : ∃ k : ℕ, adaResStageHalts f g P L μ0 ε yInit k then Nat.find h else 0) =
      0 := by
    rw [dite_eq_left ⟨0, hh0⟩]; exact Nat.le_zero.1 (Nat.find_min' ⟨0, hh0⟩ hh0)
  dsimp [adaResFeasible]; simp [hs0, adaResStageStart, he]

/-- Immediate stage-`0` halting characterization of `adaRes` at `yInit := metricProj P y0`. -/
theorem adaRes_eq_of_stop_zero (f : H → ℝ) (g : H → H) (P : Set H) (L μ0 ε : ℝ) (y0 : H)
    (hstop : L * ‖metricProjGradStep g P L (metricProj P y0) - metricProj P y0‖ ^ 2 ≤ ε * μ0 / 8) :
    adaRes f g P L μ0 ε y0 =
      { sol := metricProjGradStep g P L (metricProj P y0), steps := 1, stage := 0 } := by
  rw [adaRes_def, adaResFeasible_eq_of_stop_zero f g P L μ0 ε (metricProj P y0) hstop]
  simp only [Nat.add_zero]

/-- If `ε * μ0 / 8 < L * ‖metricProjGradStep g P L yInit - yInit‖ ^ 2` (`0 < L`, `0 < μ0 ≤ 16`,
`0 < ε`), stage `0` runs at least one inner epoch so `(adaResFeasible ...).steps ≥ 1`. -/
theorem one_le_adaResFeasible_steps_of_lt (f : H → ℝ) (g : H → H) (P : Set H)
    {L μ0 ε : ℝ} (hL : 0 < L) (hμ0 : 0 < μ0) (hμ0_le : μ0 ≤ 16) (hε : 0 < ε) (yInit : H)
    (hcont : ε * μ0 / 8 < L * ‖metricProjGradStep g P L yInit - yInit‖ ^ 2) :
    1 ≤ (adaResFeasible f g P L μ0 ε yInit).steps := by
  classical
  have hne : adaResStageEpochs f g P L μ0 ε yInit ≠ 0 := fun h0 ↦ by
    have hnot0 := (adaResStageEpochs_spec_and_le
      (not_adaResContinue_of_bound f g P hL hμ0 hε (ys := yInit) le_rfl)).1
    rw [h0] at hnot0
    refine hnot0 ⟨?_, by simpa [Function.iterate_zero_apply] using hcont⟩
    simp only [Function.iterate_zero_apply, Nat.cast_zero, neg_zero, exp_zero, mul_one]
    nlinarith [(one_le_div hμ0).2 hμ0_le, sq_nonneg ‖metricProjGradStep g P L yInit - yInit‖]
  have hle := Finset.single_le_sum (f := fun k ↦
    adaResStageEpochs f g P L (μ0 / 2 ^ k) ε (adaResStageStart f g P L μ0 ε yInit k) *
      adaResEpochSteps (μ0 / 2 ^ k)) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.2 (Nat.succ_pos ((adaResFeasible f g P L μ0 ε yInit).stage)))
  simp only [pow_zero, div_one, adaResStageStart] at hle
  exact (Nat.mul_pos (Nat.pos_of_ne_zero hne) (one_le_adaResEpochSteps μ0)).trans_le hle

private lemma adaResStageHalts_of_mu_le (hf_conv : ConvexOn ℝ univ f) (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f g) (hQG : HasSublevelQuadraticGrowthOn f P v (μP * L))
    (hμP_le : μP ≤ 1) (hμ0 : 0 < μ0) (hε : 0 < ε) {yInit xStar : H} (hyInit : yInit ∈ P)
    (hfy : f yInit ≤ v) (hxStar : xStar ∈ P) (hmin : ∀ w ∈ P, f xStar ≤ f w) {s : ℕ}
    (hμs_le : μ0 / 2 ^ s ≤ μP) : adaResStageHalts f g P L μ0 ε yInit s := by
  have hμs_pos : 0 < μ0 / 2 ^ s := by positivity
  set ys := adaResStageStart f g P L μ0 ε yInit s
  obtain ⟨hys_mem, hys_le⟩ := adaResStageStart_mem_le f g μ0 ε hQG.convex hQG.isClosed hL hyInit s
  have hnot := (adaResStageEpochs_spec_and_le
    (not_adaResContinue_of_bound f g P hL hμs_pos hε (ys := ys) le_rfl)).1
  have hdec := norm_metricProjGradStep_iterate_adaResInnerStep_sq_le hf_conv hL hsmooth hQG hμs_pos
    hμs_le hμP_le hys_mem (hys_le.trans hfy) hxStar hmin
    (adaResStageEpochs f g P L (μ0 / 2 ^ s) ε ys)
  rw [adaResContinue, not_and_or, not_lt] at hnot; exact hnot.resolve_left (not_not.2 hdec)

private lemma mu_div_two_pow_ceil_le (hμP : 0 < μP) (hμ0 : 0 < μ0) :
    μ0 / 2 ^ ⌈log (μ0 / μP) / log 2⌉₊ ≤ μP := by
  set s := ⌈log (μ0 / μP) / log 2⌉₊; rw [div_le_iff₀ (by positivity)]
  rcases le_or_gt (μ0 / μP) 1 with hle1 | hgt1
  · nlinarith [(div_le_one hμP).1 hle1, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := s)]
  · have hexp := exp_le_exp.2 ((div_le_iff₀ (log_pos one_lt_two)).1 (Nat.le_ceil _ : _ ≤ (s : ℝ)))
    rw [exp_log (by positivity), exp_nat_mul, exp_log zero_lt_two] at hexp
    exact (div_le_iff₀' hμP).1 hexp

/-- Halting-stage bound `(adaResFeasible ...).stage ≤ ⌈log (μ0 / μP) / log 2⌉`. -/
theorem adaResFeasible_stage_le (hf_conv : ConvexOn ℝ univ f) (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f g) (hQG : HasSublevelQuadraticGrowthOn f P v (μP * L))
    (hμ0 : 0 < μ0) (hμP_le : μP ≤ 1) (hε : 0 < ε) {yInit xStar : H} (hyInit : yInit ∈ P)
    (hfy : f yInit ≤ v) (hxStar : xStar ∈ P) (hmin : ∀ w ∈ P, f xStar ≤ f w) :
    (adaResFeasible f g P L μ0 ε yInit).stage ≤ ⌈log (μ0 / μP) / log 2⌉₊ := by
  classical
  have hh := adaResStageHalts_of_mu_le hf_conv hL hsmooth hQG hμP_le hμ0 hε hyInit hfy hxStar hmin
    (mu_div_two_pow_ceil_le (pos_of_mul_pos_left hQG.pos hL.le) hμ0)
  dsimp [adaResFeasible]; split_ifs with h; · exact Nat.find_min' h hh
  · exact absurd ⟨_, hh⟩ h

/-- Halting-stage bound `(adaRes ...).stage ≤ ⌈log (μ0 / μP) / log 2⌉`. -/
theorem adaRes_stage_le (hf_conv : ConvexOn ℝ univ f) (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f g) {y0 xStar : H}
    (hQG : HasSublevelQuadraticGrowthOn f P (f (metricProj P y0)) (μP * L))
    (hμ0 : 0 < μ0) (hμP_le : μP ≤ 1) (hε : 0 < ε)
    (hxStar : xStar ∈ P) (hmin : ∀ w ∈ P, f xStar ≤ f w) :
    (adaRes f g P L μ0 ε y0).stage ≤ ⌈log (μ0 / μP) / log 2⌉₊ :=
  adaResFeasible_stage_le hf_conv hL hsmooth hQG hμ0 hμP_le hε
    (metricProj_mem hQG.nonempty hQG.isClosed hQG.convex y0) le_rfl hxStar hmin

private lemma adaResFeasible_sub_le_ratio (hf_conv : ConvexOn ℝ univ f) (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f g) (hQG : HasSublevelQuadraticGrowthOn f P v (μP * L))
    (hμP_le : μP ≤ 1) (hμ0 : 0 < μ0) (hε : 0 < ε) {yInit xStar : H} (hyInit : yInit ∈ P)
    (hfy : f yInit ≤ v) (hxStar : xStar ∈ P) (hmin : ∀ w ∈ P, f xStar ≤ f w) :
    f (adaResFeasible f g P L μ0 ε yInit).sol - f xStar ≤
      (3 / 8 : ℝ) * ((μ0 / 2 ^ (adaResFeasible f g P L μ0 ε yInit).stage) / μP) * ε := by
  classical
  have hμP_pos : 0 < μP := pos_of_mul_pos_left hQG.pos hL.le
  have hex : ∃ k : ℕ, adaResStageHalts f g P L μ0 ε yInit k :=
    ⟨_, adaResStageHalts_of_mu_le hf_conv hL hsmooth hQG hμP_le hμ0 hε hyInit hfy hxStar hmin
      (mu_div_two_pow_ceil_le hμP_pos hμ0)⟩
  set out := adaResFeasible f g P L μ0 ε yInit
  have hhalts : adaResStageHalts f g P L μ0 ε yInit out.stage := by
    have : out.stage = Nat.find hex := by dsimp [out, adaResFeasible]; split_ifs; rfl
    exact this ▸ Nat.find_spec hex
  set yEnd := adaResStageStart f g P L μ0 ε yInit (out.stage + 1)
  obtain ⟨hyEnd_mem, hyEnd_le⟩ :=
    adaResStageStart_mem_le f g μ0 ε hQG.convex hQG.isClosed hL hyInit (out.stage + 1)
  have hsol_v : f (metricProjGradStep g P L yEnd) ≤ v := by
    linarith [metricProjGradStep_descent hQG.isClosed hQG.convex hL hsmooth hyEnd_mem,
      show 0 ≤ L / 2 * ‖metricProjGradStep g P L yEnd - yEnd‖ ^ 2 by positivity, hyEnd_le.trans hfy]
  have hres := metricProjGradStep_sub_le_of_sublevelQG hf_conv hL hsmooth hQG (by nlinarith)
    hxStar hmin hsol_v
  have := hL.ne'; have := hμP_pos.ne'
  change f (metricProjGradStep g P L yEnd) - f xStar ≤ _
  exact ((hres.trans_eq (by field_simp :
      3 * L ^ 2 / (μP * L) * ‖metricProjGradStep g P L yEnd - yEnd‖ ^ 2 =
        3 / μP * (L * ‖metricProjGradStep g P L yEnd - yEnd‖ ^ 2))).trans
    (mul_le_mul_of_nonneg_left hhalts (by positivity))).trans_eq (by ring)

/-- `ε`-suboptimality guarantee of `adaResFeasible` when `0 < μ0 ≤ μP ≤ 1`. -/
theorem adaResFeasible_sub_le (hf_conv : ConvexOn ℝ univ f) (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f g) (hQG : HasSublevelQuadraticGrowthOn f P v (μP * L))
    (hμ0 : 0 < μ0) (hμ0_le : μ0 ≤ μP) (hμP_le : μP ≤ 1) (hε : 0 < ε) {yInit xStar : H}
    (hyInit : yInit ∈ P) (hfy : f yInit ≤ v) (hxStar : xStar ∈ P) (hmin : ∀ w ∈ P, f xStar ≤ f w) :
    f (adaResFeasible f g P L μ0 ε yInit).sol - f xStar ≤ ε := by
  have hμP_pos : 0 < μP := pos_of_mul_pos_left hQG.pos hL.le
  have hr := adaResFeasible_sub_le_ratio hf_conv hL hsmooth hQG hμP_le hμ0 hε hyInit hfy hxStar hmin
  have h1 : (μ0 / 2 ^ (adaResFeasible f g P L μ0 ε yInit).stage) / μP ≤ 1 :=
    (div_le_one hμP_pos).2
      ((div_le_self hμ0.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans hμ0_le)
  nlinarith

/-- `ε`-suboptimality guarantee of `adaRes` when `0 < μ0 ≤ μP ≤ 1`. -/
theorem adaRes_sub_le (hf_conv : ConvexOn ℝ univ f) (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f g) {y0 xStar : H}
    (hQG : HasSublevelQuadraticGrowthOn f P (f (metricProj P y0)) (μP * L))
    (hμ0 : 0 < μ0) (hμ0_le : μ0 ≤ μP) (hμP_le : μP ≤ 1) (hε : 0 < ε)
    (hxStar : xStar ∈ P) (hmin : ∀ w ∈ P, f xStar ≤ f w) :
    f (adaRes f g P L μ0 ε y0).sol - f xStar ≤ ε :=
  adaResFeasible_sub_le hf_conv hL hsmooth hQG hμ0 hμ0_le hμP_le hε
    (metricProj_mem hQG.nonempty hQG.isClosed hQG.convex y0) le_rfl hxStar hmin

/-- Regime-uniform suboptimality bound `f (adaRes ...).sol - f xStar ≤ max 1 (μ0 / μP) * ε`. -/
theorem adaRes_sub_le_max (hf_conv : ConvexOn ℝ univ f) (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f g) {y0 xStar : H}
    (hQG : HasSublevelQuadraticGrowthOn f P (f (metricProj P y0)) (μP * L))
    (hμ0 : 0 < μ0) (hμP_le : μP ≤ 1) (hε : 0 < ε)
    (hxStar : xStar ∈ P) (hmin : ∀ w ∈ P, f xStar ≤ f w) :
    f (adaRes f g P L μ0 ε y0).sol - f xStar ≤ max 1 (μ0 / μP) * ε := by
  have hμP_pos : 0 < μP := pos_of_mul_pos_left hQG.pos hL.le
  have hr := adaResFeasible_sub_le_ratio hf_conv hL hsmooth hQG hμP_le hμ0 hε
    (metricProj_mem hQG.nonempty hQG.isClosed hQG.convex y0) le_rfl hxStar hmin
  have hdiv : (μ0 / 2 ^ (adaResFeasible f g P L μ0 ε (metricProj P y0)).stage) / μP ≤
      max 1 (μ0 / μP) :=
    (div_le_div_of_nonneg_right (div_le_self hμ0.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
      hμP_pos.le).trans (le_max_right 1 _)
  change f (adaResFeasible f g P L μ0 ε (metricProj P y0)).sol - f xStar ≤ max 1 (μ0 / μP) * ε
  nlinarith [le_max_left (1 : ℝ) (μ0 / μP)]

private lemma stageEpochs_le_of_mu_le (hf_conv : ConvexOn ℝ univ f) (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f g) (hQG : HasSublevelQuadraticGrowthOn f P v (μP * L))
    (hμs_pos : 0 < μs) (hμs_le : μs ≤ μP) (hε : 0 < ε) {ys xStar : H} (hys : ys ∈ P)
    (hfys : f ys ≤ v) (hxStar : xStar ∈ P) (hmin : ∀ w ∈ P, f xStar ≤ f w) :
    adaResStageEpochs f g P L μs ε ys ≤ ⌈log (16 * (f ys - f xStar) / (ε * μs))⌉₊ := by
  set A := 16 * (f ys - f xStar) / (ε * μs); set T := ⌈log A⌉₊
  refine (adaResStageEpochs_spec_and_le (T := T) fun ⟨_, hgt⟩ ↦ ?_).2
  set yT := (adaResInnerStep f g P L μs)^[T] ys
  have hnorm := mul_le_mul_of_nonneg_left (norm_metricProjGradStep_sub_sq_le hQG.isClosed
    hQG.convex hL hsmooth (iterate_adaResInnerStep_mem_le f g μs hQG.convex hQG.isClosed
      hL hys T).1 hmin) hL.le
  have := hL.ne'; have := hε.ne'; have := hμs_pos.ne'
  rw [show L * (2 / L * (f yT - f xStar)) = 2 * (f yT - f xStar) by field_simp] at hnorm
  have hsub := iterate_adaResInnerStep_sub_le hf_conv hL hsmooth hQG hμs_pos hμs_le hys hfys
    hxStar hmin T
  have hA0 : 0 ≤ A := div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 (hmin ys hys)))
    (by positivity)
  have hmul := mul_le_mul_of_nonneg_left (mul_exp_neg_ceil_log_le hA0)
    (by positivity : 0 ≤ ε * μs / 8)
  rw [show ε * μs / 8 * (A * exp (-(T : ℝ))) = 2 * (exp (-(T : ℝ)) * (f ys - f xStar)) by
    simp only [A]; field_simp; ring, mul_one] at hmul
  linarith

/-- Iteration complexity of `adaResFeasible` in the underestimated regime `0 < μ0 ≤ μP ≤ 1`. -/
theorem adaResFeasible_steps_le_of_le (hf_conv : ConvexOn ℝ univ f) (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f g) (hQG : HasSublevelQuadraticGrowthOn f P v (μP * L))
    (hμ0 : 0 < μ0) (hμ0_le : μ0 ≤ μP) (hμP_le : μP ≤ 1) (hε : 0 < ε) {yInit xStar : H}
    (hyInit : yInit ∈ P) (hfy : f yInit ≤ v) (hxStar : xStar ∈ P) (hmin : ∀ w ∈ P, f xStar ≤ f w) :
    (adaResFeasible f g P L μ0 ε yInit).steps ≤
      ⌈2 * √(exp 1 / μ0) - 1⌉₊ * ⌈log (16 * (f yInit - f xStar) / (ε * μ0))⌉₊ := by
  classical
  have hh0 := adaResStageHalts_of_mu_le hf_conv hL hsmooth hQG hμP_le hμ0 hε hyInit hfy hxStar hmin
    (s := 0) (by simpa using hμ0_le)
  have hs0 : (adaResFeasible f g P L μ0 ε yInit).stage = 0 := by
    dsimp [adaResFeasible]; split_ifs with h; · exact Nat.le_zero.1 (Nat.find_min' h hh0)
    · rfl
  have hsteps_eq : (adaResFeasible f g P L μ0 ε yInit).steps =
      adaResStageEpochs f g P L μ0 ε yInit * adaResEpochSteps μ0 := by
    change ∑ k ∈ Finset.range ((adaResFeasible f g P L μ0 ε yInit).stage + 1), _ = _
    rw [hs0, Finset.sum_range_one, pow_zero, div_one]; rfl
  rw [hsteps_eq, mul_comm, adaResEpochSteps_eq_ceil hμ0 (hμ0_le.trans hμP_le)]
  exact Nat.mul_le_mul_left _
    (stageEpochs_le_of_mu_le hf_conv hL hsmooth hQG hμ0 hμ0_le hε hyInit hfy hxStar hmin)

/-- Iteration complexity of `adaRes` in the underestimated regime `0 < μ0 ≤ μP ≤ 1`. -/
theorem adaRes_steps_le_of_le (hf_conv : ConvexOn ℝ univ f) (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f g) {y0 xStar : H}
    (hQG : HasSublevelQuadraticGrowthOn f P (f (metricProj P y0)) (μP * L))
    (hμ0 : 0 < μ0) (hμ0_le : μ0 ≤ μP) (hμP_le : μP ≤ 1) (hε : 0 < ε)
    (hxStar : xStar ∈ P) (hmin : ∀ w ∈ P, f xStar ≤ f w) :
    (adaRes f g P L μ0 ε y0).steps ≤
      1 + ⌈2 * √(exp 1 / μ0) - 1⌉₊ *
        ⌈log (16 * (f (metricProj P y0) - f xStar) / (ε * μ0))⌉₊ :=
  Nat.add_le_add_left
    (adaResFeasible_steps_le_of_le hf_conv hL hsmooth hQG hμ0 hμ0_le hμP_le hε
      (metricProj_mem hQG.nonempty hQG.isClosed hQG.convex y0) le_rfl hxStar hmin) 1

private lemma sStar_bounds (hμP : 0 < μP) (hgt : μP < μ0) :
    1 ≤ ⌈log (μ0 / μP) / log 2⌉₊ ∧
      (2 : ℝ) ^ ⌈log (μ0 / μP) / log 2⌉₊ = 2 * (2 : ℝ) ^ (⌈log (μ0 / μP) / log 2⌉₊ - 1) ∧
      μ0 / 2 ^ ⌈log (μ0 / μP) / log 2⌉₊ ≤ μP ∧
      (2 : ℝ) ^ ⌈log (μ0 / μP) / log 2⌉₊ / μ0 ≤ 2 / μP ∧
      μP / 2 < μ0 / 2 ^ ⌈log (μ0 / μP) / log 2⌉₊ ∧
      (∀ k < ⌈log (μ0 / μP) / log 2⌉₊, μP < μ0 / 2 ^ k) := by
  set s := ⌈log (μ0 / μP) / log 2⌉₊; have hμ0 := hμP.trans hgt; have hlog2 := log_pos one_lt_two
  have hratio : 1 < μ0 / μP := (one_lt_div hμP).2 hgt
  have hs1 : 1 ≤ s := Nat.ceil_pos.2 (div_pos (log_pos hratio) hlog2)
  have hpow : (2 : ℝ) ^ s = 2 * (2 : ℝ) ^ (s - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hs1, pow_succ']
  have hlt : (2 : ℝ) ^ (s - 1) < μ0 / μP := by
    have h1 := Nat.ceil_lt_add_one (div_nonneg (log_nonneg hratio.le) hlog2.le)
    have hc : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs1, Nat.cast_one]
    have hexp := exp_lt_exp.2 ((lt_div_iff₀ hlog2).1
      (by linarith : ((s - 1 : ℕ) : ℝ) < log (μ0 / μP) / log 2))
    rwa [exp_nat_mul, exp_log zero_lt_two, exp_log (by positivity)] at hexp
  have h2m : (2 : ℝ) ^ (s - 1) * μP < μ0 := (lt_div_iff₀ hμP).1 hlt
  refine ⟨hs1, hpow, mu_div_two_pow_ceil_le hμP hμ0,
    (div_le_div_iff₀ hμ0 hμP).2 (by rw [hpow]; linarith),
    (div_lt_div_iff₀ zero_lt_two (by positivity)).2 (by rw [hpow]; linarith), fun k hk ↦ ?_⟩
  exact ((lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (s - 1))).2 (by linarith)).trans_le
    (div_le_div_of_nonneg_left hμ0.le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)))

private lemma stageEpochs_le_Tover_of_lt (hL : 0 < L) (hsmooth : HasLipschitzGrad L f g)
    (hQG : HasSublevelQuadraticGrowthOn f P v (μP * L)) (hμP_pos : 0 < μP) (hε : 0 < ε)
    {yInit xStar : H} (hyInit : yInit ∈ P) (hmin : ∀ w ∈ P, f xStar ≤ f w) {k : ℕ}
    (hgt_k : μP < μ0 / 2 ^ k) :
    adaResStageEpochs f g P L (μ0 / 2 ^ k) ε (adaResStageStart f g P L μ0 ε yInit k) ≤
      ⌈log (256 * (f yInit - f xStar) / (ε * μP ^ 2))⌉₊ := by
  obtain ⟨hk_mem, hk_le⟩ := adaResStageStart_mem_le f g μ0 ε hQG.convex hQG.isClosed hL hyInit k
  have hnn0 := (sub_nonneg.2 (hmin _ hk_mem)).trans (sub_le_sub_right hk_le _)
  have hr0 := (norm_metricProjGradStep_sub_sq_le hQG.isClosed hQG.convex hL hsmooth
    hk_mem hmin).trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hk_le _) (by positivity))
  refine (adaResStageEpochs_spec_and_le
    (not_adaResContinue_of_bound f g P hL (hμP_pos.trans hgt_k) hε hr0)).2.trans
    (ceil_log_mono (by positivity) ?_)
  have := hL.ne'
  rw [show 128 * L * (2 / L * (f yInit - f xStar)) = 256 * (f yInit - f xStar) by field_simp; ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμP_pos.le hgt_k.le 2) hε.le)

private lemma adaResStage_range_sum_le (hL : 0 < L) (hsmooth : HasLipschitzGrad L f g)
    (hQG : HasSublevelQuadraticGrowthOn f P v (μP * L)) (hμP_pos : 0 < μP) (hμ0 : 0 < μ0)
    (hε : 0 < ε) {yInit xStar : H} (hyInit : yInit ∈ P) (hmin : ∀ w ∈ P, f xStar ≤ f w)
    (m : ℕ) (hm_hi : ∀ k < m, μP < μ0 / 2 ^ k) (hm_lo : μ0 / 2 ^ m ≤ exp 1) :
    ∑ k ∈ Finset.range m, ((adaResStageEpochs f g P L (μ0 / 2 ^ k) ε
      (adaResStageStart f g P L μ0 ε yInit k) * adaResEpochSteps (μ0 / 2 ^ k) : ℕ) : ℝ) ≤
      2 * √(exp 1) / (√2 - 1) * (√((2 : ℝ) ^ m / μ0) - √(1 / μ0)) *
        (⌈log (256 * (f yInit - f xStar) / (ε * μP ^ 2))⌉₊ : ℝ) := by
  classical
  set Tover := ⌈log (256 * (f yInit - f xStar) / (ε * μP ^ 2))⌉₊
  set S := (Finset.range m).filter (fun k ↦ μ0 / 2 ^ k ≤ 16)
  set gK : ℕ → ℝ := fun k ↦ 2 * √(exp 1 / (μ0 / 2 ^ k))
  have hstep1 : ∑ k ∈ Finset.range m, ((adaResStageEpochs f g P L (μ0 / 2 ^ k) ε
      (adaResStageStart f g P L μ0 ε yInit k) * adaResEpochSteps (μ0 / 2 ^ k) : ℕ) : ℝ) ≤
      (Tover : ℝ) * ∑ k ∈ S, (adaResEpochSteps (μ0 / 2 ^ k) : ℝ) := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun k ↦ μ0 / 2 ^ k ≤ 16) (Finset.range m))
      fun k hk hnotS ↦ ?_, Finset.mul_sum]
    · exact Finset.sum_le_sum fun k hk ↦ (Nat.cast_mul _ _).trans_le (mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 (stageEpochs_le_Tover_of_lt hL hsmooth hQG hμP_pos hε hyInit hmin
          (hm_hi k (Finset.mem_range.1 (Finset.mem_filter.1 hk).1)))) (Nat.cast_nonneg _))
    · have hgt16 : 16 < μ0 / 2 ^ k := by simpa [S, hk] using hnotS
      have h0 : adaResStageEpochs f g P L (μ0 / 2 ^ k) ε
          (adaResStageStart f g P L μ0 ε yInit k) = 0 :=
        Nat.le_zero.1 (adaResStageEpochs_spec_and_le (T := 0) fun ⟨hdec, hgt⟩ ↦ by
          simp only [Function.iterate_zero_apply, Nat.cast_zero, neg_zero, exp_zero,
            mul_one] at hdec hgt
          nlinarith [(div_lt_one (by linarith : 0 < μ0 / 2 ^ k)).2 hgt16,
            mul_pos hε (by linarith : 0 < μ0 / 2 ^ k)]).2
      simp [h0]
  have hK_sum : ∑ k ∈ S, (adaResEpochSteps (μ0 / 2 ^ k) : ℝ) ≤ ∑ k ∈ Finset.range m, gK k := by
    have hge_exp : ∀ μr : ℝ, exp 1 ≤ μr → adaResEpochSteps μr = 1 := fun μr hμr ↦ by
      rw [adaResEpochSteps_def, max_eq_left_iff]
      exact Nat.ceil_le.2 (by
        rw [Nat.cast_one]
        linarith [sqrt_le_one.2 ((div_le_one (lt_of_lt_of_le (exp_pos 1) hμr)).2 hμr)])
    refine (?_ : ∑ k ∈ S, (adaResEpochSteps (μ0 / 2 ^ k) : ℝ) ≤ ∑ k ∈ S, gK k).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity)
    by_cases hall : ∀ k ∈ S, μ0 / 2 ^ k ≤ 4 * exp 1
    · exact Finset.sum_le_sum fun k hk ↦
        adaResEpochSteps_le_two_mul_sqrt (by positivity) (hall k hk)
    · push Not at hall; obtain ⟨k0, hk0S, hk0_gt⟩ := hall
      have hk0_le16 : μ0 / 2 ^ k0 ≤ 16 := (Finset.mem_filter.1 hk0S).2
      have hsh : ∀ j : ℕ, μ0 / (2 : ℝ) ^ (k0 + j) = (μ0 / 2 ^ k0) / 2 ^ j :=
        fun j ↦ by rw [pow_add, div_div]
      have hk02_lt : k0 + 2 < m := by
        by_contra h
        have h1 := div_le_div_of_nonneg_left hμ0.le (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : m ≤ k0 + 2))
        rw [hsh 2] at h1; norm_num at h1; linarith
      set T : Finset ℕ := {k0, k0 + 1, k0 + 2}
      have hTS : T ⊆ S := fun j hj ↦ by
        have : j = k0 ∨ j = k0 + 1 ∨ j = k0 + 2 := by simpa [T] using hj
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
          (div_le_div_of_nonneg_left hμ0.le (by positivity)
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))).trans hk0_le16⟩
      rw [← Finset.sum_sdiff hTS, ← Finset.sum_sdiff hTS]
      refine add_le_add (Finset.sum_le_sum fun k hk ↦ ?_) ?_
      · obtain ⟨hkS, hkT⟩ := Finset.mem_sdiff.1 hk
        have hk_ge : k0 + 3 ≤ k := by
          by_contra hlt; have : k ≠ k0 ∧ k ≠ k0 + 1 ∧ k ≠ k0 + 2 := by simpa [T] using hkT
          have hbig := div_le_div_of_nonneg_left hμ0.le (by positivity : (0 : ℝ) < 2 ^ (k + 1))
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k + 1 ≤ k0))
          rw [pow_succ, ← div_div] at hbig; linarith [(Finset.mem_filter.1 hkS).2, exp_one_gt_d9]
        have h1 := div_le_div_of_nonneg_left hμ0.le (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk_ge)
        rw [hsh] at h1; norm_num at h1
        exact adaResEpochSteps_le_two_mul_sqrt (by positivity) (by linarith [exp_one_gt_d9])
      · simp only [T, Finset.sum_insert (show k0 ∉ ({k0 + 1, k0 + 2} : Finset ℕ) by simp),
          Finset.sum_insert (show k0 + 1 ∉ ({k0 + 2} : Finset ℕ) by simp), Finset.sum_singleton]
        have h1 := hsh 1; have h2 := hsh 2; norm_num at h1 h2
        rw [hge_exp _ (by linarith [exp_pos 1]), hge_exp _ (by linarith [exp_pos 1]),
          hge_exp _ (by linarith)]
        have hlb : ∀ c μr : ℝ, 0 ≤ c → 0 < μr → c ^ 2 * μr ≤ exp 1 →
            2 * c ≤ 2 * √(exp 1 / μr) := fun c μr hc hμr hle ↦
          mul_le_mul_of_nonneg_left ((le_sqrt hc (div_nonneg (exp_nonneg 1) hμr.le)).2
            ((le_div_iff₀ hμr).2 hle)) zero_le_two
        dsimp [gK]
        linarith [hlb (3 / 8) (μ0 / 2 ^ k0) (by norm_num) (by positivity)
            (by nlinarith [exp_one_gt_d9]),
          hlb (1 / 2) (μ0 / 2 ^ (k0 + 1)) (by norm_num) (by positivity)
            (by nlinarith [exp_one_gt_d9]),
          hlb (3 / 4) (μ0 / 2 ^ (k0 + 2)) (by norm_num) (by positivity)
            (by nlinarith [exp_one_gt_d9])]
  have hsqrt2_gt : 1 < √2 := (lt_sqrt zero_le_one).2 (by norm_num)
  have hgeom : ∑ k ∈ Finset.range m, gK k =
      2 * √(exp 1) / (√2 - 1) * (√((2 : ℝ) ^ m / μ0) - √(1 / μ0)) := by
    have hterm : ∀ k : ℕ, gK k = 2 * √(exp 1 / μ0) * (√2) ^ k := fun k ↦ by
      dsimp [gK]; rw [div_div_eq_mul_div, mul_div_right_comm, sqrt_mul (by positivity),
        sqrt_two_pow, mul_assoc]
    simp_rw [hterm]; rw [← Finset.mul_sum, geom_sum_eq hsqrt2_gt.ne' m,
      show √(exp 1 / μ0) = √(exp 1) * √(1 / μ0) by rw [← sqrt_mul (exp_nonneg 1), mul_one_div],
      show √((2 : ℝ) ^ m / μ0) = √(1 / μ0) * (√2) ^ m by
        rw [← sqrt_two_pow, ← sqrt_mul (by positivity), one_div_mul_eq_div]]
    ring
  exact hstep1.trans ((mul_le_mul_of_nonneg_left (hK_sum.trans_eq hgeom)
    (Nat.cast_nonneg _)).trans_eq (by ring))

private lemma adaResStage_sStar_sum_le (hL : 0 < L) (hsmooth : HasLipschitzGrad L f g)
    (hQG : HasSublevelQuadraticGrowthOn f P v (μP * L)) (hμP_pos : 0 < μP) (hμP_le : μP ≤ 1)
    (hgt : μP < μ0) (hε : 0 < ε) {yInit xStar : H} (hyInit : yInit ∈ P)
    (hmin : ∀ w ∈ P, f xStar ≤ f w) :
    ∑ k ∈ Finset.range ⌈log (μ0 / μP) / log 2⌉₊,
      ((adaResStageEpochs f g P L (μ0 / 2 ^ k) ε (adaResStageStart f g P L μ0 ε yInit k) *
        adaResEpochSteps (μ0 / 2 ^ k) : ℕ) : ℝ) ≤
      2 * √(exp 1) / (√2 - 1) * (√(2 / μP) - √(1 / μ0)) *
        (⌈log (256 * (f yInit - f xStar) / (ε * μP ^ 2))⌉₊ : ℝ) := by
  obtain ⟨-, -, hμ_le, hpow_s, -, hhi⟩ := sStar_bounds hμP_pos hgt
  exact (adaResStage_range_sum_le hL hsmooth hQG hμP_pos (hμP_pos.trans hgt) hε hyInit hmin _ hhi
    (hμ_le.trans (hμP_le.trans (one_le_exp zero_le_one)))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (sqrt_le_sqrt hpow_s) _)
      (div_nonneg (by positivity) (sub_nonneg.2 ((lt_sqrt zero_le_one).2 (by norm_num)).le)))
      (Nat.cast_nonneg _))

/-- Logarithmic iteration complexity of `adaRes` in the overestimated regime `0 < μP < μ0`,
matching Fercoq and Qu's geometric halving bound. -/
theorem adaRes_steps_le_of_gt (hf_conv : ConvexOn ℝ univ f) (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f g) {y0 xStar : H}
    (hQG : HasSublevelQuadraticGrowthOn f P (f (metricProj P y0)) (μP * L))
    (hμP_pos : 0 < μP) (hμP_le : μP ≤ 1) (hgt : μP < μ0)
    (hε : 0 < ε) (hxStar : xStar ∈ P) (hmin : ∀ w ∈ P, f xStar ≤ f w) :
    ((adaRes f g P L μ0 ε y0).steps : ℝ) ≤
      1 + 2 * √(exp 1) / (√2 - 1) * (√(2 / μP) - √(1 / μ0)) *
            (⌈log (256 * (f (metricProj P y0) - f xStar) / (ε * μP ^ 2))⌉₊ : ℝ) +
        (⌈2 * √(2 * exp 1 / μP) - 1⌉₊ : ℝ) *
          (⌈log (32 * (f (metricProj P y0) - f xStar) / (ε * μP))⌉₊ : ℝ) := by
  classical
  have hμ0 := hμP_pos.trans hgt; set yInit := metricProj P y0
  have hyInit : yInit ∈ P := metricProj_mem hQG.nonempty hQG.isClosed hQG.convex y0
  set sStar := ⌈log (μ0 / μP) / log 2⌉₊
  obtain ⟨-, -, hμ_sStar_le, -, hμ_sStar_gt, -⟩ := sStar_bounds hμP_pos hgt
  have hs_le : (adaResFeasible f g P L μ0 ε yInit).stage ≤ sStar :=
    adaResFeasible_stage_le hf_conv hL hsmooth hQG hμ0 hμP_le hε hyInit le_rfl hxStar hmin
  set stepTerm : ℕ → ℝ := fun k ↦ ((adaResStageEpochs f g P L (μ0 / 2 ^ k) ε
    (adaResStageStart f g P L μ0 ε yInit k) * adaResEpochSteps (μ0 / 2 ^ k) : ℕ) : ℝ)
  have hcast : ((adaResFeasible f g P L μ0 ε yInit).steps : ℝ) ≤
      (∑ k ∈ Finset.range sStar, stepTerm k) + stepTerm sStar := by
    rw [← Finset.sum_range_succ]
    have hst : ((adaResFeasible f g P L μ0 ε yInit).steps : ℝ) =
        ∑ k ∈ Finset.range ((adaResFeasible f g P L μ0 ε yInit).stage + 1), stepTerm k := by
      dsimp [adaResFeasible, stepTerm]; rw [Nat.cast_sum]
    rw [hst]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hs_le))
      fun _ _ _ ↦ Nat.cast_nonneg _
  have hover := adaResStage_sStar_sum_le hL hsmooth hQG hμP_pos hμP_le hgt hε hyInit hmin
  have hlast : stepTerm sStar ≤
      (⌈2 * √(2 * exp 1 / μP) - 1⌉₊ : ℝ) * (⌈log (32 * (f yInit - f xStar) / (ε * μP))⌉₊ : ℝ) := by
    set yS := adaResStageStart f g P L μ0 ε yInit sStar
    obtain ⟨hyS_mem, hyS_le⟩ :=
      adaResStageStart_mem_le f g μ0 ε hQG.convex hQG.isClosed hL hyInit sStar
    have hE : adaResStageEpochs f g P L (μ0 / 2 ^ sStar) ε yS ≤
        ⌈log (32 * (f yInit - f xStar) / (ε * μP))⌉₊ := by
      have hnnS : 0 ≤ 16 * (f yS - f xStar) / (ε * (μ0 / 2 ^ sStar)) :=
        div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 (hmin _ hyS_mem))) (by positivity)
      refine (stageEpochs_le_of_mu_le hf_conv hL hsmooth hQG (by positivity) hμ_sStar_le hε
        hyS_mem hyS_le hxStar hmin).trans (ceil_log_mono hnnS ?_)
      have hm := mul_le_mul ((div_le_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith) :
        16 / (ε * (μ0 / 2 ^ sStar)) ≤ 32 / (ε * μP)) (sub_le_sub_right hyS_le (f xStar))
        (sub_nonneg.2 (hmin _ hyS_mem)) (by positivity)
      linarith [show 16 / (ε * (μ0 / 2 ^ sStar)) * (f yS - f xStar) =
          16 * (f yS - f xStar) / (ε * (μ0 / 2 ^ sStar)) by ring,
        show 32 / (ε * μP) * (f yInit - f xStar) = 32 * (f yInit - f xStar) / (ε * μP) by ring]
    have hK : adaResEpochSteps (μ0 / 2 ^ sStar) ≤ ⌈2 * √(2 * exp 1 / μP) - 1⌉₊ := by
      rw [adaResEpochSteps_eq_ceil (by positivity) (hμ_sStar_le.trans hμP_le)]
      exact Nat.ceil_mono (sub_le_sub_right (mul_le_mul_of_nonneg_left (sqrt_le_sqrt
        ((div_le_div_iff₀ (by positivity) hμP_pos).2
          (by linarith [mul_le_mul_of_nonneg_left hμ_sStar_gt.le (exp_nonneg 1)]))) zero_le_two) _)
    exact (Nat.cast_mul _ _).trans_le (by
      rw [mul_comm (⌈2 * √(2 * exp 1 / μP) - 1⌉₊ : ℝ)]
      exact mul_le_mul (Nat.cast_le.2 hE) (Nat.cast_le.2 hK) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _))
  linarith [show ((adaRes f g P L μ0 ε y0).steps : ℝ) =
    1 + ((adaResFeasible f g P L μ0 ε yInit).steps : ℝ) by simp [adaRes, yInit]]

private lemma coarse_last_stage_ineq {r : ℝ} {Tover Tp Tl : ℕ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    (hT3 : 3 ≤ Tover) (hTp1 : 1 ≤ Tp) (hTp_le : Tp ≤ Tover) (hTl1 : 1 ≤ Tl)
    (hB1 : exp 1 ^ (Tp + Tl - 1) < 16 * r ^ (Tp - 1))
    (hB2 : 8 * exp 1 ^ (Tp + Tl - 1) < exp 1 ^ Tover * r ^ (Tp - 1)) :
    (Tp : ℝ) + √2 * (Tl : ℝ) ≤ (√(2 * r) - 1) / (√2 - 1) * (Tover : ℝ) := by
  have he_gt : (2.718 : ℝ) < exp 1 := by linarith [exp_one_gt_d9]
  have he_lt : exp 1 < (2.72 : ℝ) := by linarith [exp_one_lt_d9]
  have he1 : 1 ≤ exp 1 := one_le_exp zero_le_one
  have hsqrt2_gt : 1 < √2 := (lt_sqrt zero_le_one).2 (by norm_num)
  have hsqrt2_lt : √2 < (1.42 : ℝ) := (sqrt_lt' (by norm_num)).2 (by norm_num)
  set c := (√(2 * r) - 1) / (√2 - 1)
  have hc1 : 1 < c := (one_lt_div (sub_pos.2 hsqrt2_gt)).2
    (sub_lt_sub_right (sqrt_lt_sqrt zero_le_two (by linarith)) 1)
  have htl : ∀ {k n : ℕ} {a : ℝ}, 1 ≤ k → k ≤ Tp → r ≤ a →
      16 * a ^ (k - 1) ≤ (2.718 : ℝ) ^ (k + n) → Tl ≤ n := fun {k n a} hk1 hkTp hra hnum ↦ by
    by_contra hlt
    have h1 := mul_le_mul ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hra _)
        (by norm_num)).trans (hnum.trans (pow_le_pow_left₀ (by norm_num) he_gt.le _)))
      (pow_le_pow_left₀ (by linarith) (by linarith : r ≤ exp 1) (Tp - k)) (by positivity)
      (by positivity)
    rw [mul_assoc, ← pow_add, show k - 1 + (Tp - k) = Tp - 1 by omega, ← pow_add] at h1
    linarith [h1.trans (pow_le_pow_right₀ he1 (show k + n + (Tp - k) ≤ Tp + Tl - 1 by omega))]
  have hTl2 : (Tl : ℝ) ≤ 2 := by exact_mod_cast htl (k := 1) (n := 2) le_rfl hTp1 hr2 (by norm_num)
  have hTp6 : Tp ≤ 6 := by
    by_contra h; have := htl (k := 7) (n := 0) (by omega) (by omega) hr2 (by norm_num); omega
  have h8e : 8 * exp 1 ^ Tp ≤ 8 * exp 1 ^ (Tp + Tl - 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ he1 (by omega)) (by norm_num)
  have hT4 : (4 : ℝ) ≤ Tover := by
    by_contra h
    have hTlt : Tover < 4 := by exact_mod_cast not_le.1 h
    have h3 : Tover = 3 := by omega
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith : r ≤ exp 1)
      (Tp - 1)) (by positivity : 0 ≤ exp 1 ^ 3)
    rw [← pow_add, show 3 + (Tp - 1) = 2 + Tp by omega, pow_add] at h1; rw [h3] at hB2
    nlinarith [pow_pos (exp_pos 1) Tp, show exp 1 ^ 2 < 8 by nlinarith [exp_pos 1]]
  have hc_ge : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ 2 * r → b * (1.42 - 1) ≤ a - 1 → b ≤ c :=
    fun ha hb ha2 hba ↦ (le_div_iff₀ (sub_pos.2 hsqrt2_gt)).2
      (by nlinarith [(le_sqrt ha (by positivity)).2 ha2])
  by_cases hr124 : r ≤ 1.24
  · by_cases hgap : Tover ≤ Tp + 1
    · have h1 := mul_le_mul (pow_le_pow_right₀ he1 hgap) ((pow_le_pow_left₀ (by linarith)
        hr124 _).trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 1.24) (by omega : Tp - 1 ≤ 5)))
        (by positivity) (by positivity)
      rw [pow_succ'] at h1
      nlinarith [pow_pos (exp_pos 1) Tp, show exp 1 * (1.24 : ℝ) ^ 5 < 8 by nlinarith]
    · have hmul : (Tover : ℝ) ≤ c * Tover := le_mul_of_one_le_left (by positivity) hc1.le
      by_cases hTp1eq : Tp = 1
      · subst hTp1eq; simp only [Nat.cast_one]; nlinarith
      · have : (Tl : ℝ) ≤ 1 := by
          exact_mod_cast htl (k := 2) (n := 1) (by omega) (by omega) hr124 (by norm_num)
        have : (Tp : ℝ) + 2 ≤ Tover := by exact_mod_cast (show Tp + 2 ≤ Tover by omega)
        nlinarith
  · push Not at hr124
    have hc19 : (19 / 14 : ℝ) ≤ c := hc_ge (a := 1.57) (by norm_num) (by norm_num) (by linarith)
      (by norm_num)
    by_cases hTp4 : 4 ≤ Tp
    · have : (Tl : ℝ) ≤ 1 := by
        exact_mod_cast htl (k := 4) (n := 1) (by omega) hTp4 hr2 (by norm_num)
      have : (Tp : ℝ) ≤ Tover := by exact_mod_cast hTp_le
      nlinarith
    · by_cases hTp2 : Tp ≤ 2
      · have : (Tp : ℝ) ≤ 2 := by exact_mod_cast hTp2
        nlinarith
      · have hTp3 : Tp = 3 := by omega
        subst hTp3
        rcases le_or_gt r 1.84 with hr184 | hr184
        · have : (Tl : ℝ) ≤ 1 := by
            exact_mod_cast htl (k := 3) (n := 1) (by omega) le_rfl hr184 (by norm_num)
          norm_num; nlinarith
        · have hc2 : (2 : ℝ) ≤ c := hc_ge (a := 1.9) (by norm_num) (by norm_num) (by linarith)
            (by norm_num)
          norm_num; nlinarith

/-- Coarse final-stage logarithmic iteration complexity of `adaRes` for all `0 < μP < μ0`
(`μP ≤ 1`), matching the `(16 √(2e/μP), 2 Δ / (ε μP))` form of Fercoq and Qu. -/
theorem adaRes_steps_le_of_gt_coarse (hf_conv : ConvexOn ℝ univ f) (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f g) {y0 xStar : H}
    (hQG : HasSublevelQuadraticGrowthOn f P (f (metricProj P y0)) (μP * L))
    (hμP_pos : 0 < μP) (hμP_le : μP ≤ 1) (hgt : μP < μ0)
    (hε : 0 < ε) (hxStar : xStar ∈ P) (hmin : ∀ w ∈ P, f xStar ≤ f w) :
    ((adaRes f g P L μ0 ε y0).steps : ℝ) ≤
      1 + 2 * √(exp 1) / (√2 - 1) * (√(2 / μP) - √(1 / μ0)) *
            (⌈log (256 * (f (metricProj P y0) - f xStar) / (ε * μP ^ 2))⌉₊ : ℝ) +
        (⌈16 * √(2 * exp 1) / √μP⌉₊ : ℝ) *
          (⌈log (2 * (f (metricProj P y0) - f xStar) / (ε * μP))⌉₊ : ℝ) := by
  classical
  have hμ0 := hμP_pos.trans hgt; set yInit := metricProj P y0
  have hyInit : yInit ∈ P := metricProj_mem hQG.nonempty hQG.isClosed hQG.convex y0
  set Δ := f yInit - f xStar; set Tover := ⌈log (256 * Δ / (ε * μP ^ 2))⌉₊
  set Mid := 2 * √(exp 1) / (√2 - 1) * (√(2 / μP) - √(1 / μ0)) * (Tover : ℝ)
  set Last := (⌈16 * √(2 * exp 1) / √μP⌉₊ : ℝ) * (⌈log (2 * Δ / (ε * μP))⌉₊ : ℝ)
  have hMid_nn : 0 ≤ Mid := mul_nonneg (mul_nonneg (div_nonneg (by positivity)
    (sub_nonneg.2 ((lt_sqrt zero_le_one).2 (by norm_num)).le)) (sub_nonneg.2 (sqrt_le_sqrt
      ((div_le_div_iff₀ hμ0 hμP_pos).2 (by linarith))))) (Nat.cast_nonneg _)
  by_cases hhi : ε * μP / 2 < Δ
  · have hmain := adaRes_steps_le_of_gt hf_conv hL hsmooth hQG hμP_pos hμP_le hgt hε hxStar hmin
    set u := 2 * Δ / (ε * μP); set x := √(2 * exp 1 / μP)
    have hu1 : 1 < u := (one_lt_div (by positivity)).2 (by linarith)
    have hnr : (1 : ℝ) ≤ ⌈log u⌉₊ := by exact_mod_cast Nat.ceil_pos.2 (log_pos hu1)
    have hclog : (⌈log (32 * Δ / (ε * μP))⌉₊ : ℝ) ≤ 4 * ⌈log u⌉₊ := by
      have h16 : log 16 ≤ 3 := (log_le_iff_le_exp (by norm_num)).2 (by
        rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, exp_nat_mul]
        exact (by norm_num : (16 : ℝ) ≤ 2.7 ^ 3).trans
          (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 3))
      exact_mod_cast Nat.ceil_le.2 (by
        rw [show 32 * Δ / (ε * μP) = 16 * u by simp only [u]; ring,
          log_mul (by norm_num) (zero_lt_one.trans hu1).ne', Nat.cast_mul, Nat.cast_ofNat]
        linarith [Nat.le_ceil (log u)])
    have hx1 : 1 ≤ x := (le_sqrt zero_le_one (by positivity)).2
      (by rw [one_pow]; exact (one_le_div hμP_pos).2 (by linarith [exp_one_gt_d9]))
    have hcx : 4 * (⌈2 * x - 1⌉₊ : ℝ) ≤ (⌈16 * √(2 * exp 1) / √μP⌉₊ : ℝ) :=
      (by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * x - 1)] : _ ≤ 16 * x).trans (by
        rw [show x = √(2 * exp 1) / √μP from sqrt_div (by positivity) _, mul_div_assoc']
        exact Nat.le_ceil _)
    linarith [(mul_le_mul_of_nonneg_left hclog (Nat.cast_nonneg ⌈2 * x - 1⌉₊)).trans
      ((by ring : _ = (4 * (⌈2 * x - 1⌉₊ : ℝ)) * ⌈log u⌉₊).trans_le
        (mul_le_mul_of_nonneg_right hcx (Nat.cast_nonneg _)))]
  by_cases hlo : Δ ≤ ε * μP / 16
  · have hstop : L * ‖metricProjGradStep g P L yInit - yInit‖ ^ 2 ≤ ε * μ0 / 8 := by
      have h1 := mul_le_mul_of_nonneg_left
        (norm_metricProjGradStep_sub_sq_le hQG.isClosed hQG.convex hL hsmooth hyInit hmin) hL.le
      have := hL.ne'; rw [show L * (2 / L * Δ) = 2 * Δ by field_simp] at h1; nlinarith
    rw [adaRes_eq_of_stop_zero f g P L μ0 ε y0 hstop]; simp only [Nat.cast_one]
    linarith [show 0 ≤ Last by positivity]
  push Not at hhi hlo; have hΔ_pos : 0 < Δ := lt_trans (by positivity) hlo
  set out := adaResFeasible f g P L μ0 ε yInit
  suffices hfeas : (out.steps : ℝ) ≤ Mid by
    linarith [show ((adaRes f g P L μ0 ε y0).steps : ℝ) = 1 + (out.steps : ℝ) by
      simp [adaRes, out, yInit], show 0 ≤ Last by positivity]
  set sStar := ⌈log (μ0 / μP) / log 2⌉₊
  obtain ⟨hsStar_pos, hpow_eq, hμ_sStar_le, -, -, hhi_k⟩ := sStar_bounds hμP_pos hgt
  have hs_le : out.stage ≤ sStar :=
    adaResFeasible_stage_le hf_conv hL hsmooth hQG hμ0 hμP_le hε hyInit le_rfl hxStar hmin
  set stepTerm : ℕ → ℝ := fun k ↦ ((adaResStageEpochs f g P L (μ0 / 2 ^ k) ε
    (adaResStageStart f g P L μ0 ε yInit k) * adaResEpochSteps (μ0 / 2 ^ k) : ℕ) : ℝ)
  have hsteps_eq : (out.steps : ℝ) = ∑ k ∈ Finset.range (out.stage + 1), stepTerm k := by
    change ((∑ k ∈ Finset.range (out.stage + 1), _ : ℕ) : ℝ) = _; rw [Nat.cast_sum]
  rcases lt_or_eq_of_le hs_le with hs_lt | hs_eq
  · exact hsteps_eq.trans_le ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun _ _ _ ↦ Nat.cast_nonneg _).trans
      (adaResStage_sStar_sum_le hL hsmooth hQG hμP_pos hμP_le hgt hε hyInit hmin))
  · set μPrev := μ0 / 2 ^ (sStar - 1); set μLast := μ0 / 2 ^ sStar; set r := μPrev / μP
    set yPrev := adaResStageStart f g P L μ0 ε yInit (sStar - 1)
    set yLast := adaResStageStart f g P L μ0 ε yInit sStar
    set Tp := adaResStageEpochs f g P L μPrev ε yPrev
    set Tl := adaResStageEpochs f g P L μLast ε yLast
    rcases Nat.eq_zero_or_pos Tl with hTl0 | hTl1
    · rw [hsteps_eq, hs_eq, Finset.sum_range_succ,
        show stepTerm sStar = 0 by change ((Tl * _ : ℕ) : ℝ) = 0; simp [hTl0], add_zero]
      exact adaResStage_sStar_sum_le hL hsmooth hQG hμP_pos hμP_le hgt hε hyInit hmin
    have hs1 : 1 ≤ sStar := hsStar_pos
    have hμPrev_eq : μLast = μPrev / 2 := by
      simp only [μLast, μPrev]; rw [show (2 : ℝ) ^ sStar = 2 * 2 ^ (sStar - 1) from hpow_eq]; ring
    have hr1 : 1 < r := (one_lt_div hμP_pos).2 (hhi_k (sStar - 1) (by omega))
    have hr2 : r ≤ 2 := (div_le_iff₀ hμP_pos).2 (by linarith [hμ_sStar_le, hμPrev_eq])
    have hμPrev_le2 : μPrev ≤ 2 := by linarith [(div_le_iff₀ hμP_pos).1 hr2, hμP_le]
    have hμPrev_pos : 0 < μPrev := by positivity
    have hT3 : 3 ≤ Tover := Nat.succ_le_of_lt (Nat.lt_ceil.2 (by
      rw [Nat.cast_ofNat, ← log_exp 2]
      refine log_lt_log (exp_pos 2) (lt_trans (b := 16) (by
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, exp_nat_mul]
        nlinarith [exp_one_lt_d9, exp_pos 1])
        ((lt_div_iff₀ (by positivity)).2
          (by nlinarith [mul_le_mul_of_nonneg_left hμP_le hμP_pos.le])))))
    have hTp_le := stageEpochs_le_Tover_of_lt hL hsmooth hQG hμP_pos hε hyInit hmin
      (hhi_k (sStar - 1) (by omega))
    have hyLast_eq : yLast = (adaResInnerStep f g P L μPrev)^[Tp] yPrev := by
      simp only [yLast, yPrev, Tp, μPrev]; conv_lhs => rw [← Nat.sub_add_cancel hs1]
      rfl
    have hTp1 : 1 ≤ Tp := by
      have hex : ∃ k : ℕ, adaResStageHalts f g P L μ0 ε yInit k :=
        ⟨sStar, adaResStageHalts_of_mu_le hf_conv hL hsmooth hQG hμP_le hμ0 hε hyInit le_rfl
          hxStar hmin hμ_sStar_le⟩
      have hnh := Nat.find_min hex (show sStar - 1 < Nat.find hex by
        have : out.stage = Nat.find hex := by dsimp [out, adaResFeasible]; split_ifs; rfl
        omega)
      by_contra h0; have hTp0 : Tp = 0 := by omega
      have hnot0 := (adaResStageEpochs_spec_and_le
        (not_adaResContinue_of_bound f g P hL hμPrev_pos hε (ys := yPrev) le_rfl)).1
      change ¬ adaResContinue f g P L μPrev ε yPrev Tp at hnot0; rw [hTp0] at hnot0
      have hst : adaResStageStart f g P L μ0 ε yInit ((sStar - 1) + 1) = yPrev := by
        rw [Nat.sub_add_cancel hs1]; change yLast = yPrev; rw [hyLast_eq, hTp0]; rfl
      refine hnot0 ⟨?_, by simpa [adaResStageHalts, hst, μPrev] using hnh⟩
      simp only [Function.iterate_zero_apply, Nat.cast_zero, neg_zero, exp_zero, mul_one]
      nlinarith [(one_le_div hμPrev_pos).2 (by linarith : μPrev ≤ 16),
        sq_nonneg ‖metricProjGradStep g P L yPrev - yPrev‖]
    obtain ⟨hyPrev_mem, hyPrev_le⟩ :=
      adaResStageStart_mem_le f g μ0 ε hQG.convex hQG.isClosed hL hyInit (sStar - 1)
    obtain ⟨hyLast_mem, hyLast_le⟩ :=
      adaResStageStart_mem_le f g μ0 ε hQG.convex hQG.isClosed hL hyInit sStar
    have hcontr : f yLast - f xStar ≤ (r / exp 1) ^ Tp * Δ := by
      have h1 := iterate_adaResInnerStep_sub_le_ratio hf_conv hL hsmooth hQG hμPrev_pos
        (by nlinarith [exp_one_gt_d9, (div_le_iff₀ hμP_pos).1 hr2])
        hyPrev_mem hyPrev_le hxStar hmin Tp
      rw [← hyLast_eq, show μPrev / (exp 1 * μP) = r / exp 1 by simp only [r]; field_simp] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hyPrev_le _) (by positivity))
    have hTl_le : Tl ≤ ⌈log (16 * (f yLast - f xStar) / (ε * μLast))⌉₊ :=
      stageEpochs_le_of_mu_le hf_conv hL hsmooth hQG (by positivity) hμ_sStar_le hε
        hyLast_mem hyLast_le hxStar hmin
    have hX_pos : 0 < 16 * (f yLast - f xStar) / (ε * μLast) :=
      (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 (hmin _ hyLast_mem)))
        (by positivity)).lt_of_ne' fun h0 ↦ by rw [h0, log_zero, Nat.ceil_zero] at hTl_le; omega
    have hpow_lt : exp 1 ^ (Tp + Tl - 1) < (32 * Δ / (ε * μP)) * r ^ (Tp - 1) := by
      have hexp_lt : exp 1 ^ (Tl - 1) < 16 * (f yLast - f xStar) / (ε * μLast) := by
        rw [← exp_nat_mul, mul_one, ← exp_log hX_pos]
        exact exp_lt_exp.2 (Nat.lt_ceil.1 (lt_of_lt_of_le (by omega) hTl_le))
      have h1 : exp 1 ^ (Tl - 1) < ((32 * Δ / (ε * μP)) * r ^ (Tp - 1)) / exp 1 ^ Tp :=
        hexp_lt.trans_le ((div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcontr (by norm_num)) (by positivity)).trans_eq (by
            have := hε.ne'; have := hμP_pos.ne'; have := hμPrev_pos.ne'
            have := (pow_pos (exp_pos 1) Tp).ne'
            rw [div_pow, show r ^ Tp = r * r ^ (Tp - 1) by
              conv_lhs => rw [← Nat.sub_add_cancel hTp1, pow_succ']]
            simp only [hμPrev_eq, r]; field_simp; ring))
      have h2 := mul_lt_mul_of_pos_right h1 (pow_pos (exp_pos 1) Tp)
      rwa [← pow_add, show Tl - 1 + Tp = Tp + Tl - 1 by omega,
        div_mul_cancel₀ _ (pow_pos (exp_pos 1) Tp).ne'] at h2
    have hB1 : exp 1 ^ (Tp + Tl - 1) < 16 * r ^ (Tp - 1) := hpow_lt.trans_le
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).2 (by linarith)) (by positivity))
    have hB2 : 8 * exp 1 ^ (Tp + Tl - 1) < exp 1 ^ Tover * r ^ (Tp - 1) := by
      have hexpT : 256 * Δ / (ε * μP ^ 2) ≤ exp 1 ^ Tover := by
        rw [← exp_nat_mul, mul_one, ← exp_log (by positivity : 0 < 256 * Δ / (ε * μP ^ 2))]
        exact exp_le_exp.2 (Nat.le_ceil _)
      have h32T : 32 * Δ / (ε * μP) ≤ (1 / 8 : ℝ) * exp 1 ^ Tover := by
        have := div_le_div_of_nonneg_left (by positivity : 0 ≤ 32 * Δ) (by positivity)
          (mul_le_mul_of_nonneg_left (by nlinarith : μP ^ 2 ≤ μP) hε.le)
        linarith [show (1 / 8 : ℝ) * (256 * Δ / (ε * μP ^ 2)) = 32 * Δ / (ε * μP ^ 2) by ring]
      linarith [hpow_lt.trans_le (mul_le_mul_of_nonneg_right h32T (by positivity))]
    have hprefix := adaResStage_range_sum_le hL hsmooth hQG hμP_pos hμ0 hε hyInit hmin (sStar - 1)
      (fun k hk ↦ hhi_k k (by omega)) (hμPrev_le2.trans (by linarith [exp_one_gt_d9]))
    rw [show (2 : ℝ) ^ (sStar - 1) / μ0 = 1 / μPrev by
      have := hμ0.ne'; simp only [μPrev]; field_simp] at hprefix
    have hKprev := adaResEpochSteps_le_two_mul_sqrt hμPrev_pos
      (hμPrev_le2.trans (by linarith [exp_one_gt_d9]))
    have hKlast : (adaResEpochSteps μLast : ℝ) ≤ √2 * (2 * √(exp 1 / μPrev)) :=
      (adaResEpochSteps_le_two_mul_sqrt (by positivity : 0 < μLast)
        (hμ_sStar_le.trans (hμP_le.trans (by linarith [exp_one_gt_d9])))).trans_eq (by
          rw [hμPrev_eq, div_div_eq_mul_div, mul_comm (exp 1), mul_div_assoc,
            sqrt_mul zero_le_two]; ring)
    have htwo_step : stepTerm (sStar - 1) + stepTerm sStar ≤
        2 * √(exp 1 / μPrev) * ((Tp : ℝ) + √2 * (Tl : ℝ)) := by
      linarith [(Nat.cast_mul _ _).trans_le (mul_le_mul_of_nonneg_left hKprev (Nat.cast_nonneg Tp)),
        (Nat.cast_mul _ _).trans_le (mul_le_mul_of_nonneg_left hKlast (Nat.cast_nonneg Tl))]
    have htail_id : 2 * √(exp 1 / μPrev) * ((√(2 * r) - 1) / (√2 - 1) * (Tover : ℝ)) =
        2 * √(exp 1) / (√2 - 1) * (√(2 / μP) - √(1 / μPrev)) * (Tover : ℝ) := by
      rw [show √(exp 1 / μPrev) = √(exp 1) * √(1 / μPrev) by
          rw [← sqrt_mul (exp_nonneg 1), mul_one_div],
        ← show √(1 / μPrev) * √(2 * r) = √(2 / μP) by
          rw [← sqrt_mul (by positivity)]; congr 1; simp only [r]
          have := hμPrev_pos.ne'; field_simp]
      ring
    have htail_le := htwo_step.trans ((mul_le_mul_of_nonneg_left
      (coarse_last_stage_ineq hr1 hr2 hT3 hTp1 hTp_le hTl1 hB1 hB2) (by positivity)).trans_eq
        htail_id)
    rw [hsteps_eq, hs_eq, Finset.sum_range_succ]
    conv_lhs => arg 1; rw [show sStar = (sStar - 1) + 1 by omega, Finset.sum_range_succ]
    dsimp [Mid]; linarith

end EpochHilbert

end AdaptiveRestart

section Witnesses

/-- Negative witness: `x ↦ x ^ 4 / 4` on `ℝ` fails `HasSublevelQuadraticGrowthOn` on `Set.univ` at
level `v = 1` for every `μ : ℝ`. -/
theorem not_hasSublevelQuadraticGrowthOn_pow_four_div_four (μ : ℝ) :
    ¬ HasSublevelQuadraticGrowthOn (fun x : ℝ ↦ x ^ 4 / 4) univ 1 μ := by
  intro hQG; have hμ := hQG.pos; set x : ℝ := min 1 (√μ)
  have hx_pos : 0 < x := lt_min zero_lt_one (sqrt_pos.2 hμ)
  have hx4 : x ^ 4 ≤ 1 := pow_le_one₀ hx_pos.le (min_le_left 1 (√μ))
  obtain ⟨xBar, -, hmin, hg⟩ := hQG.exists_isMinOn_of_le (mem_univ x) (by linarith)
  have hxBar0 : xBar = 0 := eq_zero_of_pow_eq_zero (le_antisymm
    (by linarith [hmin 0 (mem_univ 0)]) (by positivity : (0 : ℝ) ≤ xBar ^ 4))
  rw [hxBar0, sub_zero, Real.norm_eq_abs, sq_abs] at hg
  have hx2 : x ^ 2 ≤ μ :=
    (pow_le_pow_left₀ hx_pos.le (min_le_right _ _) 2).trans_eq (sq_sqrt hμ.le)
  linarith [le_of_mul_le_mul_right (by linarith : 2 * μ * x ^ 2 ≤ x ^ 2 * x ^ 2)
    (sq_pos_of_pos hx_pos)]

end Witnesses

end Optimization

end
