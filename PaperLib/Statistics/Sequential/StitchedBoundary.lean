module

public import PaperLib.Statistics.Sequential.ConfidenceSequence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Polynomial Stitched Boundaries and Uncentered Empirical-Bernstein Confidence Sequences

Building on `PaperLib.Statistics.Sequential.ConfidenceSequence`, this module develops the
polynomial stitched boundary (iterated-logarithm boundary via geometric intrinsic-time slicing)
and the uncentered empirical-Bernstein exponential supermartingale kernel:

- **Polynomial stitched boundaries**: `stitchedLog v α`, `stitchedSubgaussianBoundary v α`, and
  `stitchedSubgammaBoundary B v α`, together with strict positivity (`> 3 / 10` for
  `stitchedLog` on `α ∈ (0, 1]`), monotonicity in the variance proxy `v` and scale `B`,
  antitonicity in the confidence level `α`, and the `B = 0` specialization API.
- **Exponential supermartingale and uncentered empirical-Bernstein kernel**: general one-step
  exponential test supermartingale and e-process criterion `isTestSupermartingale_exp_sub` and
  `isEProcess_exp_sub`, the scalar inequality
  `exp (u - u ^ 2 / (2 * (1 - β))) ≤ 1 + u` on `|u| ≤ β < 1`, conditional integrability and
  unit conditional expectation bounds for uncentered empirical-Bernstein increments, and
  predictable `{0, 1}`-gating (`condExp_exp_gate_le_one`).
- **Time-uniform polynomial stitched boundary crossing**: one-sided and two-sided infinite-horizon
  crossing inequalities (`measureReal_exists_ge_stitchedSubgammaBoundary_le` and
  `measureReal_exists_abs_ge_stitchedSubgammaBoundary_le`), gated uncentered empirical-Bernstein
  corollaries for bounded conditional-mean deviations, and sub-Gaussian specializations (both at
  `B = 0` and from direct conditional `c`-sub-Gaussian MGF bounds with optional predictable
  `{0, 1}`-gating).
- **Nontrivial positive and negative witnesses**: explicit witnesses on `Bool` confirming both the
  empirical-Bernstein and sub-Gaussian stitched bounds on centered Rademacher increments and the
  failure of the crossing bound without the e-process assumption.

## Main declarations

- `ProbabilityTheory.stitchedLog`, `ProbabilityTheory.stitchedSubgaussianBoundary`,
  `ProbabilityTheory.stitchedSubgammaBoundary`, and their `_def`, positivity, monotonicity,
  antitonicity, and zero-scale simplification lemmas.
- `ProbabilityTheory.isTestSupermartingale_exp_sub`, `ProbabilityTheory.isEProcess_exp_sub`,
  `ProbabilityTheory.exp_sub_sq_div_le_one_add`, `ProbabilityTheory.integrable_exp_eb_step`,
  `ProbabilityTheory.condExp_exp_eb_step_le_one`, `ProbabilityTheory.integrable_exp_gate`,
  `ProbabilityTheory.condExp_exp_gate_le_one`.
- `ProbabilityTheory.measureReal_exists_ge_stitchedSubgammaBoundary_le`,
  `ProbabilityTheory.measureReal_exists_abs_ge_stitchedSubgammaBoundary_le`,
  `ProbabilityTheory.measureReal_exists_ge_stitchedSubgammaBoundary_of_abs_le`,
  `ProbabilityTheory.measureReal_exists_abs_ge_stitchedSubgammaBoundary_of_abs_le`.
- `ProbabilityTheory.measureReal_exists_ge_stitchedSubgaussianBoundary_le`,
  `ProbabilityTheory.measureReal_exists_abs_ge_stitchedSubgaussianBoundary_le`,
  `ProbabilityTheory.measureReal_exists_ge_stitchedSubgaussianBoundary_of_condExp_gated`,
  `ProbabilityTheory.measureReal_exists_abs_ge_stitchedSubgaussianBoundary_of_condExp_gated`,
  `ProbabilityTheory.measureReal_exists_ge_stitchedSubgaussianBoundary_of_condExp`,
  `ProbabilityTheory.measureReal_exists_abs_ge_stitchedSubgaussianBoundary_of_condExp`.
- `ProbabilityTheory.exists_nontrivial_stitchedSubgaussianBoundary_witness_and_sharpness`.
-/

@[expose] public section

open Filter Function Set Topology MeasureTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### Stitched logarithmic term and polynomial stitched boundaries -/

section StitchedBoundaryDefs

/-- The iterated-logarithm threshold term in the polynomial stitched boundary:
`stitchedLog v α = log (log (2 * max v 1)) + (72 / 100) * log ((52 / 10) / α)`. -/
noncomputable def stitchedLog (v α : ℝ) : ℝ :=
  Real.log (Real.log (2 * max v 1)) + (72 / 100 : ℝ) * Real.log ((52 / 10 : ℝ) / α)

/-- Definitional expansion of `stitchedLog`. -/
lemma stitchedLog_def (v α : ℝ) :
    stitchedLog v α =
      Real.log (Real.log (2 * max v 1)) + (72 / 100 : ℝ) * Real.log ((52 / 10 : ℝ) / α) :=
  rfl

private lemma log_two_pos' : 0 < Real.log 2 :=
  Real.log_pos one_lt_two

private lemma log_two_max_ge (v : ℝ) : Real.log 2 ≤ Real.log (2 * max v 1) :=
  Real.log_le_log zero_lt_two (by linarith [le_max_right v 1])

private lemma log_log_two_max_ge (v : ℝ) :
    Real.log (Real.log 2) ≤ Real.log (Real.log (2 * max v 1)) :=
  Real.log_le_log log_two_pos' (log_two_max_ge v)

/-- For any variance proxy `v : ℝ` and confidence level `0 < α ≤ 1`,
`stitchedLog v α > 3 / 10`. -/
theorem stitchedLog_gt_three_tenths {v α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    (3 / 10 : ℝ) < stitchedLog v α := by
  have hlog2_pos : 0 < Real.log 2 := log_two_pos'
  have h1 : 1 - (Real.log 2)⁻¹ ≤ Real.log (Real.log 2) := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hlog2_pos)
    rw [Real.log_inv] at hinv
    linarith
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hinv_lt : (Real.log 2)⁻¹ < (10000000000 / 6931471803 : ℝ) := by
    rw [inv_lt_comm₀ hlog2_pos (by norm_num)]
    linarith
  have h5_le : (5 : ℝ) ≤ (52 / 10 : ℝ) / α := by
    rw [le_div_iff₀ hα]
    linarith
  have hlog52_gt : (1.6094379123 : ℝ) < Real.log ((52 / 10 : ℝ) / α) :=
    lt_of_lt_of_le Real.log_five_gt_d9 (Real.log_le_log (by norm_num) h5_le)
  have hlog_ge := log_log_two_max_ge v
  rw [stitchedLog_def]
  linarith

/-- For any `v : ℝ` and `0 < α ≤ 1`, `stitchedLog v α > 0`. -/
theorem stitchedLog_pos {v α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) : 0 < stitchedLog v α :=
  (by norm_num : (0 : ℝ) < 3 / 10).trans (stitchedLog_gt_three_tenths hα hα1)

/-- `stitchedLog` is monotone in its first argument `v`. -/
theorem stitchedLog_mono_left {v₁ v₂ α : ℝ} (hv : v₁ ≤ v₂) :
    stitchedLog v₁ α ≤ stitchedLog v₂ α := by
  simp only [stitchedLog_def, add_le_add_iff_right]
  have hpos1 : 0 < Real.log (2 * max v₁ 1) :=
    lt_of_lt_of_le log_two_pos' (log_two_max_ge v₁)
  refine Real.log_le_log hpos1 (Real.log_le_log (by linarith [le_max_right v₁ 1]) ?_)
  exact mul_le_mul_of_nonneg_left (max_le_max_right 1 hv) zero_le_two

/-- `stitchedLog` is antitone in its confidence argument `α` on `(0, ∞)`. -/
theorem stitchedLog_antitone_right {v α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂) :
    stitchedLog v α₂ ≤ stitchedLog v α₁ := by
  simp only [stitchedLog_def, add_le_add_iff_left]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact Real.log_le_log (div_pos (by norm_num) (hα₁.trans_le hα))
    (div_le_div_of_nonneg_left (by norm_num) hα₁ hα)

/-- The polynomial stitched sub-Gaussian boundary
`(17 / 10) * sqrt (max v 1 * stitchedLog v α)`. -/
noncomputable def stitchedSubgaussianBoundary (v α : ℝ) : ℝ :=
  (17 / 10 : ℝ) * Real.sqrt (max v 1 * stitchedLog v α)

/-- Definitional expansion of `stitchedSubgaussianBoundary`. -/
lemma stitchedSubgaussianBoundary_def (v α : ℝ) :
    stitchedSubgaussianBoundary v α = (17 / 10 : ℝ) * Real.sqrt (max v 1 * stitchedLog v α) :=
  rfl

/-- `stitchedSubgaussianBoundary` is everywhere nonnegative. -/
theorem stitchedSubgaussianBoundary_nonneg (v α : ℝ) :
    0 ≤ stitchedSubgaussianBoundary v α := by
  rw [stitchedSubgaussianBoundary_def]
  positivity

/-- For `0 < α ≤ 1`, `stitchedSubgaussianBoundary v α` is strictly positive. -/
theorem stitchedSubgaussianBoundary_pos {v α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    0 < stitchedSubgaussianBoundary v α := by
  rw [stitchedSubgaussianBoundary_def]
  have h1 : 0 < max v 1 := lt_of_lt_of_le zero_lt_one (le_max_right v 1)
  have h2 : 0 < stitchedLog v α := stitchedLog_pos hα hα1
  positivity

/-- `stitchedSubgaussianBoundary` is monotone in its variance-proxy argument `v`. -/
theorem stitchedSubgaussianBoundary_mono_left {v₁ v₂ α : ℝ} (hv : v₁ ≤ v₂) :
    stitchedSubgaussianBoundary v₁ α ≤ stitchedSubgaussianBoundary v₂ α := by
  simp only [stitchedSubgaussianBoundary_def]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  by_cases hlog : stitchedLog v₁ α ≤ 0
  · have hm1 : 0 ≤ max v₁ 1 := le_trans zero_le_one (le_max_right v₁ 1)
    rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hm1 hlog)]
    exact Real.sqrt_nonneg _
  · have hlog_pos : 0 < stitchedLog v₁ α := lt_of_not_ge hlog
    exact Real.sqrt_le_sqrt (mul_le_mul (max_le_max_right 1 hv) (stitchedLog_mono_left hv)
      hlog_pos.le (le_trans zero_le_one (le_max_right v₂ 1)))

/-- `stitchedSubgaussianBoundary` is antitone in its confidence argument `α` on `(0, ∞)`. -/
theorem stitchedSubgaussianBoundary_antitone_right {v α₁ α₂ : ℝ} (hα₁ : 0 < α₁)
    (hα : α₁ ≤ α₂) :
    stitchedSubgaussianBoundary v α₂ ≤ stitchedSubgaussianBoundary v α₁ := by
  simp only [stitchedSubgaussianBoundary_def]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_left (stitchedLog_antitone_right hα₁ hα)
    (le_trans zero_le_one (le_max_right v 1))

/-- The polynomial stitched sub-gamma boundary
`stitchedSubgaussianBoundary v α + (141 / 100) * B * stitchedLog v α`. -/
noncomputable def stitchedSubgammaBoundary (B v α : ℝ) : ℝ :=
  stitchedSubgaussianBoundary v α + (141 / 100 : ℝ) * B * stitchedLog v α

/-- Definitional expansion of `stitchedSubgammaBoundary`. -/
lemma stitchedSubgammaBoundary_def (B v α : ℝ) :
    stitchedSubgammaBoundary B v α =
      stitchedSubgaussianBoundary v α + (141 / 100 : ℝ) * B * stitchedLog v α :=
  rfl

/-- At zero scale parameter `B = 0`, `stitchedSubgammaBoundary` reduces to
`stitchedSubgaussianBoundary`. -/
@[simp, grind =]
lemma stitchedSubgammaBoundary_zero_left (v α : ℝ) :
    stitchedSubgammaBoundary 0 v α = stitchedSubgaussianBoundary v α := by
  simp [stitchedSubgammaBoundary]

/-- For `0 ≤ B` and `0 < α ≤ 1`, `stitchedSubgammaBoundary B v α` is nonnegative. -/
theorem stitchedSubgammaBoundary_nonneg {B v α : ℝ} (hB : 0 ≤ B) (hα : 0 < α) (hα1 : α ≤ 1) :
    0 ≤ stitchedSubgammaBoundary B v α := by
  rw [stitchedSubgammaBoundary_def]
  have h1 := stitchedSubgaussianBoundary_nonneg v α
  have h2 := (stitchedLog_pos (v := v) hα hα1).le
  positivity

/-- For `0 ≤ B` and `0 < α ≤ 1`, `stitchedSubgammaBoundary B v α` is strictly positive. -/
theorem stitchedSubgammaBoundary_pos {B v α : ℝ} (hB : 0 ≤ B) (hα : 0 < α) (hα1 : α ≤ 1) :
    0 < stitchedSubgammaBoundary B v α := by
  rw [stitchedSubgammaBoundary_def]
  have h1 := stitchedSubgaussianBoundary_pos (v := v) hα hα1
  have h2 := (stitchedLog_pos (v := v) hα hα1).le
  linarith [show 0 ≤ (141 / 100 : ℝ) * B * stitchedLog v α by positivity]

/-- For `0 ≤ B`, `stitchedSubgammaBoundary B v α` is monotone in its variance-proxy argument
`v`. -/
theorem stitchedSubgammaBoundary_mono_v {B v₁ v₂ α : ℝ} (hB : 0 ≤ B) (hv : v₁ ≤ v₂) :
    stitchedSubgammaBoundary B v₁ α ≤ stitchedSubgammaBoundary B v₂ α := by
  simp only [stitchedSubgammaBoundary_def]
  exact add_le_add (stitchedSubgaussianBoundary_mono_left hv)
    (mul_le_mul_of_nonneg_left (stitchedLog_mono_left hv) (by positivity))

/-- For `0 ≤ B`, `stitchedSubgammaBoundary B v α` is antitone in its confidence argument `α` on
`(0, ∞)`. -/
theorem stitchedSubgammaBoundary_antitone_right {B v α₁ α₂ : ℝ} (hB : 0 ≤ B) (hα₁ : 0 < α₁)
    (hα : α₁ ≤ α₂) :
    stitchedSubgammaBoundary B v α₂ ≤ stitchedSubgammaBoundary B v α₁ := by
  simp only [stitchedSubgammaBoundary_def]
  exact add_le_add (stitchedSubgaussianBoundary_antitone_right hα₁ hα)
    (mul_le_mul_of_nonneg_left (stitchedLog_antitone_right hα₁ hα) (by positivity))

/-- For `0 < α ≤ 1`, `stitchedSubgammaBoundary B v α` is monotone in its scale argument `B`. -/
theorem stitchedSubgammaBoundary_mono_B {B₁ B₂ v α : ℝ} (hB : B₁ ≤ B₂) (hα : 0 < α)
    (hα1 : α ≤ 1) :
    stitchedSubgammaBoundary B₁ v α ≤ stitchedSubgammaBoundary B₂ v α := by
  simp only [stitchedSubgammaBoundary_def, add_le_add_iff_left]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num))
    (stitchedLog_pos hα hα1).le

end StitchedBoundaryDefs

/-! ### Exponential supermartingale and uncentered empirical-Bernstein kernel -/

section UncenteredEmpiricalBernstein

section ExponentialProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}

/-- **One-step exponential test supermartingale criterion**: if `S, V : ℕ → Ω → ℝ` are strongly
`ℱ`-adapted with `S 0 = 0` and `V 0 = 0`, and each step
`exp (lam * (S (n + 1) - S n) - ψ * (V (n + 1) - V n))` is `P`-integrable with conditional
expectation at most `1` given `ℱ n`, then `fun n ω ↦ exp (lam * S n ω - ψ * V n ω)` is a test
supermartingale. -/
theorem isTestSupermartingale_exp_sub [IsProbabilityMeasure P] {S V : ℕ → Ω → ℝ} {lam ψ : ℝ}
    (hS_adp : StronglyAdapted ℱ S) (hV_adp : StronglyAdapted ℱ V)
    (hS0 : ∀ ω, S 0 ω = 0) (hV0 : ∀ ω, V 0 ω = 0)
    (hint : ∀ n, Integrable
      (fun ω ↦ Real.exp (lam * (S (n + 1) ω - S n ω) - ψ * (V (n + 1) ω - V n ω))) P)
    (hcond : ∀ n,
      P[fun ω ↦ Real.exp (lam * (S (n + 1) ω - S n ω) - ψ * (V (n + 1) ω - V n ω)) | ℱ n]
        ≤ᵐ[P] 1) :
    IsTestSupermartingale (fun n ω ↦ Real.exp (lam * S n ω - ψ * V n ω)) ℱ P := by
  let Y : ℕ → Ω → ℝ := fun n ω ↦
    Real.exp (lam * (S (n + 1) ω - S n ω) - ψ * (V (n + 1) ω - V n ω))
  have h_eq : (fun n ω ↦ Real.exp (lam * S n ω - ψ * V n ω)) = bettingWealthProcess Y 1 1 := by
    ext n ω
    induction n with
    | zero => simp [hS0 ω, hV0 ω]
    | succ n ih =>
      rw [bettingWealthProcess_succ, ← ih]
      simp only [Y, Pi.one_apply, one_mul, add_sub_cancel, ← Real.exp_add]
      congr 1; ring
  have hY_meas (n : ℕ) : StronglyMeasurable[ℱ (n + 1)] (Y n) :=
    Real.continuous_exp.comp_stronglyMeasurable
      ((((hS_adp (n + 1)).sub ((hS_adp n).mono (ℱ.mono n.le_succ))).const_mul lam).sub
        (((hV_adp (n + 1)).sub ((hV_adp n).mono (ℱ.mono n.le_succ))).const_mul ψ))
  exact h_eq ▸ isTestSupermartingale_bettingWealthProcess hY_meas hint
    (fun _ ↦ stronglyMeasurable_const)
    (fun n ↦ Eventually.of_forall fun ω ↦ by simp [Y, Real.exp_nonneg])
    (fun _ ↦ Eventually.of_forall fun _ ↦ zero_le_one) hcond

/-- Under the hypotheses of `isTestSupermartingale_exp_sub`,
`fun n ω ↦ exp (lam * S n ω - ψ * V n ω)` is an e-process. -/
theorem isEProcess_exp_sub [IsProbabilityMeasure P] {S V : ℕ → Ω → ℝ} {lam ψ : ℝ}
    (hS_adp : StronglyAdapted ℱ S) (hV_adp : StronglyAdapted ℱ V)
    (hS0 : ∀ ω, S 0 ω = 0) (hV0 : ∀ ω, V 0 ω = 0)
    (hint : ∀ n, Integrable
      (fun ω ↦ Real.exp (lam * (S (n + 1) ω - S n ω) - ψ * (V (n + 1) ω - V n ω))) P)
    (hcond : ∀ n,
      P[fun ω ↦ Real.exp (lam * (S (n + 1) ω - S n ω) - ψ * (V (n + 1) ω - V n ω)) | ℱ n]
        ≤ᵐ[P] 1) :
    IsEProcess (fun n ω ↦ Real.exp (lam * S n ω - ψ * V n ω)) ℱ P :=
  (isTestSupermartingale_exp_sub hS_adp hV_adp hS0 hV0 hint hcond).isEProcess

end ExponentialProcess

/-- **Uncentered sub-gamma scalar exponential bound**: if `0 ≤ β < 1` and `|u| ≤ β`, then
`exp (u - u ^ 2 / (2 * (1 - β))) ≤ 1 + u`. -/
theorem exp_sub_sq_div_le_one_add {u β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hu : |u| ≤ β) :
    Real.exp (u - u ^ 2 / (2 * (1 - β))) ≤ 1 + u := by
  have hub : -β ≤ u ∧ u ≤ β := abs_le.mp hu
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have h1u_pos : 0 < 1 + u := by linarith
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (x - x ^ 2 / (2 * (1 - β)))
  let g' : ℝ → ℝ := fun x ↦ (1 + x)⁻¹ - (1 - x / (1 - β))
  have hg_deriv : ∀ x ∈ Set.Icc (-β) β, HasDerivAt g (g' x) x := fun x hx ↦ by
    have h1x_pos : 0 < 1 + x := by linarith [hx.1]
    have hlog : HasDerivAt (fun t ↦ Real.log (1 + t)) ((1 + x)⁻¹ * 1) x :=
      (Real.hasDerivAt_log h1x_pos.ne').comp x ((hasDerivAt_id x).const_add 1)
    have hquad : HasDerivAt (fun t ↦ t - t ^ 2 / (2 * (1 - β)))
        (1 - (2 * x) / (2 * (1 - β))) x :=
      (hasDerivAt_id x).sub (((hasDerivAt_pow 2 x).div_const (2 * (1 - β))).congr_deriv (by
        simp only [Nat.cast_ofNat]; ring))
    refine (hlog.sub hquad).congr_deriv ?_
    simp only [g', mul_one]
    have h2 : (2 * x) / (2 * (1 - β)) = x / (1 - β) := by field_simp
    rw [h2]
  have hg'_eq : ∀ x, 1 + x ≠ 0 → g' x = x * (x + β) / ((1 - β) * (1 + x)) := fun x hx ↦ by
    dsimp only [g']; field_simp [hx, h1β.ne']; ring
  have hg_nonneg : 0 ≤ g u := by
    have hg0 : g 0 = 0 := by simp [g]
    rw [← hg0]
    rcases le_total u 0 with hu0 | hu0
    · have hanti : AntitoneOn g (Set.Icc (-β) 0) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g') (convex_Icc (-β) 0)
          (fun x hx ↦ (hg_deriv x ⟨hx.1, hx.2.trans hβ₀⟩).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hg_deriv x ⟨(interior_subset hx).1,
            (interior_subset hx).2.trans hβ₀⟩).hasDerivWithinAt)
          fun x hx ↦ ?_
        have hx' := interior_subset hx
        have h1x_pos : 0 < 1 + x := by linarith [hx'.1]
        rw [hg'_eq x h1x_pos.ne']
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hx'.2 (by linarith [hx'.1])) (mul_pos h1β h1x_pos).le
      exact hanti ⟨hub.1, hu0⟩ ⟨neg_nonpos.mpr hβ₀, le_rfl⟩ hu0
    · have hmono : MonotoneOn g (Set.Icc 0 β) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Icc 0 β)
          (fun x hx ↦ (hg_deriv x
            ⟨(neg_nonpos.mpr hβ₀).trans hx.1, hx.2⟩).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hg_deriv x ⟨(neg_nonpos.mpr hβ₀).trans (interior_subset hx).1,
            (interior_subset hx).2⟩).hasDerivWithinAt)
          fun x hx ↦ ?_
        have hx' := interior_subset hx
        have h1x_pos : 0 < 1 + x := by linarith [hx'.1]
        rw [hg'_eq x h1x_pos.ne']
        exact div_nonneg (mul_nonneg hx'.1 (by linarith [hx'.1])) (mul_pos h1β h1x_pos).le
      exact hmono ⟨le_rfl, hβ₀⟩ ⟨hu0, hub.2⟩ hu0
  have hlog_le : u - u ^ 2 / (2 * (1 - β)) ≤ Real.log (1 + u) := by
    dsimp only [g] at hg_nonneg; linarith
  exact (Real.exp_le_exp.mpr hlog_le).trans_eq (Real.exp_log h1u_pos)

section ConditionalEB

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma integrable_of_ae_abs_le [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {f : Ω → ℝ} {C : ℝ} (hf : StronglyMeasurable[m] f) (hbd : ∀ᵐ ω ∂P, |f ω| ≤ C) :
    Integrable f P := by
  refine (integrable_const C).mono' (hf.mono hm).aestronglyMeasurable ?_
  filter_upwards [hbd] with ω hω
  simpa only [Real.norm_eq_abs] using hω

private lemma ae_abs_le_of_condExp_eq [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {R μ_cond : Ω → ℝ} {B : ℝ} (hR_int : Integrable R P) (hR_bd : ∀ᵐ ω ∂P, |R ω| ≤ B)
    (hμ_eq : P[R | m] =ᵐ[P] μ_cond) :
    ∀ᵐ ω ∂P, |μ_cond ω| ≤ B := by
  have hle : P[R | m] ≤ᵐ[P] fun _ ↦ B := by
    refine (condExp_mono hR_int (integrable_const B) ?_).trans_eq ?_
    · filter_upwards [hR_bd] with ω hω using (abs_le.mp hω).2
    · exact EventuallyEq.of_eq (condExp_const hm B)
  have hge : (fun _ ↦ -B) ≤ᵐ[P] P[R | m] := by
    refine EventuallyEq.trans_le ?_ (condExp_mono (integrable_const (-B)) hR_int ?_)
    · exact EventuallyEq.of_eq (condExp_const hm (-B)).symm
    · filter_upwards [hR_bd] with ω hω using (abs_le.mp hω).1
  filter_upwards [hμ_eq, hle, hge] with ω h1 h2 h3
  exact abs_le.mpr ⟨h1 ▸ h3, h1 ▸ h2⟩

/-- **Integrability of the uncentered empirical-Bernstein exponential increment**. -/
theorem integrable_exp_eb_step [IsFiniteMeasure P] {m m_next : MeasurableSpace Ω}
    (hm : m ≤ mΩ) (hm_next : m_next ≤ mΩ) {R μ_cond : Ω → ℝ} {B lam : ℝ}
    (hlam : 0 ≤ lam) (hBlam : B * lam < 1)
    (hR_meas : StronglyMeasurable[m_next] R) (hR_bd : ∀ᵐ ω ∂P, |R ω| ≤ B)
    (hμ_meas : StronglyMeasurable[m] μ_cond) (hμ_eq : P[R | m] =ᵐ[P] μ_cond) :
    Integrable (fun ω ↦ Real.exp (lam * (R ω - μ_cond ω) -
      (lam ^ 2 / (2 * (1 - B * lam))) * R ω ^ 2)) P := by
  have hR_int : Integrable R P := integrable_of_ae_abs_le hm_next hR_meas hR_bd
  have hμ_bd : ∀ᵐ ω ∂P, |μ_cond ω| ≤ B := ae_abs_le_of_condExp_eq hm hR_int hR_bd hμ_eq
  let ψ : ℝ := lam ^ 2 / (2 * (1 - B * lam))
  have hψ_nn : 0 ≤ ψ := div_nonneg (sq_nonneg lam) (mul_nonneg zero_le_two (sub_pos.mpr hBlam).le)
  have hf_meas : StronglyMeasurable[mΩ]
      (fun ω ↦ Real.exp (lam * (R ω - μ_cond ω) - ψ * R ω ^ 2)) :=
    Real.continuous_exp.comp_stronglyMeasurable
      ((((hR_meas.mono hm_next).sub (hμ_meas.mono hm)).const_mul lam).sub
        (((hR_meas.mono hm_next).pow 2).const_mul ψ))
  refine (integrable_const (Real.exp (lam * (2 * B)))).mono' hf_meas.aestronglyMeasurable ?_
  filter_upwards [hR_bd, hμ_bd] with ω hRω hμω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have h1 : lam * (R ω - μ_cond ω) ≤ lam * (2 * B) :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hRω).2, (abs_le.mp hμω).1]) hlam
  linarith [mul_nonneg hψ_nn (sq_nonneg (R ω))]

/-- **Conditional expectation bound for the uncentered empirical-Bernstein kernel**:
if `|R| ≤ B` a.e., `P[R | m] =ᵐ[P] μ_cond`, `0 ≤ B`, `0 ≤ lam`, and `B * lam < 1`, then
`P[fun ω ↦ exp (lam * (R ω - μ_cond ω) - (lam ^ 2 / (2 * (1 - B * lam))) * R ω ^ 2) | m]` is
at most `1` almost surely. -/
theorem condExp_exp_eb_step_le_one [IsFiniteMeasure P] {m m_next : MeasurableSpace Ω}
    (hm : m ≤ mΩ) (hm_next : m_next ≤ mΩ) {R μ_cond : Ω → ℝ} {B lam : ℝ}
    (hB : 0 ≤ B) (hlam : 0 ≤ lam) (hBlam : B * lam < 1)
    (hR_meas : StronglyMeasurable[m_next] R) (hR_bd : ∀ᵐ ω ∂P, |R ω| ≤ B)
    (hμ_meas : StronglyMeasurable[m] μ_cond) (hμ_eq : P[R | m] =ᵐ[P] μ_cond) :
    P[fun ω ↦ Real.exp (lam * (R ω - μ_cond ω) -
      (lam ^ 2 / (2 * (1 - B * lam))) * R ω ^ 2) | m] ≤ᵐ[P] 1 := by
  have hR_int : Integrable R P := integrable_of_ae_abs_le hm_next hR_meas hR_bd
  have hμ_bd : ∀ᵐ ω ∂P, |μ_cond ω| ≤ B := ae_abs_le_of_condExp_eq hm hR_int hR_bd hμ_eq
  have hlhs_int := integrable_exp_eb_step hm hm_next hlam hBlam hR_meas hR_bd hμ_meas hμ_eq
  let g : Ω → ℝ := fun ω ↦ Real.exp (-lam * μ_cond ω)
  let h : Ω → ℝ := fun ω ↦ 1 + lam * R ω
  have hg_meas : StronglyMeasurable[m] g :=
    Real.continuous_exp.comp_stronglyMeasurable (hμ_meas.const_mul (-lam))
  have hh_int : Integrable h P := (integrable_const 1).add (hR_int.const_mul lam)
  have hgh_int : Integrable (fun ω ↦ g ω * h ω) P := by
    refine (integrable_const (Real.exp (lam * B) * (1 + lam * B))).mono'
      ((hg_meas.mono hm).aestronglyMeasurable.mul hh_int.aestronglyMeasurable) ?_
    filter_upwards [hR_bd, hμ_bd] with ω hRω hμω
    simp only [Real.norm_eq_abs, abs_mul, g, h, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (Real.exp_pos _).le
    · rw [Real.exp_le_exp]; nlinarith [(abs_le.mp hμω).1]
    · exact (abs_add_le 1 (lam * R ω)).trans (by rw [abs_one, abs_mul, abs_of_nonneg hlam]; gcongr)
  have hpt : (fun ω ↦ Real.exp (lam * (R ω - μ_cond ω) -
      (lam ^ 2 / (2 * (1 - B * lam))) * R ω ^ 2)) ≤ᵐ[P] (fun ω ↦ g ω * h ω) := by
    filter_upwards [hR_bd] with ω hRω
    have hscalar := exp_sub_sq_div_le_one_add (mul_nonneg hB hlam) hBlam (u := lam * R ω) (by
      rw [abs_mul, abs_of_nonneg hlam, mul_comm lam]
      exact mul_le_mul_of_nonneg_right hRω hlam)
    have hexp_eq : Real.exp (lam * (R ω - μ_cond ω) -
        (lam ^ 2 / (2 * (1 - B * lam))) * R ω ^ 2) =
        g ω * Real.exp (lam * R ω - (lam * R ω) ^ 2 / (2 * (1 - B * lam))) := by
      simp only [g, ← Real.exp_add]; congr 1; ring
    rw [hexp_eq]
    exact mul_le_mul_of_nonneg_left hscalar (Real.exp_pos _).le
  have hcond_le := condExp_mono (m := m) hlhs_int hgh_int hpt
  have hpull : P[fun ω ↦ g ω * h ω | m] =ᵐ[P] fun ω ↦ g ω * P[h | m] ω :=
    condExp_mul_of_stronglyMeasurable_left hg_meas hgh_int hh_int
  have hcond_h : P[h | m] =ᵐ[P] fun ω ↦ 1 + lam * μ_cond ω := by
    have h1 := condExp_add (integrable_const (1 : ℝ)) (hR_int.const_mul lam) m
    have h2 := condExp_smul (μ := P) (m₀ := mΩ) lam R m
    filter_upwards [h1, h2, hμ_eq] with ω h1ω h2ω hμω
    change P[(fun x ↦ (1 : ℝ)) + fun x ↦ lam * R x | m] ω = 1 + lam * μ_cond ω
    rw [h1ω, Pi.add_apply, condExp_const hm 1]
    change (1 : ℝ) + P[lam • R | m] ω = 1 + lam * μ_cond ω
    rw [h2ω, Pi.smul_apply, smul_eq_mul, hμω]
  filter_upwards [hcond_le, hpull, hcond_h] with ω h1ω h2ω h3ω
  refine h1ω.trans ?_
  rw [h2ω, h3ω]
  change g ω * (1 + lam * μ_cond ω) ≤ 1
  have hle_exp : 1 + lam * μ_cond ω ≤ Real.exp (lam * μ_cond ω) := by
    linarith [Real.add_one_le_exp (lam * μ_cond ω)]
  calc g ω * (1 + lam * μ_cond ω)
      ≤ Real.exp (-lam * μ_cond ω) * Real.exp (lam * μ_cond ω) :=
        mul_le_mul_of_nonneg_left hle_exp (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]

/-- Negative-sign counterpart of `integrable_exp_eb_step` with the same uncentered quadratic
term `R ^ 2`. -/
theorem integrable_exp_eb_step_neg [IsFiniteMeasure P] {m m_next : MeasurableSpace Ω}
    (hm : m ≤ mΩ) (hm_next : m_next ≤ mΩ) {R μ_cond : Ω → ℝ} {B lam : ℝ}
    (hlam : 0 ≤ lam) (hBlam : B * lam < 1)
    (hR_meas : StronglyMeasurable[m_next] R) (hR_bd : ∀ᵐ ω ∂P, |R ω| ≤ B)
    (hμ_meas : StronglyMeasurable[m] μ_cond) (hμ_eq : P[R | m] =ᵐ[P] μ_cond) :
    Integrable (fun ω ↦ Real.exp (lam * (-(R ω - μ_cond ω)) -
      (lam ^ 2 / (2 * (1 - B * lam))) * R ω ^ 2)) P := by
  have h := integrable_exp_eb_step hm hm_next hlam hBlam hR_meas.neg
    (by filter_upwards [hR_bd] with ω hω; simpa [abs_neg] using hω)
    hμ_meas.neg (by filter_upwards [condExp_neg R m, hμ_eq] with ω h1 h2; simpa [h1] using h2)
  refine h.congr (Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.neg_apply]; congr 1; ring

/-- Negative-sign counterpart of `condExp_exp_eb_step_le_one` with the same uncentered quadratic
term `R ^ 2`. -/
theorem condExp_exp_eb_step_neg_le_one [IsFiniteMeasure P] {m m_next : MeasurableSpace Ω}
    (hm : m ≤ mΩ) (hm_next : m_next ≤ mΩ) {R μ_cond : Ω → ℝ} {B lam : ℝ}
    (hB : 0 ≤ B) (hlam : 0 ≤ lam) (hBlam : B * lam < 1)
    (hR_meas : StronglyMeasurable[m_next] R) (hR_bd : ∀ᵐ ω ∂P, |R ω| ≤ B)
    (hμ_meas : StronglyMeasurable[m] μ_cond) (hμ_eq : P[R | m] =ᵐ[P] μ_cond) :
    P[fun ω ↦ Real.exp (lam * (-(R ω - μ_cond ω)) -
      (lam ^ 2 / (2 * (1 - B * lam))) * R ω ^ 2) | m] ≤ᵐ[P] 1 := by
  have h := condExp_exp_eb_step_le_one hm hm_next hB hlam hBlam hR_meas.neg
    (by filter_upwards [hR_bd] with ω hω; simpa [abs_neg] using hω)
    hμ_meas.neg (by filter_upwards [condExp_neg R m, hμ_eq] with ω h1 h2; simpa [h1] using h2)
  have heq : (fun ω ↦ Real.exp (lam * (-R ω - -μ_cond ω) -
      (lam ^ 2 / (2 * (1 - B * lam))) * (-R ω) ^ 2)) =
      fun ω ↦ Real.exp (lam * (-(R ω - μ_cond ω)) -
        (lam ^ 2 / (2 * (1 - B * lam))) * R ω ^ 2) := by
    ext ω; congr 1; ring
  exact (condExp_congr_ae (EventuallyEq.of_eq heq)).symm.trans_le h

private lemma ae_exp_gate_eq {I X V : Ω → ℝ} (hI_bool : ∀ᵐ ω ∂P, I ω = 0 ∨ I ω = 1) :
    (fun ω ↦ Real.exp (I ω * X ω - I ω * V ω)) =ᵐ[P]
      fun ω ↦ (1 - I ω) + I ω * Real.exp (X ω - V ω) := by
  filter_upwards [hI_bool] with ω hω
  rcases hω with h0 | h1
  · simp [h0]
  · simp [h1]

/-- **Integrability under predictable `{0, 1}`-gating**: if `I` is `m`-measurable with values in
`{0, 1}` a.e. and `exp (X - V)` is `P`-integrable, then `exp (I * X - I * V)` is
`P`-integrable. -/
theorem integrable_exp_gate [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {I X V : Ω → ℝ} (hI_meas : StronglyMeasurable[m] I)
    (hI_bool : ∀ᵐ ω ∂P, I ω = 0 ∨ I ω = 1)
    (hE_int : Integrable (fun ω ↦ Real.exp (X ω - V ω)) P) :
    Integrable (fun ω ↦ Real.exp (I ω * X ω - I ω * V ω)) P := by
  have h1I_meas : StronglyMeasurable[mΩ] (fun ω ↦ 1 - I ω) :=
    (stronglyMeasurable_const.sub hI_meas).mono hm
  have hG_int : Integrable (fun ω ↦ (1 - I ω) + I ω * Real.exp (X ω - V ω)) P := by
    refine ((integrable_const (1 : ℝ)).add hE_int).mono'
      (h1I_meas.aestronglyMeasurable.add
        ((hI_meas.mono hm).aestronglyMeasurable.mul hE_int.aestronglyMeasurable)) ?_
    filter_upwards [hI_bool] with ω hω
    rcases hω with h0 | h1
    · simp only [Pi.add_apply, h0, sub_zero, zero_mul, add_zero, Real.norm_eq_abs, abs_one]
      linarith [Real.exp_pos (X ω - V ω)]
    · simp only [Pi.add_apply, h1, sub_self, one_mul, zero_add, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      linarith
  exact hG_int.congr (ae_exp_gate_eq hI_bool).symm

/-- **Conditional expectation under predictable `{0, 1}`-gating**: if `I` is `m`-measurable with
`I ∈ {0, 1}` a.e., `exp (X - V)` is integrable, and `P[exp (X - V) | m] ≤ᵐ[P] 1`, then
`P[exp (I * X - I * V) | m] ≤ᵐ[P] 1`. -/
theorem condExp_exp_gate_le_one [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {I X V : Ω → ℝ} (hI_meas : StronglyMeasurable[m] I)
    (hI_bool : ∀ᵐ ω ∂P, I ω = 0 ∨ I ω = 1)
    (hE_int : Integrable (fun ω ↦ Real.exp (X ω - V ω)) P)
    (hE_cond : P[fun ω ↦ Real.exp (X ω - V ω) | m] ≤ᵐ[P] 1) :
    P[fun ω ↦ Real.exp (I ω * X ω - I ω * V ω) | m] ≤ᵐ[P] 1 := by
  let E : Ω → ℝ := fun ω ↦ Real.exp (X ω - V ω)
  have h1I_meas : StronglyMeasurable[m] (fun ω ↦ 1 - I ω) := stronglyMeasurable_const.sub hI_meas
  have h1I_int : Integrable (fun ω ↦ 1 - I ω) P := by
    refine (integrable_const (1 : ℝ)).mono' (h1I_meas.mono hm).aestronglyMeasurable ?_
    filter_upwards [hI_bool] with ω hω
    rcases hω with h0 | h1
    · simp [h0]
    · simp [h1]
  have hIE_int : Integrable (fun ω ↦ I ω * E ω) P := by
    refine hE_int.mono' ((hI_meas.mono hm).aestronglyMeasurable.mul hE_int.aestronglyMeasurable) ?_
    filter_upwards [hI_bool] with ω hω
    rcases hω with h0 | h1
    · simp [h0, (Real.exp_pos _).le]
    · simp [h1, E, abs_of_pos (Real.exp_pos _)]
  have hcongr := condExp_congr_ae (m := m) (ae_exp_gate_eq (X := X) (V := V) hI_bool)
  have hadd := condExp_add h1I_int hIE_int m
  have h1I_cond := condExp_of_stronglyMeasurable hm h1I_meas h1I_int
  have hIE_cond := condExp_mul_of_stronglyMeasurable_left hI_meas hIE_int hE_int
  filter_upwards [hcongr, hadd, hIE_cond, hE_cond, hI_bool] with ω h1ω h2ω h3ω h4ω hIω
  rw [h1ω]
  change P[(fun x ↦ 1 - I x) + (fun x ↦ I x * E x) | m] ω ≤ 1
  rw [h2ω, Pi.add_apply, h1I_cond]
  change (1 - I ω) + P[I * E | m] ω ≤ 1
  rw [h3ω]
  rcases hIω with h0 | h1
  · simp [h0]
  · simp only [h1, sub_self, zero_add, Pi.mul_apply, one_mul]; exact h4ω

end ConditionalEB

end UncenteredEmpiricalBernstein

/-! ### Polynomial stitched boundary crossing inequalities -/

section StitchedBoundaryCrossing

private lemma rpow_neg_seven_fifths_le_telescoping {l : ℕ} (hl : 1 ≤ l) :
    ((l : ℝ) + 1) ^ (-(7 / 5 : ℝ)) ≤
      (5 / 2 : ℝ) * ((l : ℝ) ^ (-(2 / 5 : ℝ)) - ((l : ℝ) + 1) ^ (-(2 / 5 : ℝ))) := by
  let f : ℝ → ℝ := fun x ↦ -(5 / 2 : ℝ) * x ^ (-(2 / 5 : ℝ))
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hderiv : ∀ x ∈ Set.Icc (l : ℝ) ((l : ℝ) + 1),
      HasDerivAt f (x ^ (-(7 / 5 : ℝ))) x := fun x hx ↦ by
    have hx_pos : 0 < x := hl_pos.trans_le hx.1
    have hr := (Real.hasDerivAt_rpow_const (p := -(2 / 5 : ℝ)) (Or.inl hx_pos.ne')).const_mul
      (-(5 / 2 : ℝ))
    refine hr.congr_deriv ?_
    rw [show (-(2 / 5 : ℝ) - 1) = -(7 / 5 : ℝ) by norm_num]
    ring
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f (fun x ↦ x ^ (-(7 / 5 : ℝ)))
    (by linarith) (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hderiv x (Set.Ioo_subset_Icc_self hx))
  have hle : ((l : ℝ) + 1) ^ (-(7 / 5 : ℝ)) ≤ c ^ (-(7 / 5 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (hl_pos.trans hc_mem.1) hc_mem.2.le (by norm_num)
  refine hle.trans_eq ?_
  rw [hc_eq]
  dsimp only [f]
  field_simp
  ring

private lemma rpow_neg_div_five_le_rat {a q : ℝ} {p : ℕ} (ha : 0 < a) (hq : 0 < q)
    (hpow : 1 ≤ a ^ p * q ^ 5) :
    a ^ (-((p : ℝ) / 5)) ≤ q := by
  have hinv5 : (q⁻¹) ^ 5 ≤ (a ^ ((p : ℝ) / 5)) ^ 5 := by
    have hrpow : (a ^ ((p : ℝ) / 5)) ^ (5 : ℕ) = a ^ p := by
      rw [← Real.rpow_natCast (a ^ ((p : ℝ) / 5)) 5, ← Real.rpow_mul ha.le,
        show ((p : ℝ) / 5) * (5 : ℕ) = (p : ℝ) by norm_num, Real.rpow_natCast]
    rw [hrpow, inv_pow, inv_le_iff_one_le_mul₀ (pow_pos hq 5)]
    linarith [hpow]
  rw [Real.rpow_neg ha.le]
  exact inv_le_of_inv_le₀ hq (le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg ha.le _) hinv5)

private lemma log_two_rpow_neg_seven_fifths_le :
    (Real.log 2) ^ (-(7 / 5 : ℝ)) ≤ (1671 / 1000 : ℝ) :=
  (Real.rpow_le_rpow_of_nonpos (by norm_num) Real.log_two_gt_d9.le (by norm_num)).trans
    (rpow_neg_div_five_le_rat (p := 7) (by norm_num) (by norm_num) (by norm_num))

private lemma two_rpow_neg_seven_fifths_le : (2 : ℝ) ^ (-(7 / 5 : ℝ)) ≤ 379 / 1000 :=
  rpow_neg_div_five_le_rat (p := 7) (by norm_num) (by norm_num) (by norm_num)

private lemma three_rpow_neg_seven_fifths_le : (3 : ℝ) ^ (-(7 / 5 : ℝ)) ≤ 215 / 1000 :=
  rpow_neg_div_five_le_rat (p := 7) (by norm_num) (by norm_num) (by norm_num)

private lemma four_rpow_neg_seven_fifths_le : (4 : ℝ) ^ (-(7 / 5 : ℝ)) ≤ (379 / 1000 : ℝ) ^ 2 := by
  have h4 : (4 : ℝ) ^ (-(7 / 5 : ℝ)) = ((2 : ℝ) ^ (-(7 / 5 : ℝ))) ^ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-(7 / 5 : ℝ))) 2,
      ← Real.rpow_mul (by norm_num)]
    ring_nf
  rw [h4]
  exact pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) two_rpow_neg_seven_fifths_le 2

private lemma five_rpow_neg_seven_fifths_le : (5 : ℝ) ^ (-(7 / 5 : ℝ)) ≤ 106 / 1000 :=
  rpow_neg_div_five_le_rat (p := 7) (by norm_num) (by norm_num) (by norm_num)

private lemma six_rpow_neg_seven_fifths_le : (6 : ℝ) ^ (-(7 / 5 : ℝ)) ≤ 82 / 1000 :=
  rpow_neg_div_five_le_rat (p := 7) (by norm_num) (by norm_num) (by norm_num)

private lemma six_rpow_neg_two_fifths_le : (6 : ℝ) ^ (-(2 / 5 : ℝ)) ≤ 489 / 1000 :=
  rpow_neg_div_five_le_rat (p := 2) (by norm_num) (by norm_num) (by norm_num)

private noncomputable def stitchedSliceC : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ)

private noncomputable def stitchedSliceK : ℝ := stitchedSliceC + stitchedSliceC⁻¹

private noncomputable def stitchedSliceEExact : ℝ :=
  2 * (17 / 10 : ℝ) ^ 2 / stitchedSliceK ^ 2

private lemma stitchedSliceC_pos : 0 < stitchedSliceC :=
  Real.rpow_pos_of_pos zero_lt_two _

private lemma stitchedSliceC_sq : stitchedSliceC ^ 2 = Real.sqrt 2 := by
  dsimp only [stitchedSliceC]
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul zero_le_two,
    show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]

private lemma stitchedSliceK_pos : 0 < stitchedSliceK :=
  add_pos stitchedSliceC_pos (inv_pos.mpr stitchedSliceC_pos)

private lemma stitchedSliceK_sq : stitchedSliceK ^ 2 = 2 + (3 / 2 : ℝ) * Real.sqrt 2 := by
  have hsqrt_inv : (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) * Real.sqrt 2 := by
    rw [inv_eq_one_div, div_eq_iff (Real.sqrt_ne_zero'.mpr zero_lt_two)]
    nlinarith [Real.sq_sqrt zero_le_two]
  calc stitchedSliceK ^ 2
      = stitchedSliceC ^ 2 + 2 * (stitchedSliceC * stitchedSliceC⁻¹) + (stitchedSliceC ^ 2)⁻¹ := by
          dsimp only [stitchedSliceK]; ring
    _ = Real.sqrt 2 + 2 * 1 + (Real.sqrt 2)⁻¹ := by
          rw [stitchedSliceC_sq, mul_inv_cancel₀ stitchedSliceC_pos.ne']
    _ = 2 + (3 / 2 : ℝ) * Real.sqrt 2 := by rw [hsqrt_inv]; ring

private lemma stitchedSliceEExact_ge : (7 / 5 : ℝ) ≤ stitchedSliceEExact := by
  have hsq : Real.sqrt 2 ≤ 149 / 105 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  dsimp only [stitchedSliceEExact]
  rw [le_div_iff₀ (pow_pos stitchedSliceK_pos 2), stitchedSliceK_sq]
  linarith

private lemma stitchedSliceEExact_le : stitchedSliceEExact ≤ (141 / 100 : ℝ) := by
  have hsq : (592 / 423 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) zero_le_two]; norm_num
  dsimp only [stitchedSliceEExact]
  rw [div_le_iff₀ (pow_pos stitchedSliceK_pos 2), stitchedSliceK_sq]
  linarith

private noncomputable def stitchedSliceL (α : ℝ) (l : ℕ) : ℝ :=
  Real.log (((l : ℝ) + 1) * Real.log 2) + (72 / 100 : ℝ) * Real.log ((52 / 10 : ℝ) / α)

private lemma stitchedSliceL_gt_three_tenths {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (l : ℕ) :
    (3 / 10 : ℝ) < stitchedSliceL α l := by
  have h1 : stitchedLog 1 α ≤ stitchedSliceL α l := by
    simp only [stitchedLog_def, stitchedSliceL, add_le_add_iff_right]
    rw [show (2 : ℝ) * max (1 : ℝ) 1 = 2 by norm_num]
    refine Real.log_le_log log_two_pos' ?_
    nlinarith [log_two_pos', show (1 : ℝ) ≤ (l : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) l]]
  exact (stitchedLog_gt_three_tenths hα hα1).trans_le h1

private lemma stitchedSliceL_le_stitchedLog {v α : ℝ} {l : ℕ} (hlv : (2 : ℝ) ^ l ≤ max v 1) :
    stitchedSliceL α l ≤ stitchedLog v α := by
  simp only [stitchedSliceL, stitchedLog_def, add_le_add_iff_right]
  refine Real.log_le_log (mul_pos (by positivity) log_two_pos') ?_
  have hpow_le : (2 : ℝ) ^ (l + 1) ≤ 2 * max v 1 := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hlv zero_le_two
  have hlog := Real.log_le_log (pow_pos zero_lt_two (l + 1)) hpow_le
  rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog

private lemma stitchedSlice_sum_exp_le {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (N : ℕ) :
    ∑ l ∈ Finset.range N, Real.exp (-(stitchedSliceEExact * stitchedSliceL α l)) ≤ α := by
  let u0 : ℝ := 1671 / 1000
  let u2 : ℝ := 379 / 1000
  let u3 : ℝ := 215 / 1000
  let u5 : ℝ := 106 / 1000
  let u6 : ℝ := 82 / 1000
  let ut : ℝ := 489 / 1000
  let D : ℝ := (52 / 10 : ℝ) * (1 + (1 / 125 : ℝ) * (1.6094379123 : ℝ))
  have hD_pos : 0 < D := by norm_num [D]
  have hterm : ∀ l : ℕ, Real.exp (-(stitchedSliceEExact * stitchedSliceL α l)) ≤
      (α / D) * u0 * ((l : ℝ) + 1) ^ (-(7 / 5 : ℝ)) := fun l ↦ by
    have hL_pos : 0 < stitchedSliceL α l :=
      (by norm_num : (0 : ℝ) < 3 / 10).trans (stitchedSliceL_gt_three_tenths hα hα1 l)
    have hE_le : Real.exp (-(stitchedSliceEExact * stitchedSliceL α l)) ≤
        Real.exp (-(7 / 5 : ℝ) * stitchedSliceL α l) :=
      Real.exp_le_exp.mpr (by nlinarith [stitchedSliceEExact_ge])
    have hdecomp : Real.exp (-(7 / 5 : ℝ) * stitchedSliceL α l) =
        ((l : ℝ) + 1) ^ (-(7 / 5 : ℝ)) * (Real.log 2) ^ (-(7 / 5 : ℝ)) *
          Real.exp (-(504 / 500 : ℝ) * Real.log ((52 / 10 : ℝ) / α)) := by
      have hl_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
      have hlog2 := log_two_pos'
      dsimp only [stitchedSliceL]
      rw [show -(7 / 5 : ℝ) * (Real.log (((l : ℝ) + 1) * Real.log 2) +
          (72 / 100 : ℝ) * Real.log ((52 / 10 : ℝ) / α)) =
          Real.log (((l : ℝ) + 1) * Real.log 2) * -(7 / 5 : ℝ) +
            -(504 / 500 : ℝ) * Real.log ((52 / 10 : ℝ) / α) by ring,
        Real.exp_add, ← Real.rpow_def_of_pos (mul_pos hl_pos hlog2),
        Real.mul_rpow hl_pos.le hlog2.le]
    have hα_factor : Real.exp (-(504 / 500 : ℝ) * Real.log ((52 / 10 : ℝ) / α)) ≤ α / D := by
      rw [Real.log_div (by norm_num) hα.ne',
        show -(504 / 500 : ℝ) * (Real.log (52 / 10 : ℝ) - Real.log α) =
          (504 / 500 : ℝ) * Real.log α - (504 / 500 : ℝ) * Real.log (52 / 10 : ℝ) by ring,
        Real.exp_sub]
      have hnum : Real.exp ((504 / 500 : ℝ) * Real.log α) ≤ α := by
        have hlogα_nonpos : Real.log α ≤ 0 := Real.log_nonpos hα.le hα1
        calc Real.exp ((504 / 500 : ℝ) * Real.log α)
            ≤ Real.exp (1 * Real.log α) := Real.exp_le_exp.mpr (by nlinarith)
          _ = α := by rw [one_mul, Real.exp_log hα]
      have hden : D ≤ Real.exp ((504 / 500 : ℝ) * Real.log (52 / 10 : ℝ)) := by
        have hlog52 : (1.6094379123 : ℝ) ≤ Real.log (52 / 10 : ℝ) :=
          Real.log_five_gt_d9.le.trans (Real.log_le_log (by norm_num) (by norm_num))
        rw [show (504 / 500 : ℝ) * Real.log (52 / 10 : ℝ) =
            Real.log (52 / 10 : ℝ) + (1 / 125 : ℝ) * Real.log (52 / 10 : ℝ) by ring,
          Real.exp_add, Real.exp_log (by norm_num)]
        have hexp_ge := Real.add_one_le_exp ((1 / 125 : ℝ) * Real.log (52 / 10 : ℝ))
        dsimp only [D]; nlinarith
      exact div_le_div₀ hα.le hnum hD_pos hden
    refine hE_le.trans ?_
    rw [hdecomp]
    have hl_pow_nn : 0 ≤ ((l : ℝ) + 1) ^ (-(7 / 5 : ℝ)) := Real.rpow_nonneg (by positivity) _
    calc ((l : ℝ) + 1) ^ (-(7 / 5 : ℝ)) * (Real.log 2) ^ (-(7 / 5 : ℝ)) *
          Real.exp (-(504 / 500 : ℝ) * Real.log ((52 / 10 : ℝ) / α))
        ≤ ((l : ℝ) + 1) ^ (-(7 / 5 : ℝ)) * u0 * (α / D) :=
          mul_le_mul (mul_le_mul_of_nonneg_left log_two_rpow_neg_seven_fifths_le hl_pow_nn)
            hα_factor (Real.exp_pos _).le (mul_nonneg hl_pow_nn (by norm_num [u0]))
      _ = (α / D) * u0 * ((l : ℝ) + 1) ^ (-(7 / 5 : ℝ)) := by ring
  let M : ℕ := max N 6
  have hM6 : 6 ≤ M := le_max_right N 6
  have hsum_range : ∑ l ∈ Finset.range N, Real.exp (-(stitchedSliceEExact * stitchedSliceL α l)) ≤
      (α / D) * u0 * ∑ l ∈ Finset.range M, ((l : ℝ) + 1) ^ (-(7 / 5 : ℝ)) := by
    calc ∑ l ∈ Finset.range N, Real.exp (-(stitchedSliceEExact * stitchedSliceL α l))
        ≤ ∑ l ∈ Finset.range N, (α / D) * u0 * ((l : ℝ) + 1) ^ (-(7 / 5 : ℝ)) :=
          Finset.sum_le_sum fun l _ ↦ hterm l
      _ ≤ ∑ l ∈ Finset.range M, (α / D) * u0 * ((l : ℝ) + 1) ^ (-(7 / 5 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left N 6))
            fun l _ _ ↦ by positivity
      _ = (α / D) * u0 * ∑ l ∈ Finset.range M, ((l : ℝ) + 1) ^ (-(7 / 5 : ℝ)) := by
          rw [← Finset.mul_sum]
  have hhead : ∑ l ∈ Finset.range 6, ((l : ℝ) + 1) ^ (-(7 / 5 : ℝ)) ≤
      1 + u2 + u3 + u2 ^ 2 + u5 + u6 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, Nat.cast_ofNat]
    norm_num only
    have h0 : (1 : ℝ) ^ (-(7 / 5 : ℝ)) = 1 := Real.one_rpow _
    linarith [two_rpow_neg_seven_fifths_le, three_rpow_neg_seven_fifths_le,
      four_rpow_neg_seven_fifths_le, five_rpow_neg_seven_fifths_le, six_rpow_neg_seven_fifths_le]
  have htail : ∑ l ∈ Finset.Ico 6 M, ((l : ℝ) + 1) ^ (-(7 / 5 : ℝ)) ≤ (5 / 2 : ℝ) * ut := by
    calc ∑ l ∈ Finset.Ico 6 M, ((l : ℝ) + 1) ^ (-(7 / 5 : ℝ))
        ≤ ∑ l ∈ Finset.Ico 6 M,
            (5 / 2 : ℝ) * ((l : ℝ) ^ (-(2 / 5 : ℝ)) - ((l : ℝ) + 1) ^ (-(2 / 5 : ℝ))) :=
          Finset.sum_le_sum fun l hl ↦
            rpow_neg_seven_fifths_le_telescoping (by have := (Finset.mem_Ico.mp hl).1; omega)
      _ = (5 / 2 : ℝ) * ∑ l ∈ Finset.Ico 6 M,
            ((l : ℝ) ^ (-(2 / 5 : ℝ)) - ((l : ℝ) + 1) ^ (-(2 / 5 : ℝ))) := by
          rw [← Finset.mul_sum]
      _ = (5 / 2 : ℝ) * ((6 : ℝ) ^ (-(2 / 5 : ℝ)) - (M : ℝ) ^ (-(2 / 5 : ℝ))) := by
          rw [Finset.sum_Ico_eq_sum_range]
          have htel := Finset.sum_range_sub' (fun k : ℕ ↦ ((k + 6 : ℕ) : ℝ) ^ (-(2 / 5 : ℝ)))
            (M - 6)
          have hshift : ∀ k : ℕ, ((6 + k : ℕ) : ℝ) ^ (-(2 / 5 : ℝ)) -
              (((6 + k : ℕ) : ℝ) + 1) ^ (-(2 / 5 : ℝ)) =
              (((k + 6 : ℕ) : ℝ) ^ (-(2 / 5 : ℝ)) -
                (((k + 1 + 6 : ℕ) : ℝ) ^ (-(2 / 5 : ℝ)))) := fun k ↦ by
            push_cast; ring_nf
          simp_rw [hshift]
          rw [htel, Nat.sub_add_cancel hM6]
          simp
      _ ≤ (5 / 2 : ℝ) * (6 : ℝ) ^ (-(2 / 5 : ℝ)) := by
          linarith [Real.rpow_nonneg (Nat.cast_nonneg M) (-(2 / 5 : ℝ))]
      _ ≤ (5 / 2 : ℝ) * ut := mul_le_mul_of_nonneg_left six_rpow_neg_two_fifths_le (by norm_num)
  have hsplit : ∑ l ∈ Finset.range M, ((l : ℝ) + 1) ^ (-(7 / 5 : ℝ)) =
      ∑ l ∈ Finset.range 6, ((l : ℝ) + 1) ^ (-(7 / 5 : ℝ)) +
      ∑ l ∈ Finset.Ico 6 M, ((l : ℝ) + 1) ^ (-(7 / 5 : ℝ)) := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    exact (Finset.sum_Ico_consecutive _ (Nat.zero_le 6) hM6).symm
  have htot : u0 * ∑ l ∈ Finset.range M, ((l : ℝ) + 1) ^ (-(7 / 5 : ℝ)) ≤ D :=
    (mul_le_mul_of_nonneg_left (hsplit ▸ add_le_add hhead htail) (by norm_num [u0])).trans
      (by dsimp only [u0, u2, u3, u5, u6, ut, D]; norm_num)
  calc ∑ l ∈ Finset.range N, Real.exp (-(stitchedSliceEExact * stitchedSliceL α l))
      ≤ (α / D) * (u0 * ∑ l ∈ Finset.range M, ((l : ℝ) + 1) ^ (-(7 / 5 : ℝ))) := by
        simpa [mul_assoc] using hsum_range
    _ ≤ (α / D) * D := mul_le_mul_of_nonneg_left htot (div_nonneg hα.le hD_pos.le)
    _ = α := div_mul_cancel₀ α hD_pos.ne'

private lemma slice_sqrt_sum_le {v : ℝ} {l : ℕ} (hl1 : (2 : ℝ) ^ l ≤ v)
    (hl2 : v ≤ (2 : ℝ) ^ (l + 1)) :
    let v_l : ℝ := (2 : ℝ) ^ l * stitchedSliceC ^ 2
    Real.sqrt (v_l / v) + Real.sqrt (v / v_l) ≤ stitchedSliceK := by
  intro v_l
  have hv_pos : 0 < v := lt_of_lt_of_le (pow_pos zero_lt_two l) hl1
  have hc_pos : 0 < stitchedSliceC := stitchedSliceC_pos
  have h2l_ne : ((2 : ℝ) ^ l) ≠ 0 := (pow_pos (zero_lt_two : (0 : ℝ) < 2) l).ne'
  have hvl_pos : 0 < v_l := mul_pos (pow_pos zero_lt_two l) (pow_pos hc_pos 2)
  let u : ℝ := Real.sqrt (v / v_l)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos hv_pos hvl_pos)
  have hu_inv : Real.sqrt (v_l / v) = u⁻¹ := by rw [← Real.sqrt_inv (v / v_l), inv_div]
  have hc2_sq : stitchedSliceC ^ 2 = Real.sqrt 2 := stitchedSliceC_sq
  have hu2_lo : (stitchedSliceC⁻¹) ^ 2 ≤ u ^ 2 := by
    rw [Real.sq_sqrt (div_nonneg hv_pos.le hvl_pos.le), inv_pow, hc2_sq,
      show (Real.sqrt 2)⁻¹ = (2 : ℝ) ^ l / v_l by
        dsimp only [v_l]; rw [hc2_sq, div_mul_cancel_left₀ h2l_ne]]
    exact div_le_div_of_nonneg_right hl1 hvl_pos.le
  have hu2_hi : u ^ 2 ≤ stitchedSliceC ^ 2 := by
    rw [Real.sq_sqrt (div_nonneg hv_pos.le hvl_pos.le), hc2_sq,
      show Real.sqrt 2 = (2 : ℝ) ^ (l + 1) / v_l by
        dsimp only [v_l]; rw [hc2_sq, pow_succ]
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        field_simp [h2l_ne, (Real.sqrt_ne_zero'.mpr zero_lt_two)]; linarith]
    exact div_le_div_of_nonneg_right hl2 hvl_pos.le
  have hu_lo : stitchedSliceC⁻¹ ≤ u := le_of_pow_le_pow_left₀ (by norm_num) hu_pos.le hu2_lo
  have hu_hi : u ≤ stitchedSliceC := le_of_pow_le_pow_left₀ (by norm_num) hc_pos.le hu2_hi
  have hdiff : stitchedSliceK - (u⁻¹ + u) =
      (stitchedSliceC - u) * (u - stitchedSliceC⁻¹) / u := by
    dsimp only [stitchedSliceK]; field_simp [hc_pos.ne', hu_pos.ne']; ring
  have hdiff_nn : 0 ≤ stitchedSliceK - (u⁻¹ + u) :=
    hdiff ▸ div_nonneg (mul_nonneg (sub_nonneg.mpr hu_hi) (sub_nonneg.mpr hu_lo)) hu_pos.le
  rw [hu_inv]; linarith

private lemma stitchedSubgamma_slice_exp_le {B α v_val : ℝ} {s_val : ℝ} {l : ℕ}
    (hB : 0 ≤ B) (hα : 0 < α) (hα1 : α ≤ 1)
    (hl1 : (2 : ℝ) ^ l ≤ max v_val 1) (hl2 : max v_val 1 ≤ (2 : ℝ) ^ (l + 1))
    (hcross : stitchedSubgammaBoundary B v_val α ≤ s_val) :
    let E_l : ℝ := stitchedSliceEExact * stitchedSliceL α l
    let v_l : ℝ := (2 : ℝ) ^ l * stitchedSliceC ^ 2
    let a_l : ℝ := Real.sqrt (v_l / (2 * E_l))
    let lam_l : ℝ := (a_l + B)⁻¹
    Real.exp E_l ≤ Real.exp (lam_l * s_val - (lam_l ^ 2 / (2 * (1 - B * lam_l))) * v_val) := by
  intro E_l v_l a_l lam_l
  let v : ℝ := max v_val 1
  have hL_pos : 0 < stitchedSliceL α l :=
    (by norm_num : (0 : ℝ) < 3 / 10).trans (stitchedSliceL_gt_three_tenths hα hα1 l)
  have hE_exact_pos : 0 < stitchedSliceEExact :=
    (by norm_num : (0 : ℝ) < 7 / 5).trans_le stitchedSliceEExact_ge
  have hEl_pos : 0 < E_l := mul_pos hE_exact_pos hL_pos
  have hvl_pos : 0 < v_l := mul_pos (pow_pos zero_lt_two l) (pow_pos stitchedSliceC_pos 2)
  have ha_pos : 0 < a_l := Real.sqrt_pos.mpr (div_pos hvl_pos (by positivity))
  have hdenom_pos : 0 < a_l + B := by linarith
  have hlam_pos : 0 < lam_l := inv_pos.mpr hdenom_pos
  have hBlam_lt : B * lam_l < 1 := by
    dsimp only [lam_l]; rw [mul_inv_lt_iff₀ hdenom_pos]; linarith
  have h1Blam : 1 - B * lam_l = a_l * lam_l := by
    dsimp only [lam_l]; field_simp [hdenom_pos.ne']; ring
  have hv_pos : 0 < v := lt_of_lt_of_le (pow_pos zero_lt_two l) hl1
  have hL_le : stitchedSliceL α l ≤ stitchedLog v_val α := stitchedSliceL_le_stitchedLog hl1
  have hbound_ge : (17 / 10 : ℝ) * Real.sqrt (v * stitchedSliceL α l) +
      (141 / 100 : ℝ) * B * stitchedSliceL α l ≤ s_val := by
    have h1 : (17 / 10 : ℝ) * Real.sqrt (v * stitchedSliceL α l) ≤
        stitchedSubgaussianBoundary v_val α := by
      rw [stitchedSubgaussianBoundary_def]
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hL_le hv_pos.le)) (by norm_num)
    have h2 : (141 / 100 : ℝ) * B * stitchedSliceL α l ≤
        (141 / 100 : ℝ) * B * stitchedLog v_val α := mul_le_mul_of_nonneg_left hL_le (by positivity)
    rw [stitchedSubgammaBoundary_def] at hcross; linarith
  have ha_sq : a_l ^ 2 = v_l / (2 * E_l) :=
    Real.sq_sqrt (div_nonneg hvl_pos.le (by positivity))
  have hquad_id : lam_l / (2 * (1 - B * lam_l)) = Real.sqrt (E_l / (2 * v_l)) := by
    rw [h1Blam, show lam_l / (2 * (a_l * lam_l)) = (2 * a_l)⁻¹ by
      field_simp [lam_l, hdenom_pos.ne', ha_pos.ne'],
      eq_comm, Real.sqrt_eq_iff_eq_sq (div_nonneg hEl_pos.le (by positivity)) (by positivity)]
    rw [inv_pow, show (2 * a_l) ^ 2 = 4 * a_l ^ 2 by ring, ha_sq]
    field_simp [hvl_pos.ne', hEl_pos.ne']; ring
  have hlin_id : E_l / lam_l = Real.sqrt (E_l * v_l / 2) + E_l * B := by
    rw [div_eq_mul_inv, show lam_l⁻¹ = a_l + B from inv_inv (a_l + B), mul_add]
    congr 1
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
      mul_pow, ha_sq]
    field_simp [hEl_pos.ne']
  have hsqrt_prod1 : Real.sqrt (E_l * v_l / 2) =
      Real.sqrt (E_l * v / 2) * Real.sqrt (v_l / v) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hv_pos.ne']
  have hsqrt_prod2 : Real.sqrt (E_l / (2 * v_l)) * v =
      Real.sqrt (E_l * v / 2) * Real.sqrt (v / v_l) := by
    calc Real.sqrt (E_l / (2 * v_l)) * v
        = Real.sqrt (E_l / (2 * v_l)) * Real.sqrt (v ^ 2) := by rw [Real.sqrt_sq hv_pos.le]
      _ = Real.sqrt (E_l / (2 * v_l) * v ^ 2) := (Real.sqrt_mul (by positivity) (v ^ 2)).symm
      _ = Real.sqrt (E_l * v / 2 * (v / v_l)) := by congr 1; field_simp [hvl_pos.ne']
      _ = Real.sqrt (E_l * v / 2) * Real.sqrt (v / v_l) := Real.sqrt_mul (by positivity) (v / v_l)
  have hgauss_le : Real.sqrt (E_l * v_l / 2) + Real.sqrt (E_l / (2 * v_l)) * v ≤
      (17 / 10 : ℝ) * Real.sqrt (v * stitchedSliceL α l) := by
    rw [hsqrt_prod1, hsqrt_prod2, ← mul_add]
    have h1 := mul_le_mul_of_nonneg_left (slice_sqrt_sum_le hl1 hl2)
      (Real.sqrt_nonneg (E_l * v / 2))
    refine h1.trans_eq ?_
    dsimp only [E_l, stitchedSliceEExact]
    rw [show 2 * (17 / 10 : ℝ) ^ 2 / stitchedSliceK ^ 2 * stitchedSliceL α l * v / 2 =
        ((17 / 10 : ℝ) / stitchedSliceK) ^ 2 * (v * stitchedSliceL α l) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg (by norm_num) stitchedSliceK_pos.le)]
    field_simp [stitchedSliceK_pos.ne']
  have hB_le : E_l * B ≤ (141 / 100 : ℝ) * B * stitchedSliceL α l := by
    calc E_l * B = stitchedSliceEExact * (B * stitchedSliceL α l) := by dsimp only [E_l]; ring
      _ ≤ (141 / 100 : ℝ) * (B * stitchedSliceL α l) :=
          mul_le_mul_of_nonneg_right stitchedSliceEExact_le (mul_nonneg hB hL_pos.le)
      _ = (141 / 100 : ℝ) * B * stitchedSliceL α l := by ring
  have hsplit_le : E_l / lam_l + (lam_l / (2 * (1 - B * lam_l))) * v ≤ s_val := by
    rw [hlin_id, hquad_id]; linarith
  have hcoef_nn : 0 ≤ lam_l ^ 2 / (2 * (1 - B * lam_l)) :=
    div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (sub_pos.mpr hBlam_lt).le)
  have hexp_le : E_l ≤ lam_l * s_val - (lam_l ^ 2 / (2 * (1 - B * lam_l))) * v_val := by
    have hmul := mul_le_mul_of_nonneg_left hsplit_le hlam_pos.le
    have h1 : lam_l * (E_l / lam_l + (lam_l / (2 * (1 - B * lam_l))) * v) =
        E_l + (lam_l ^ 2 / (2 * (1 - B * lam_l))) * v := by field_simp [hlam_pos.ne']
    rw [h1] at hmul
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left v_val 1 : v_val ≤ v) hcoef_nn]
  exact Real.exp_le_exp.mpr hexp_le

section CrossingTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}

/-- **Polynomial stitched sub-gamma boundary crossing inequality**: if `0 ≤ B`, `0 < α`, and
`exp (lam * S n - (lam ^ 2 / (2 * (1 - B * lam))) * V n)` is an e-process for every
`0 ≤ lam` with `B * lam < 1`, then
`P.real {ω | ∃ n : ℕ, stitchedSubgammaBoundary B (V n ω) α ≤ S n ω} ≤ α`. -/
theorem measureReal_exists_ge_stitchedSubgammaBoundary_le [IsProbabilityMeasure P]
    {S V : ℕ → Ω → ℝ} {B α : ℝ} (hB : 0 ≤ B) (hα : 0 < α)
    (hE : ∀ lam : ℝ, 0 ≤ lam → B * lam < 1 →
      IsEProcess (fun n ω ↦ Real.exp (lam * S n ω -
        (lam ^ 2 / (2 * (1 - B * lam))) * V n ω)) ℱ P) :
    P.real {ω | ∃ n : ℕ, stitchedSubgammaBoundary B (V n ω) α ≤ S n ω} ≤ α := by
  by_cases hα1 : 1 ≤ α
  · exact measureReal_le_one.trans hα1
  have hα_lt : α ≤ 1 := (lt_of_not_ge hα1).le
  let E : ℕ → ℝ := fun l ↦ stitchedSliceEExact * stitchedSliceL α l
  let a : ℕ → ℝ := fun l ↦ Real.sqrt ((2 : ℝ) ^ l * stitchedSliceC ^ 2 / (2 * E l))
  let lam : ℕ → ℝ := fun l ↦ (a l + B)⁻¹
  let A : ℕ → Set Ω := fun l ↦ {ω | ∃ n : ℕ, (2 : ℝ) ^ l ≤ max (V n ω) 1 ∧
    max (V n ω) 1 ≤ (2 : ℝ) ^ (l + 1) ∧ stitchedSubgammaBoundary B (V n ω) α ≤ S n ω}
  have h_union : {ω | ∃ n : ℕ, stitchedSubgammaBoundary B (V n ω) α ≤ S n ω} ⊆
      ⋃ l : ℕ, A l := by
    rintro ω ⟨n, hn⟩
    let v : ℝ := max (V n ω) 1
    have hv1 : (1 : ℝ) ≤ v := le_max_right (V n ω) 1
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt v one_lt_two
    let k : ℕ := Nat.find (⟨N, hN⟩ : ∃ m : ℕ, v < (2 : ℝ) ^ m)
    have hk_spec : v < (2 : ℝ) ^ k := Nat.find_spec (⟨N, hN⟩ : ∃ m : ℕ, v < (2 : ℝ) ^ m)
    have hk_ne : k ≠ 0 := fun hk0 ↦ by rw [hk0, pow_zero] at hk_spec; linarith
    obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    have hmin : ¬ v < (2 : ℝ) ^ l :=
      Nat.find_min (⟨N, hN⟩ : ∃ m : ℕ, v < (2 : ℝ) ^ m) (by omega)
    have hlt : v < (2 : ℝ) ^ (l + 1) := by simpa [hl] using hk_spec
    exact Set.mem_iUnion.mpr ⟨l, n, not_lt.mp hmin, hlt.le, hn⟩
  have h_slice : ∀ l : ℕ, P (A l) ≤ ENNReal.ofReal (Real.exp (-E l)) := fun l ↦ by
    have hL_pos : 0 < stitchedSliceL α l :=
      (by norm_num : (0 : ℝ) < 3 / 10).trans (stitchedSliceL_gt_three_tenths hα hα_lt l)
    have hE_exact_pos : 0 < stitchedSliceEExact :=
      (by norm_num : (0 : ℝ) < 7 / 5).trans_le stitchedSliceEExact_ge
    have hEl_pos : 0 < E l := mul_pos hE_exact_pos hL_pos
    have hvl_pos : 0 < (2 : ℝ) ^ l * stitchedSliceC ^ 2 :=
      mul_pos (pow_pos zero_lt_two l) (pow_pos stitchedSliceC_pos 2)
    have ha_pos : 0 < a l := Real.sqrt_pos.mpr (div_pos hvl_pos (by positivity))
    have hlam_nn : 0 ≤ lam l := (inv_pos.mpr (by linarith)).le
    have hBlam : B * lam l < 1 := by
      dsimp only [lam]; rw [mul_inv_lt_iff₀ (by linarith)]; linarith
    have hsub : A l ⊆ {ω | ∃ n : ℕ, Real.exp (E l) ≤
        Real.exp (lam l * S n ω - (lam l ^ 2 / (2 * (1 - B * lam l))) * V n ω)} := by
      rintro ω ⟨n, hl1, hl2, hcross⟩
      exact ⟨n, stitchedSubgamma_slice_exp_le hB hα hα_lt hl1 hl2 hcross⟩
    have hville := (hE (lam l) hlam_nn hBlam).measure_exists_ge_le (Real.exp_pos (E l))
    rw [one_div, ← Real.exp_neg] at hville
    exact (measure_mono hsub).trans hville
  have hP_le : P {ω | ∃ n : ℕ, stitchedSubgammaBoundary B (V n ω) α ≤ S n ω} ≤
      ENNReal.ofReal α := by
    refine (measure_mono h_union).trans ((measure_iUnion_le _).trans ?_)
    calc ∑' l : ℕ, P (A l)
        ≤ ∑' l : ℕ, ENNReal.ofReal (Real.exp (-E l)) := tsum_le_tsum h_slice
      _ = ⨆ N : ℕ, ∑ l ∈ Finset.range N, ENNReal.ofReal (Real.exp (-E l)) :=
          ENNReal.tsum_eq_iSup_nat
      _ ≤ ENNReal.ofReal α := iSup_le fun N ↦ by
          rw [← ENNReal.ofReal_sum_of_nonneg fun l _ ↦ (Real.exp_pos _).le]
          exact ENNReal.ofReal_le_ofReal (stitchedSlice_sum_exp_le hα hα_lt N)
  rw [measureReal_def]
  simpa only [ENNReal.toReal_ofReal hα.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_le

/-- **Two-sided polynomial stitched sub-gamma boundary crossing inequality**: applying
`measureReal_exists_ge_stitchedSubgammaBoundary_le` at level `α / 2` to `S` and `-S`. -/
theorem measureReal_exists_abs_ge_stitchedSubgammaBoundary_le [IsProbabilityMeasure P]
    {S V : ℕ → Ω → ℝ} {B α : ℝ} (hB : 0 ≤ B) (hα : 0 < α)
    (hE_pos : ∀ lam : ℝ, 0 ≤ lam → B * lam < 1 →
      IsEProcess (fun n ω ↦ Real.exp (lam * S n ω -
        (lam ^ 2 / (2 * (1 - B * lam))) * V n ω)) ℱ P)
    (hE_neg : ∀ lam : ℝ, 0 ≤ lam → B * lam < 1 →
      IsEProcess (fun n ω ↦ Real.exp (lam * (-S n ω) -
        (lam ^ 2 / (2 * (1 - B * lam))) * V n ω)) ℱ P) :
    P.real {ω | ∃ n : ℕ, stitchedSubgammaBoundary B (V n ω) (α / 2) ≤ |S n ω|} ≤ α := by
  have hsub : {ω | ∃ n : ℕ, stitchedSubgammaBoundary B (V n ω) (α / 2) ≤ |S n ω|} ⊆
      {ω | ∃ n : ℕ, stitchedSubgammaBoundary B (V n ω) (α / 2) ≤ S n ω} ∪
      {ω | ∃ n : ℕ, stitchedSubgammaBoundary B (V n ω) (α / 2) ≤ -S n ω} := by
    rintro ω ⟨n, hn⟩
    rcases le_abs.mp hn with h1 | h2
    · exact Or.inl ⟨n, h1⟩
    · exact Or.inr ⟨n, h2⟩
  have hα2 : 0 < α / 2 := half_pos hα
  calc P.real {ω | ∃ n : ℕ, stitchedSubgammaBoundary B (V n ω) (α / 2) ≤ |S n ω|}
      ≤ P.real ({ω | ∃ n : ℕ, stitchedSubgammaBoundary B (V n ω) (α / 2) ≤ S n ω} ∪
          {ω | ∃ n : ℕ, stitchedSubgammaBoundary B (V n ω) (α / 2) ≤ -S n ω}) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ P.real {ω | ∃ n : ℕ, stitchedSubgammaBoundary B (V n ω) (α / 2) ≤ S n ω} +
          P.real {ω | ∃ n : ℕ, stitchedSubgammaBoundary B (V n ω) (α / 2) ≤ -S n ω} :=
        measureReal_union_le _ _
    _ ≤ α / 2 + α / 2 := add_le_add
        (measureReal_exists_ge_stitchedSubgammaBoundary_le hB hα2 hE_pos)
        (measureReal_exists_ge_stitchedSubgammaBoundary_le hB hα2 hE_neg)
    _ = α := add_halves α

private lemma stronglyAdapted_gated_sum {R I : ℕ → Ω → ℝ}
    (hR : ∀ n, StronglyMeasurable[ℱ (n + 1)] (R n))
    (hI : ∀ n, StronglyMeasurable[ℱ n] (I n)) :
    StronglyAdapted ℱ (fun n ω ↦ ∑ k ∈ Finset.range n, I k ω * R k ω) := fun n ↦ by
  refine Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ ?_
  have hkn : k < n := Finset.mem_range.mp hk
  exact ((hI k).mono (ℱ.mono hkn.le)).mul ((hR k).mono (ℱ.mono hkn))

private lemma isEProcess_gated_eb_pos [IsProbabilityMeasure P] {R μ_cond I : ℕ → Ω → ℝ}
    {B lam : ℝ} (hB : 0 ≤ B) (hlam : 0 ≤ lam) (hBlam : B * lam < 1)
    (hR_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (R n))
    (hR_bd : ∀ n, ∀ᵐ ω ∂P, |R n ω| ≤ B)
    (hμ_meas : ∀ n, StronglyMeasurable[ℱ n] (μ_cond n))
    (hμ_eq : ∀ n, P[R n | ℱ n] =ᵐ[P] μ_cond n)
    (hI_meas : ∀ n, StronglyMeasurable[ℱ n] (I n))
    (hI_bool : ∀ n, ∀ᵐ ω ∂P, I n ω = 0 ∨ I n ω = 1) :
    IsEProcess (fun n ω ↦ Real.exp
      (lam * (∑ k ∈ Finset.range n, I k ω * (R k ω - μ_cond k ω)) -
        (lam ^ 2 / (2 * (1 - B * lam))) * ∑ k ∈ Finset.range n, I k ω * R k ω ^ 2)) ℱ P := by
  let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, I k ω * (R k ω - μ_cond k ω)
  let V : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, I k ω * R k ω ^ 2
  have hS_adp : StronglyAdapted ℱ S := stronglyAdapted_gated_sum
    (fun n ↦ (hR_meas n).sub ((hμ_meas n).mono (ℱ.mono n.le_succ))) hI_meas
  have hV_adp : StronglyAdapted ℱ V :=
    stronglyAdapted_gated_sum (fun n ↦ (hR_meas n).pow 2) hI_meas
  let ψ : ℝ := lam ^ 2 / (2 * (1 - B * lam))
  have hstep_eq : ∀ n,
      (fun ω ↦ Real.exp (lam * (S (n + 1) ω - S n ω) - ψ * (V (n + 1) ω - V n ω))) =
      fun ω ↦ Real.exp (I n ω * (lam * (R n ω - μ_cond n ω)) - I n ω * (ψ * R n ω ^ 2)) := by
    intro n; ext ω; simp only [S, V, Finset.sum_range_succ, add_sub_cancel_left]; congr 1; ring
  refine isEProcess_exp_sub hS_adp hV_adp
    (fun _ ↦ by simp only [Finset.range_zero, Finset.sum_empty])
    (fun _ ↦ by simp only [Finset.range_zero, Finset.sum_empty])
    (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [hstep_eq n]
    exact integrable_exp_gate (ℱ.le n) (hI_meas n) (hI_bool n)
      (integrable_exp_eb_step (ℱ.le n) (ℱ.le (n + 1)) hlam hBlam
        (hR_meas n) (hR_bd n) (hμ_meas n) (hμ_eq n))
  · rw [hstep_eq n]
    exact condExp_exp_gate_le_one (ℱ.le n) (hI_meas n) (hI_bool n)
      (integrable_exp_eb_step (ℱ.le n) (ℱ.le (n + 1)) hlam hBlam
        (hR_meas n) (hR_bd n) (hμ_meas n) (hμ_eq n))
      (condExp_exp_eb_step_le_one (ℱ.le n) (ℱ.le (n + 1)) hB hlam hBlam
        (hR_meas n) (hR_bd n) (hμ_meas n) (hμ_eq n))

/-- **One-sided gated uncentered empirical-Bernstein stitched boundary crossing**: for bounded
increments `|R_n| ≤ B` a.s. with conditional mean `P[R_n | ℱ_n] =ᵐ μ_n` and predictable
`{0, 1}`-gates `I_n`, the gated cumulative deviation `∑ k < n, I_k * (R_k - μ_k)` exceeds
`stitchedSubgammaBoundary B (∑ k < n, I_k * R_k ^ 2) α` with probability at most `α`. -/
theorem measureReal_exists_ge_stitchedSubgammaBoundary_of_abs_le [IsProbabilityMeasure P]
    {R μ_cond I : ℕ → Ω → ℝ} {B α : ℝ} (hB : 0 ≤ B) (hα : 0 < α)
    (hR_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (R n))
    (hR_bd : ∀ n, ∀ᵐ ω ∂P, |R n ω| ≤ B)
    (hμ_meas : ∀ n, StronglyMeasurable[ℱ n] (μ_cond n))
    (hμ_eq : ∀ n, P[R n | ℱ n] =ᵐ[P] μ_cond n)
    (hI_meas : ∀ n, StronglyMeasurable[ℱ n] (I n))
    (hI_bool : ∀ n, ∀ᵐ ω ∂P, I n ω = 0 ∨ I n ω = 1) :
    P.real {ω | ∃ n : ℕ,
      stitchedSubgammaBoundary B (∑ k ∈ Finset.range n, I k ω * R k ω ^ 2) α ≤
        ∑ k ∈ Finset.range n, I k ω * (R k ω - μ_cond k ω)} ≤ α :=
  measureReal_exists_ge_stitchedSubgammaBoundary_le (ℱ := ℱ) hB hα fun _ hlam hBlam ↦
    isEProcess_gated_eb_pos hB hlam hBlam hR_meas hR_bd hμ_meas hμ_eq hI_meas hI_bool

/-- **Two-sided gated uncentered empirical-Bernstein stitched boundary crossing**: for bounded
increments `|R_n| ≤ B` a.s. with conditional mean `P[R_n | ℱ_n] =ᵐ μ_n` and predictable
`{0, 1}`-gates `I_n`, the gated cumulative deviation `|∑ k < n, I_k * (R_k - μ_k)|` exceeds
`stitchedSubgammaBoundary B (∑ k < n, I_k * R_k ^ 2) (α / 2)` with probability at most `α`. -/
theorem measureReal_exists_abs_ge_stitchedSubgammaBoundary_of_abs_le [IsProbabilityMeasure P]
    {R μ_cond I : ℕ → Ω → ℝ} {B α : ℝ} (hB : 0 ≤ B) (hα : 0 < α)
    (hR_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (R n))
    (hR_bd : ∀ n, ∀ᵐ ω ∂P, |R n ω| ≤ B)
    (hμ_meas : ∀ n, StronglyMeasurable[ℱ n] (μ_cond n))
    (hμ_eq : ∀ n, P[R n | ℱ n] =ᵐ[P] μ_cond n)
    (hI_meas : ∀ n, StronglyMeasurable[ℱ n] (I n))
    (hI_bool : ∀ n, ∀ᵐ ω ∂P, I n ω = 0 ∨ I n ω = 1) :
    P.real {ω | ∃ n : ℕ,
      stitchedSubgammaBoundary B (∑ k ∈ Finset.range n, I k ω * R k ω ^ 2) (α / 2) ≤
        |∑ k ∈ Finset.range n, I k ω * (R k ω - μ_cond k ω)|} ≤ α := by
  refine measureReal_exists_abs_ge_stitchedSubgammaBoundary_le (ℱ := ℱ) hB hα
    (fun _ hlam hBlam ↦
      isEProcess_gated_eb_pos hB hlam hBlam hR_meas hR_bd hμ_meas hμ_eq hI_meas hI_bool)
    fun lam hlam hBlam ↦ ?_
  have hneg := isEProcess_gated_eb_pos (R := fun n ↦ -R n) (μ_cond := fun n ↦ -μ_cond n) hB hlam
    hBlam (fun n ↦ (hR_meas n).neg)
    (fun n ↦ by filter_upwards [hR_bd n] with ω hω; simpa [abs_neg] using hω)
    (fun n ↦ (hμ_meas n).neg)
    (fun n ↦ by filter_upwards [condExp_neg (R n) (ℱ n), hμ_eq n] with ω h1 h2
                simpa [h1] using h2)
    hI_meas hI_bool
  convert hneg using 3 with n ω
  simp only [Pi.neg_apply, neg_sq]
  congr 3
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **One-sided polynomial stitched sub-Gaussian boundary crossing inequality** (the `B = 0`
specialization of `measureReal_exists_ge_stitchedSubgammaBoundary_le`). -/
theorem measureReal_exists_ge_stitchedSubgaussianBoundary_le [IsProbabilityMeasure P]
    {S V : ℕ → Ω → ℝ} {α : ℝ} (hα : 0 < α)
    (hE : ∀ lam : ℝ, 0 ≤ lam →
      IsEProcess (fun n ω ↦ Real.exp (lam * S n ω - (lam ^ 2 / 2) * V n ω)) ℱ P) :
    P.real {ω | ∃ n : ℕ, stitchedSubgaussianBoundary (V n ω) α ≤ S n ω} ≤ α := by
  simpa only [stitchedSubgammaBoundary_zero_left] using
    measureReal_exists_ge_stitchedSubgammaBoundary_le (B := 0) le_rfl hα fun lam hlam _ ↦ by
      simpa only [zero_mul, sub_zero, mul_one] using hE lam hlam

/-- **Two-sided polynomial stitched sub-Gaussian boundary crossing inequality** (the `B = 0`
specialization of `measureReal_exists_abs_ge_stitchedSubgammaBoundary_le`). -/
theorem measureReal_exists_abs_ge_stitchedSubgaussianBoundary_le [IsProbabilityMeasure P]
    {S V : ℕ → Ω → ℝ} {α : ℝ} (hα : 0 < α)
    (hE_pos : ∀ lam : ℝ, 0 ≤ lam →
      IsEProcess (fun n ω ↦ Real.exp (lam * S n ω - (lam ^ 2 / 2) * V n ω)) ℱ P)
    (hE_neg : ∀ lam : ℝ, 0 ≤ lam →
      IsEProcess (fun n ω ↦ Real.exp (lam * (-S n ω) - (lam ^ 2 / 2) * V n ω)) ℱ P) :
    P.real {ω | ∃ n : ℕ, stitchedSubgaussianBoundary (V n ω) (α / 2) ≤ |S n ω|} ≤ α := by
  simpa only [stitchedSubgammaBoundary_zero_left] using
    measureReal_exists_abs_ge_stitchedSubgammaBoundary_le (B := 0) le_rfl hα
      (fun lam hlam _ ↦ by simpa only [zero_mul, sub_zero, mul_one] using hE_pos lam hlam)
      (fun lam hlam _ ↦ by simpa only [zero_mul, sub_zero, mul_one] using hE_neg lam hlam)

private lemma subgaussian_condExp_step_le_one {m : MeasurableSpace Ω}
    {X : Ω → ℝ} {c lam : ℝ} (hint : Integrable (fun ω ↦ Real.exp (lam * X ω)) P)
    (hmgf : P[fun ω ↦ Real.exp (lam * X ω) | m] ≤ᵐ[P] fun _ ↦ Real.exp (c * lam ^ 2 / 2)) :
    Integrable (fun ω ↦ Real.exp (lam * X ω - (lam ^ 2 / 2) * c)) P ∧
      P[fun ω ↦ Real.exp (lam * X ω - (lam ^ 2 / 2) * c) | m] ≤ᵐ[P] 1 := by
  have hfac : (fun ω ↦ Real.exp (lam * X ω - (lam ^ 2 / 2) * c)) =
      fun ω ↦ Real.exp (-(c * lam ^ 2 / 2)) * Real.exp (lam * X ω) := by
    ext ω; rw [← Real.exp_add]; congr 1; ring
  refine ⟨hfac ▸ hint.const_mul _, ?_⟩
  have hsmul : P[fun ω ↦ Real.exp (lam * X ω - (lam ^ 2 / 2) * c) | m] =ᵐ[P]
      Real.exp (-(c * lam ^ 2 / 2)) • P[fun ω ↦ Real.exp (lam * X ω) | m] := by
    rw [hfac]
    exact condExp_smul (Real.exp (-(c * lam ^ 2 / 2))) (fun ω ↦ Real.exp (lam * X ω)) m
  filter_upwards [hsmul, hmgf] with ω h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul]
  calc Real.exp (-(c * lam ^ 2 / 2)) * P[fun x ↦ Real.exp (lam * X x) | m] ω
      ≤ Real.exp (-(c * lam ^ 2 / 2)) * Real.exp (c * lam ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- **One-sided gated stitched sub-Gaussian boundary crossing from conditional MGF**: for
conditionally `c`-sub-Gaussian increments `X_n` and predictable `{0, 1}`-gates `I_n`,
`P.real {ω | ∃ n, stitchedSubgaussianBoundary (c * ∑ k < n, I_k) α ≤ ∑ k < n, I_k * X_k} ≤ α`. -/
theorem measureReal_exists_ge_stitchedSubgaussianBoundary_of_condExp_gated
    [IsProbabilityMeasure P] {X I : ℕ → Ω → ℝ} {c α : ℝ} (hα : 0 < α)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hI_meas : ∀ n, StronglyMeasurable[ℱ n] (I n))
    (hI_bool : ∀ n, ∀ᵐ ω ∂P, I n ω = 0 ∨ I n ω = 1)
    (hX_int : ∀ (lam : ℝ) (n : ℕ), 0 ≤ lam → Integrable (fun ω ↦ Real.exp (lam * X n ω)) P)
    (hmgf : ∀ (lam : ℝ) (n : ℕ), 0 ≤ lam →
      P[fun ω ↦ Real.exp (lam * X n ω) | ℱ n] ≤ᵐ[P] fun _ ↦ Real.exp (c * lam ^ 2 / 2)) :
    P.real {ω | ∃ n : ℕ,
      stitchedSubgaussianBoundary (c * ∑ k ∈ Finset.range n, I k ω) α ≤
        ∑ k ∈ Finset.range n, I k ω * X k ω} ≤ α := by
  let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, I k ω * X k ω
  let V : ℕ → Ω → ℝ := fun n ω ↦ c * ∑ k ∈ Finset.range n, I k ω
  have hS_adp : StronglyAdapted ℱ S := stronglyAdapted_gated_sum hX_meas hI_meas
  have hV_adp : StronglyAdapted ℱ V := fun n ↦ by
    have h1 := stronglyAdapted_gated_sum (R := fun _ _ ↦ (1 : ℝ))
      (fun _ ↦ stronglyMeasurable_const) hI_meas n
    simp only [mul_one] at h1
    exact h1.const_mul c
  refine measureReal_exists_ge_stitchedSubgaussianBoundary_le (ℱ := ℱ) hα fun lam hlam ↦ ?_
  have hstep_eq : ∀ n,
      (fun ω ↦ Real.exp (lam * (S (n + 1) ω - S n ω) - (lam ^ 2 / 2) * (V (n + 1) ω - V n ω))) =
      fun ω ↦ Real.exp (I n ω * (lam * X n ω) - I n ω * ((lam ^ 2 / 2) * c)) := by
    intro n; ext ω; simp only [S, V, Finset.sum_range_succ]; congr 1; ring
  refine isEProcess_exp_sub hS_adp hV_adp
    (fun _ ↦ by simp only [Finset.range_zero, Finset.sum_empty])
    (fun _ ↦ by simp only [Finset.range_zero, Finset.sum_empty, mul_zero])
    (fun n ↦ ?_) (fun n ↦ ?_)
  · obtain ⟨hint, _⟩ := subgaussian_condExp_step_le_one (hX_int lam n hlam) (hmgf lam n hlam)
    rw [hstep_eq n]
    exact integrable_exp_gate (ℱ.le n) (hI_meas n) (hI_bool n) hint
  · obtain ⟨hint, hcond⟩ := subgaussian_condExp_step_le_one (hX_int lam n hlam) (hmgf lam n hlam)
    rw [hstep_eq n]
    exact condExp_exp_gate_le_one (ℱ.le n) (hI_meas n) (hI_bool n) hint hcond

/-- **Two-sided gated stitched sub-Gaussian boundary crossing from conditional MGF**: for
conditionally `c`-sub-Gaussian increments `X_n` and predictable `{0, 1}`-gates `I_n`, the
crossing probability `P.real {ω | ∃ n, stitchedSubgaussianBoundary (c * ∑ k < n, I_k) (α / 2) ≤
|∑ k < n, I_k * X_k|}` is at most `α`. -/
theorem measureReal_exists_abs_ge_stitchedSubgaussianBoundary_of_condExp_gated
    [IsProbabilityMeasure P] {X I : ℕ → Ω → ℝ} {c α : ℝ} (hα : 0 < α)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hI_meas : ∀ n, StronglyMeasurable[ℱ n] (I n))
    (hI_bool : ∀ n, ∀ᵐ ω ∂P, I n ω = 0 ∨ I n ω = 1)
    (hX_int : ∀ (lam : ℝ) (n : ℕ), Integrable (fun ω ↦ Real.exp (lam * X n ω)) P)
    (hmgf : ∀ (lam : ℝ) (n : ℕ),
      P[fun ω ↦ Real.exp (lam * X n ω) | ℱ n] ≤ᵐ[P] fun _ ↦ Real.exp (c * lam ^ 2 / 2)) :
    P.real {ω | ∃ n : ℕ,
      stitchedSubgaussianBoundary (c * ∑ k ∈ Finset.range n, I k ω) (α / 2) ≤
        |∑ k ∈ Finset.range n, I k ω * X k ω|} ≤ α := by
  have hsub : {ω | ∃ n : ℕ,
      stitchedSubgaussianBoundary (c * ∑ k ∈ Finset.range n, I k ω) (α / 2) ≤
        |∑ k ∈ Finset.range n, I k ω * X k ω|} ⊆
      {ω | ∃ n : ℕ,
        stitchedSubgaussianBoundary (c * ∑ k ∈ Finset.range n, I k ω) (α / 2) ≤
          ∑ k ∈ Finset.range n, I k ω * X k ω} ∪
      {ω | ∃ n : ℕ,
        stitchedSubgaussianBoundary (c * ∑ k ∈ Finset.range n, I k ω) (α / 2) ≤
          ∑ k ∈ Finset.range n, I k ω * (-X k ω)} := by
    rintro ω ⟨n, hn⟩
    rcases le_abs.mp hn with h1 | h2
    · exact Or.inl ⟨n, h1⟩
    · exact Or.inr ⟨n, h2.trans_eq (by simp [mul_neg, Finset.sum_neg_distrib])⟩
  have hα2 : 0 < α / 2 := half_pos hα
  have hpos := measureReal_exists_ge_stitchedSubgaussianBoundary_of_condExp_gated hα2
    hX_meas hI_meas hI_bool (fun lam n _ ↦ hX_int lam n) (fun lam n _ ↦ hmgf lam n)
  have hneg := measureReal_exists_ge_stitchedSubgaussianBoundary_of_condExp_gated hα2
    (fun n ↦ (hX_meas n).neg) hI_meas hI_bool
    (fun lam n _ ↦ by simpa only [Pi.neg_apply, mul_neg, neg_mul] using hX_int (-lam) n)
    (fun lam n _ ↦ by simpa only [Pi.neg_apply, mul_neg, neg_mul, neg_sq] using hmgf (-lam) n)
  calc P.real {ω | ∃ n : ℕ,
        stitchedSubgaussianBoundary (c * ∑ k ∈ Finset.range n, I k ω) (α / 2) ≤
          |∑ k ∈ Finset.range n, I k ω * X k ω|}
      ≤ P.real ({ω | ∃ n : ℕ,
          stitchedSubgaussianBoundary (c * ∑ k ∈ Finset.range n, I k ω) (α / 2) ≤
            ∑ k ∈ Finset.range n, I k ω * X k ω} ∪
          {ω | ∃ n : ℕ,
            stitchedSubgaussianBoundary (c * ∑ k ∈ Finset.range n, I k ω) (α / 2) ≤
              ∑ k ∈ Finset.range n, I k ω * (-X k ω)}) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ P.real {ω | ∃ n : ℕ,
          stitchedSubgaussianBoundary (c * ∑ k ∈ Finset.range n, I k ω) (α / 2) ≤
            ∑ k ∈ Finset.range n, I k ω * X k ω} +
          P.real {ω | ∃ n : ℕ,
            stitchedSubgaussianBoundary (c * ∑ k ∈ Finset.range n, I k ω) (α / 2) ≤
              ∑ k ∈ Finset.range n, I k ω * (-X k ω)} :=
        measureReal_union_le _ _
    _ ≤ α / 2 + α / 2 := add_le_add hpos hneg
    _ = α := add_halves α

/-- **One-sided polynomial stitched sub-Gaussian boundary crossing from conditional MGF**
(ungated specialization at `I _ _ = 1`). -/
theorem measureReal_exists_ge_stitchedSubgaussianBoundary_of_condExp [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {c α : ℝ} (hα : 0 < α)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_int : ∀ (lam : ℝ) (n : ℕ), 0 ≤ lam → Integrable (fun ω ↦ Real.exp (lam * X n ω)) P)
    (hmgf : ∀ (lam : ℝ) (n : ℕ), 0 ≤ lam →
      P[fun ω ↦ Real.exp (lam * X n ω) | ℱ n] ≤ᵐ[P] fun _ ↦ Real.exp (c * lam ^ 2 / 2)) :
    P.real {ω | ∃ n : ℕ, stitchedSubgaussianBoundary (c * n) α ≤ ∑ k ∈ Finset.range n, X k ω} ≤
      α := by
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul] using
    measureReal_exists_ge_stitchedSubgaussianBoundary_of_condExp_gated (I := fun _ _ ↦ (1 : ℝ))
      hα hX_meas (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ Eventually.of_forall fun _ ↦ Or.inr rfl) hX_int hmgf

/-- **Two-sided polynomial stitched sub-Gaussian boundary crossing from conditional MGF**
(ungated specialization at `I _ _ = 1`). -/
theorem measureReal_exists_abs_ge_stitchedSubgaussianBoundary_of_condExp [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {c α : ℝ} (hα : 0 < α)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_int : ∀ (lam : ℝ) (n : ℕ), Integrable (fun ω ↦ Real.exp (lam * X n ω)) P)
    (hmgf : ∀ (lam : ℝ) (n : ℕ),
      P[fun ω ↦ Real.exp (lam * X n ω) | ℱ n] ≤ᵐ[P] fun _ ↦ Real.exp (c * lam ^ 2 / 2)) :
    P.real {ω | ∃ n : ℕ,
      stitchedSubgaussianBoundary (c * n) (α / 2) ≤ |∑ k ∈ Finset.range n, X k ω|} ≤ α := by
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul] using
    measureReal_exists_abs_ge_stitchedSubgaussianBoundary_of_condExp_gated (I := fun _ _ ↦ (1 : ℝ))
      hα hX_meas (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ Eventually.of_forall fun _ ↦ Or.inr rfl) hX_int hmgf

end CrossingTheorems

end StitchedBoundaryCrossing

/-! ### Nontrivial positive and negative witnesses on `Bool` -/

section Witnesses

private noncomputable abbrev stitchedCoin : Measure Bool :=
  bernoulliMeasure true false ⟨2⁻¹, by constructor <;> norm_num⟩

private lemma integral_stitchedCoin (g : Bool → ℝ) :
    ∫ b, g b ∂stitchedCoin = 2⁻¹ * g true + 2⁻¹ * g false := by
  simp only [stitchedCoin, integral_bernoulliMeasure, smul_eq_mul]; ring

private def stitchedRevealFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by
    cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; exact le_rfl]
  le' i := by cases i <;> [exact bot_le; exact le_rfl]

/-- Nontrivial positive and negative witnesses for polynomial stitched boundaries on `Bool`:
centered Rademacher increments `R` satisfy both the gated `1`-sub-Gaussian stitched crossing bound
and the gated `B = 1` uncentered empirical-Bernstein stitched crossing bound at `α = 2⁻¹`, whereas
an adapted uncompensated process `S₂` starting at `0` violates the stitched boundary bound at
`α = 4⁻¹`. -/
theorem exists_nontrivial_stitchedSubgaussianBoundary_witness_and_sharpness :
    Nontrivial Bool ∧
      ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
        (R I S₂ V₂ : ℕ → Bool → ℝ),
        IsProbabilityMeasure P ∧ R 0 true ≠ R 0 false ∧
        (∀ n b, |R n b| ≤ 1) ∧
        (∀ n, StronglyMeasurable[ℱ (n + 1)] (R n)) ∧
        (∀ n, StronglyMeasurable[ℱ n] (I n)) ∧
        (∀ n b, I n b = 0 ∨ I n b = 1) ∧
        P.real {b | ∃ n : ℕ,
          stitchedSubgaussianBoundary (1 * ∑ k ∈ Finset.range n, I k b) (2⁻¹ / 2) ≤
            |∑ k ∈ Finset.range n, I k b * R k b|} ≤ 2⁻¹ ∧
        P.real {b | ∃ n : ℕ,
          stitchedSubgammaBoundary 1 (∑ k ∈ Finset.range n, I k b * R k b ^ 2) (2⁻¹ / 2) ≤
            |∑ k ∈ Finset.range n, I k b * (R k b - 0)|} ≤ 2⁻¹ ∧
        StronglyAdapted ℱ S₂ ∧ StronglyAdapted ℱ V₂ ∧
        (∀ b, S₂ 0 b = 0) ∧ (∀ b, V₂ 0 b = 0) ∧
        ¬ (P.real {b | ∃ n : ℕ,
          stitchedSubgaussianBoundary (V₂ n b) (4⁻¹ : ℝ) ≤ S₂ n b} ≤ 4⁻¹) := by
  let R : ℕ → Bool → ℝ := fun n b ↦ match n with
    | 0 => if b then 1 else -1
    | _ + 1 => 0
  let I : ℕ → Bool → ℝ := fun n _ ↦ match n with | 0 => 1 | _ + 1 => 0
  let S₂ : ℕ → Bool → ℝ := fun n b ↦ match n with | 0 => 0 | _ + 1 => if b then 5 else 0
  let V₂ : ℕ → Bool → ℝ := fun n _ ↦ match n with | 0 => 0 | _ + 1 => 1
  have hR_bd : ∀ n b, |R n b| ≤ 1 := fun n b ↦ by
    cases n with | zero => cases b <;> norm_num [R] | succ _ => norm_num [R]
  have hR_meas : ∀ n, StronglyMeasurable[stitchedRevealFiltration (n + 1)] (R n) := fun _ ↦
    Measurable.stronglyMeasurable fun _ _ ↦ trivial
  have hI_meas : ∀ n, StronglyMeasurable[stitchedRevealFiltration n] (I n) := fun _ ↦
    stronglyMeasurable_const
  have hI_bool : ∀ n b, I n b = 0 ∨ I n b = 1 := fun n _ ↦ by cases n <;> simp [I]
  have hR_cond0 : ∀ n, stitchedCoin[R n | stitchedRevealFiltration n] =ᵐ[stitchedCoin] 0 := by
    intro n
    cases n with
    | zero =>
      refine EventuallyEq.of_eq ?_
      change stitchedCoin[R 0 | ⊥] = 0
      rw [condExp_bot' (R 0)]
      have hint : ∫ b, R 0 b ∂stitchedCoin = 0 := by
        rw [integral_stitchedCoin]; norm_num [R]
      rw [hint, smul_zero]; rfl
    | succ k =>
      have h0 : R (k + 1) = 0 := rfl
      rw [h0]; exact EventuallyEq.of_eq condExp_zero
  have hmgf : ∀ (lam : ℝ) (n : ℕ),
      stitchedCoin[fun b ↦ Real.exp (lam * R n b) | stitchedRevealFiltration n] ≤ᵐ[stitchedCoin]
        fun _ ↦ Real.exp (1 * lam ^ 2 / 2) := fun lam n ↦ by
    cases n with
    | zero =>
      have hbot : stitchedCoin[fun b ↦ Real.exp (lam * R 0 b) | stitchedRevealFiltration 0] =
          fun _ ↦ (stitchedCoin.real Set.univ)⁻¹ • ∫ b, Real.exp (lam * R 0 b) ∂stitchedCoin :=
        condExp_bot' (fun b ↦ Real.exp (lam * R 0 b))
      refine (EventuallyEq.of_eq hbot).trans_le (Eventually.of_forall fun _ ↦ ?_)
      rw [probReal_univ, inv_one, one_smul, integral_stitchedCoin]
      have hcosh : 2⁻¹ * Real.exp (lam * R 0 true) + 2⁻¹ * Real.exp (lam * R 0 false) =
          Real.cosh lam := by
        simp [R, Real.cosh_eq]; ring
      rw [hcosh, one_mul]; exact Real.cosh_le_exp_half_sq lam
    | succ k =>
      rw [show (fun b ↦ Real.exp (lam * R (k + 1) b)) = fun _ ↦ (1 : ℝ) by ext b; simp [R]]
      refine (EventuallyEq.of_eq
        (condExp_const (μ := stitchedCoin) (stitchedRevealFiltration.le (k + 1))
          (1 : ℝ))).trans_le ?_
      refine Eventually.of_forall fun _ ↦ ?_
      simp only [one_mul, Real.one_le_exp_iff]; positivity
  have hsubg := measureReal_exists_abs_ge_stitchedSubgaussianBoundary_of_condExp_gated
    (P := stitchedCoin) (ℱ := stitchedRevealFiltration) (c := 1) (α := 2⁻¹) (by norm_num)
    hR_meas hI_meas (fun n ↦ Eventually.of_forall (hI_bool n))
    (fun _ _ ↦ Integrable.of_finite) hmgf
  have heb := measureReal_exists_abs_ge_stitchedSubgammaBoundary_of_abs_le
    (P := stitchedCoin) (ℱ := stitchedRevealFiltration) (B := 1) (α := 2⁻¹)
    zero_le_one (by norm_num) hR_meas (fun n ↦ Eventually.of_forall (hR_bd n))
    (fun _ ↦ stronglyMeasurable_const) hR_cond0 hI_meas
    (fun n ↦ Eventually.of_forall (hI_bool n))
  have hS₂_adp : StronglyAdapted stitchedRevealFiltration S₂ := fun n ↦ by
    cases n
    · exact stronglyMeasurable_const
    · exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
  have hV₂_adp : StronglyAdapted stitchedRevealFiltration V₂ := fun _ ↦ stronglyMeasurable_const
  have hnot : ¬ (stitchedCoin.real {b | ∃ n : ℕ,
      stitchedSubgaussianBoundary (V₂ n b) (4⁻¹ : ℝ) ≤ S₂ n b} ≤ 4⁻¹) := by
    intro hle
    have hlog2 : Real.log (Real.log 2) < 0 :=
      Real.log_neg log_two_pos' (Real.log_two_lt_d9.trans (by norm_num))
    have hlog25 : Real.log ((52 / 10 : ℝ) / (4⁻¹ : ℝ)) < 2 * (1.6094379126 : ℝ) := by
      have h1 := Real.log_le_log (by norm_num) (show (52 / 10 : ℝ) / (4⁻¹ : ℝ) ≤ 5 ^ (2 : ℕ) by
        norm_num)
      rw [Real.log_pow, Nat.cast_ofNat] at h1
      linarith [Real.log_five_lt_d9]
    have hbd_lt : stitchedSubgaussianBoundary (V₂ 1 true) (4⁻¹ : ℝ) < 5 := by
      rw [stitchedSubgaussianBoundary_def]
      have hv1 : max (V₂ 1 true) 1 = 1 := by norm_num [V₂]
      have hlog_lt : stitchedLog (V₂ 1 true) (4⁻¹ : ℝ) < 3 := by
        rw [stitchedLog_def, hv1, show (2 : ℝ) * 1 = 2 by norm_num]
        linarith
      have hsqrt_lt : Real.sqrt (max (V₂ 1 true) 1 * stitchedLog (V₂ 1 true) (4⁻¹ : ℝ)) < 2 := by
        rw [hv1, one_mul, Real.sqrt_lt' zero_lt_two]; linarith
      linarith
    have hsub : {true} ⊆ {b | ∃ n : ℕ, stitchedSubgaussianBoundary (V₂ n b) (4⁻¹ : ℝ) ≤ S₂ n b} :=
      fun b hb ↦ by
        rw [Set.mem_singleton_iff] at hb; subst hb
        exact ⟨1, hbd_lt.le.trans_eq (by norm_num [S₂])⟩
    have hmeas_ge : (2⁻¹ : ℝ) ≤
        stitchedCoin.real {b | ∃ n : ℕ, stitchedSubgaussianBoundary (V₂ n b) (4⁻¹ : ℝ) ≤ S₂ n b} :=
      (by simp [stitchedCoin] : stitchedCoin.real {true} = 2⁻¹) ▸
        measureReal_mono hsub (measure_ne_top stitchedCoin _)
    linarith
  exact ⟨inferInstance, stitchedCoin, stitchedRevealFiltration, R, I, S₂, V₂,
    inferInstance, by norm_num [R], hR_bd, hR_meas, hI_meas, hI_bool, hsubg, heb,
    hS₂_adp, hV₂_adp, fun _ ↦ rfl, fun _ ↦ rfl, hnot⟩

end Witnesses

end ProbabilityTheory
