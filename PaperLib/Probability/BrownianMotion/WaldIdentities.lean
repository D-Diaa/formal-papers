module

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Process.Stopping
public import TauCeti.Probability.BrownianMotion.Filtered

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Continuous-Time Bounded Optional Stopping and Wald's Identities for Brownian Motion

This module develops continuous-time bounded-horizon optional stopping (`t ∧ τ`), square-increment
orthogonality, and **Wald's first and second identities** for filtered real Brownian motion under
standard Lean axioms:

* $\mathbb{E}[W_{t \wedge \tau}] = 0$ and
  $\mathbb{E}[W_{t \wedge \tau}^2] = \mathbb{E}[t \wedge \tau]$ for every stopping time $\tau$ on
  an arbitrary filtration $\mathcal{F}$ (without requiring right continuity or completion of
  $\mathcal{F}$);
* $\mathbb{E}[(W_{t \wedge \tau} - W_{s \wedge \tau})^2] =
  \mathbb{E}[t \wedge \tau] - \mathbb{E}[s \wedge \tau]$ for $0 \le s \le t$;
* **Wald's first and second identities**: whenever $\mathbb{E}[\tau] < \infty$, one has
  $\tau < \infty$ almost surely, $W_\tau \in L^2(\mathbb{P})$, $\mathbb{E}[W_\tau] = 0$, and
  $\mathbb{E}[W_\tau^2] = \mathbb{E}[\tau]$;
* convenience specializations to `IsBrownianReal` in its natural filtration, together with the
  sharpness corollary $\mathbb{E}[\tau_a] = \infty$ for the first-passage time $\tau_a$ to level
  $a > 0$.

## Main declarations

* `ProbabilityTheory.stoppingTimeENNReal`, `ProbabilityTheory.stoppingTimeENNReal_def`,
  `ProbabilityTheory.stoppingTimeENNReal_top`, `ProbabilityTheory.stoppingTimeENNReal_coe`,
  `ProbabilityTheory.stoppingTimeENNReal_ofNNReal`, `ProbabilityTheory.stoppingTimeENNReal_zero`,
  `ProbabilityTheory.stoppingTimeENNReal_eq_top_iff`,
  `ProbabilityTheory.stoppingTimeENNReal_lt_top_iff`,
  `ProbabilityTheory.stoppingTimeENNReal_mono`, `ProbabilityTheory.stoppingTimeENNReal_min`,
  `ProbabilityTheory.measurable_stoppingTimeENNReal`:
  order-isomorphic extended-real valuation of a `WithTop ℝ≥0`-valued stopping time in `ℝ≥0∞`.
* `ProbabilityTheory.memLp_stoppedProcess_two`, `ProbabilityTheory.integrable_stoppedProcess`,
  `ProbabilityTheory.integral_stoppedProcess_eq_zero`,
  `ProbabilityTheory.integral_stoppedProcess_sq_eq`,
  `ProbabilityTheory.integral_sub_stoppedProcess_sq_eq`:
  bounded-horizon $L^2$ integrability, optional stopping, and increment variance identities for
  $W_{t \wedge \tau}$.
* `ProbabilityTheory.ae_lt_top_of_lintegral_stoppingTimeENNReal_lt_top`,
  `ProbabilityTheory.memLp_stoppedValue_two`, `ProbabilityTheory.integrable_stoppedValue`,
  `ProbabilityTheory.wald_first_identity`, `ProbabilityTheory.wald_second_identity`,
  `ProbabilityTheory.integrable_untopD_of_lintegral_stoppingTimeENNReal_lt_top`,
  `ProbabilityTheory.wald_second_identity_untopD`:
  Wald's first and second identities under finite expected stopping time.
* `ProbabilityTheory.IsBrownianReal.integral_stoppedProcess_eq_zero`,
  `ProbabilityTheory.IsBrownianReal.integral_stoppedProcess_sq_eq`,
  `ProbabilityTheory.IsBrownianReal.wald_first_identity`,
  `ProbabilityTheory.IsBrownianReal.wald_second_identity`,
  `ProbabilityTheory.IsBrownianReal.wald_second_identity_untopD`:
  natural-filtration convenience forms for `IsBrownianReal`.
* `ProbabilityTheory.lintegral_stoppingTimeENNReal_eq_top_of_integral_stoppedValue_ne_zero`,
  `ProbabilityTheory.lintegral_stoppingTimeENNReal_levelPassageTime_eq_top`:
  sharpness of finite expectation and infinite mean of positive-level Brownian hitting times.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Extended-Real Valuation of `WithTop ℝ≥0` Stopping Times -/

section StoppingTimeENNReal

/-- Canonical extended-nonnegative-real valuation of a `WithTop ℝ≥0`-valued stopping time,
mapping `⊤` to `⊤` and `(t : ℝ≥0)` to `(t : ℝ≥0∞)`. -/
def stoppingTimeENNReal (τ : WithTop ℝ≥0) : ℝ≥0∞ :=
  τ.recTopCoe ⊤ fun t ↦ (t : ℝ≥0∞)

/-- Definitional expansion of `stoppingTimeENNReal`. -/
theorem stoppingTimeENNReal_def (τ : WithTop ℝ≥0) :
    stoppingTimeENNReal τ = τ.recTopCoe ⊤ fun t ↦ (t : ℝ≥0∞) := by
  rfl

/-- Evaluation of `stoppingTimeENNReal` at `⊤`. -/
@[simp, grind =]
theorem stoppingTimeENNReal_top : stoppingTimeENNReal ⊤ = ⊤ := by
  rfl

/-- Evaluation of `stoppingTimeENNReal` at a finite time `(t : ℝ≥0)`. -/
@[grind =]
theorem stoppingTimeENNReal_coe (t : ℝ≥0) :
    stoppingTimeENNReal (t : WithTop ℝ≥0) = (t : ℝ≥0∞) := by
  rfl

/-- Simp-normal-form evaluation of `stoppingTimeENNReal` at `ENNReal.ofNNReal t`. -/
@[simp]
theorem stoppingTimeENNReal_ofNNReal (t : ℝ≥0) :
    stoppingTimeENNReal (ENNReal.ofNNReal t) = (t : ℝ≥0∞) := by
  rfl

/-- Evaluation of `stoppingTimeENNReal` at `0`. -/
@[simp]
theorem stoppingTimeENNReal_zero : stoppingTimeENNReal 0 = 0 := by
  rfl

/-- `stoppingTimeENNReal τ` equals `⊤` if and only if `τ = ⊤`. -/
@[simp]
theorem stoppingTimeENNReal_eq_top_iff {τ : WithTop ℝ≥0} :
    stoppingTimeENNReal τ = ⊤ ↔ τ = ⊤ := by
  cases τ with
  | top => simp
  | coe r =>
    rw [stoppingTimeENNReal_coe]
    exact ⟨fun h ↦ (ENNReal.coe_ne_top h).elim, fun h ↦ (WithTop.coe_ne_top h).elim⟩

/-- `stoppingTimeENNReal τ` is strictly less than `⊤` if and only if `τ < ⊤`. -/
@[simp]
theorem stoppingTimeENNReal_lt_top_iff {τ : WithTop ℝ≥0} :
    stoppingTimeENNReal τ < ⊤ ↔ τ < ⊤ := by
  cases τ with
  | top => simp
  | coe r =>
    rw [stoppingTimeENNReal_coe]
    exact ⟨fun _ ↦ WithTop.coe_lt_top r, fun _ ↦ ENNReal.coe_lt_top⟩

private def stoppingTimeENNRealOrderIso : WithTop ℝ≥0 ≃o ℝ≥0∞ where
  toFun := stoppingTimeENNReal
  invFun x := x.recTopCoe ⊤ fun t ↦ (t : WithTop ℝ≥0)
  left_inv τ := by cases τ <;> rfl
  right_inv x := by cases x using ENNReal.recTopCoe <;> rfl
  map_rel_iff' {a b} := by
    change stoppingTimeENNReal a ≤ stoppingTimeENNReal b ↔ a ≤ b
    cases a with
    | top =>
      cases b with
      | top => simp
      | coe s =>
        rw [stoppingTimeENNReal_top, stoppingTimeENNReal_coe]
        exact ⟨fun h ↦ (ENNReal.coe_ne_top (top_le_iff.mp h)).elim,
          fun h ↦ (WithTop.coe_ne_top (top_le_iff.mp h)).elim⟩
    | coe r =>
      cases b with
      | top =>
        rw [stoppingTimeENNReal_coe, stoppingTimeENNReal_top]
        exact ⟨fun _ ↦ le_top, fun _ ↦ le_top⟩
      | coe s =>
        rw [stoppingTimeENNReal_coe, stoppingTimeENNReal_coe, ENNReal.coe_le_coe,
          WithTop.coe_le_coe]

/-- Monotonicity of `stoppingTimeENNReal`. -/
theorem stoppingTimeENNReal_mono : Monotone stoppingTimeENNReal :=
  stoppingTimeENNRealOrderIso.monotone

/-- `stoppingTimeENNReal` commutes with binary minima. -/
theorem stoppingTimeENNReal_min (σ τ : WithTop ℝ≥0) :
    stoppingTimeENNReal (min σ τ) = min (stoppingTimeENNReal σ) (stoppingTimeENNReal τ) := by
  rcases le_total σ τ with h | h
  · rw [min_eq_left h, min_eq_left (stoppingTimeENNReal_mono h)]
  · rw [min_eq_right h, min_eq_right (stoppingTimeENNReal_mono h)]

/-- Borel measurability of `stoppingTimeENNReal`. -/
theorem measurable_stoppingTimeENNReal : Measurable stoppingTimeENNReal :=
  stoppingTimeENNRealOrderIso.toHomeomorph.continuous.measurable

end StoppingTimeENNReal

/-! ### 2. Bounded-Horizon Optional Stopping (`t ∧ τ`) -/

section BoundedStopping

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

private def runningAbsEnvelope (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  sSup ((fun t ↦ |W t ω|) '' Icc 0 T)

private lemma memLp_runningAbsEnvelope_two (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) (T : ℝ≥0) :
    MemLp (runningAbsEnvelope W T) 2 P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  exact hW.martingale.memLp_sSup_abs_Icc hcont T (hW.memLp_eval T ENNReal.ofNat_ne_top)

private lemma norm_eval_le_runningAbsEnvelope {ω : Ω} (hcont : Continuous (W · ω))
    {T u : ℝ≥0} (hu : u ≤ T) :
    ‖W u ω‖ ≤ runningAbsEnvelope W T ω := by
  rw [Real.norm_eq_abs]
  exact le_csSup (isCompact_Icc.image hcont.abs).bddAbove (mem_image_of_mem _ ⟨zero_le, hu⟩)

private lemma untopA_min_le (t : ℝ≥0) (x : WithTop ℝ≥0) :
    (min (t : WithTop ℝ≥0) x).untopA ≤ t ∧
      (min (t : WithTop ℝ≥0) x).untopA = (min (t : WithTop ℝ≥0) x).untopD 0 := by
  cases x with
  | top =>
    rw [min_top_right]
    exact ⟨le_rfl, rfl⟩
  | coe r =>
    have h : min (t : WithTop ℝ≥0) (r : WithTop ℝ≥0) = ((min t r : ℝ≥0) : WithTop ℝ≥0) := rfl
    rw [h]
    exact ⟨min_le_left t r, rfl⟩

private lemma stoppedProcess_eval_eq_untopD (X : ℝ≥0 → Ω → ℝ) (σ : Ω → WithTop ℝ≥0)
    (t : ℝ≥0) (ω : Ω) :
    stoppedProcess X σ t ω = X ((min (t : WithTop ℝ≥0) (σ ω)).untopD 0) ω := by
  simp only [stoppedProcess, (untopA_min_le t (σ ω)).2]

private lemma ae_norm_stoppedProcess_le_envelope
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) (σ : Ω → WithTop ℝ≥0) {s T : ℝ≥0} (hsT : s ≤ T) :
    ∀ᵐ ω ∂P, ‖stoppedProcess W σ s ω‖ ≤ runningAbsEnvelope W T ω := by
  filter_upwards [hcont] with ω hω
  rw [stoppedProcess_eval_eq_untopD]
  have hle : (min (s : WithTop ℝ≥0) (σ ω)).untopD 0 ≤ T := by
    rw [← (untopA_min_le s (σ ω)).2]
    exact (untopA_min_le s (σ ω)).1.trans hsT
  exact norm_eval_le_runningAbsEnvelope hω hle

private lemma martingale_stoppedProcess_dyadicCeilTime [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) (hτ : IsStoppingTime ℱ τ) (n : ℕ) :
    Martingale (stoppedProcess M (fun ω ↦ TauCeti.dyadicCeilTime n (τ ω))) ℱ P :=
  hM.stoppedProcess_of_countable_range (hτ.dyadicCeilTime n)
    (TauCeti.countable_range_dyadicCeilTime τ n)

private lemma ae_tendsto_stoppedProcess_dyadicCeilTime
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ stoppedProcess W (fun ω' ↦ TauCeti.dyadicCeilTime n (τ ω')) t ω)
      atTop (𝓝 (stoppedProcess W τ t ω)) := by
  filter_upwards [hcont] with ω hω
  exact TauCeti.tendsto_stoppedProcess_dyadicCeilTime W τ t ω hω.continuousWithinAt

private lemma measurable_untopD_real :
    Measurable fun x : WithTop ℝ≥0 ↦ ((x.untopD 0 : ℝ≥0) : ℝ) := by
  have heq : (fun x : WithTop ℝ≥0 ↦ ((x.untopD 0 : ℝ≥0) : ℝ)) =
      fun x ↦ (stoppingTimeENNReal x).toReal := by
    ext x; cases x <;> rfl
  exact heq ▸ ENNReal.measurable_toReal.comp measurable_stoppingTimeENNReal

private lemma integral_martingale_eq_integral_zero [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) (t : ℝ≥0) :
    ∫ ω, M t ω ∂P = ∫ ω, M 0 ω ∂P := by
  calc
    ∫ ω, M t ω ∂P = ∫ ω, P[M t | ℱ 0] ω ∂P := (integral_condExp (ℱ.le 0)).symm
    _ = ∫ ω, M 0 ω ∂P := integral_congr_ae (hM.condExp_ae_eq zero_le)

/-- At any deterministic horizon `t : ℝ≥0`, the stopped Brownian process `W_{t ∧ τ}` belongs to
`L²(P)` for an arbitrary stopping time `τ` on `ℱ`. -/
theorem memLp_stoppedProcess_two (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) :
    MemLp (stoppedProcess W τ t) 2 P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have haesm : AEStronglyMeasurable (stoppedProcess W τ t) P :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ ((martingale_stoppedProcess_dyadicCeilTime hW.martingale hτ n).integrable
        t).aestronglyMeasurable)
      (ae_tendsto_stoppedProcess_dyadicCeilTime hcont τ t)
  exact (memLp_runningAbsEnvelope_two hW hcont t).mono' haesm
    (ae_norm_stoppedProcess_le_envelope hcont τ le_rfl)

/-- At any deterministic horizon `t : ℝ≥0`, the stopped Brownian process `W_{t ∧ τ}` is Bochner
integrable. -/
theorem integrable_stoppedProcess (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) :
    Integrable (stoppedProcess W τ t) P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  exact (memLp_stoppedProcess_two hW hcont hτ t).integrable one_le_two

/-- **Bounded-horizon optional stopping for Brownian motion**: for every stopping time `τ` and
every deterministic horizon `t ≥ 0`, `𝔼[W_{t ∧ τ}] = 0`. -/
theorem integral_stoppedProcess_eq_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) :
    ∫ ω, stoppedProcess W τ t ω ∂P = 0 := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hMn := martingale_stoppedProcess_dyadicCeilTime hW.martingale hτ
  have hint0 : ∀ n,
      ∫ ω, stoppedProcess W (fun ω' ↦ TauCeti.dyadicCeilTime n (τ ω')) t ω ∂P = 0 := by
    intro n
    rw [integral_martingale_eq_integral_zero (hMn n) t]
    have h0 : stoppedProcess W (fun ω' ↦ TauCeti.dyadicCeilTime n (τ ω')) 0 =ᵐ[P] 0 := by
      filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
      simpa [stoppedProcess_eval_eq_untopD] using hω
    simpa using integral_congr_ae h0
  have hdct := tendsto_integral_of_dominated_convergence (runningAbsEnvelope W t)
    (fun n ↦ ((hMn n).integrable t).aestronglyMeasurable)
    ((memLp_runningAbsEnvelope_two hW hcont t).integrable one_le_two)
    (fun n ↦ ae_norm_stoppedProcess_le_envelope hcont _ le_rfl)
    (ae_tendsto_stoppedProcess_dyadicCeilTime hcont τ t)
  exact tendsto_nhds_unique hdct (by simp [hint0])

private lemma integrable_min_untopD [IsFiniteMeasure P] (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) :
    Integrable (fun ω ↦ (((min (t : WithTop ℝ≥0) (τ ω)).untopD 0 : ℝ≥0) : ℝ)) P := by
  refine Integrable.of_bound
    (measurable_untopD_real.comp (measurable_const.min hτ.measurable')).aestronglyMeasurable
    (t : ℝ) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
  exact_mod_cast (untopA_min_le t (τ ω)).2 ▸ (untopA_min_le t (τ ω)).1

/-- **Bounded-horizon quadratic identity for Brownian motion**: for every stopping time `τ` and
every deterministic horizon `t ≥ 0`, `𝔼[W_{t ∧ τ}²] = 𝔼[t ∧ τ]`. -/
theorem integral_stoppedProcess_sq_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) :
    ∫ ω, (stoppedProcess W τ t ω) ^ 2 ∂P =
      ∫ ω, (((min (t : WithTop ℝ≥0) (τ ω)).untopD 0 : ℝ≥0) : ℝ) ∂P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  let Q : ℝ≥0 → Ω → ℝ := fun s ω ↦ W s ω ^ 2 - (s : ℝ)
  let τn : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ TauCeti.dyadicCeilTime n (τ ω)
  have hQn := martingale_stoppedProcess_dyadicCeilTime hW.martingale_sq_sub hτ
  have hint0 : ∀ n, ∫ ω, stoppedProcess Q (τn n) t ω ∂P = 0 := by
    intro n
    rw [integral_martingale_eq_integral_zero (hQn n) t]
    have h0 : stoppedProcess Q (τn n) 0 =ᵐ[P] 0 := by
      filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
      simp [Q, stoppedProcess_eval_eq_untopD, hω]
    simpa using integral_congr_ae h0
  let dom : Ω → ℝ := fun ω ↦ runningAbsEnvelope W t ω ^ 2 + (t : ℝ)
  have hdom_int : Integrable dom P :=
    (memLp_runningAbsEnvelope_two hW hcont t).integrable_sq.add (integrable_const (t : ℝ))
  have hdom : ∀ n, ∀ᵐ ω ∂P, ‖stoppedProcess Q (τn n) t ω‖ ≤ dom ω := by
    intro n
    filter_upwards [ae_norm_stoppedProcess_le_envelope hcont (τn n) le_rfl] with ω hω
    have hle_t : (((min (t : WithTop ℝ≥0) (τn n ω)).untopD 0 : ℝ≥0) : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast (untopA_min_le t (τn n ω)).2 ▸ (untopA_min_le t (τn n ω)).1
    have hsq : (stoppedProcess W (τn n) t ω) ^ 2 ≤ runningAbsEnvelope W t ω ^ 2 := by
      have habs : |stoppedProcess W (τn n) t ω| ≤ runningAbsEnvelope W t ω := by
        simpa [Real.norm_eq_abs] using hω
      nlinarith [abs_nonneg (stoppedProcess W (τn n) t ω), sq_abs (stoppedProcess W (τn n) t ω)]
    have hq_eq : stoppedProcess Q (τn n) t ω =
        (stoppedProcess W (τn n) t ω) ^ 2 -
          (((min (t : WithTop ℝ≥0) (τn n ω)).untopD 0 : ℝ≥0) : ℝ) := by
      simp [Q, stoppedProcess_eval_eq_untopD]
    rw [hq_eq, Real.norm_eq_abs]
    exact (abs_sub _ _).trans <| by
      rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (NNReal.coe_nonneg _)]
      exact add_le_add hsq hle_t
  have htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ stoppedProcess Q (τn n) t ω)
      atTop (𝓝 ((stoppedProcess W τ t ω) ^ 2 -
        (((min (t : WithTop ℝ≥0) (τ ω)).untopD 0 : ℝ≥0) : ℝ))) := by
    filter_upwards [hcont] with ω hω
    have hQcont : Continuous fun u : ℝ≥0 ↦ Q u ω := (hω.pow 2).sub NNReal.continuous_coe
    simpa [Q, stoppedProcess_eval_eq_untopD] using
      TauCeti.tendsto_stoppedProcess_dyadicCeilTime Q τ t ω hQcont.continuousWithinAt
  have hdct := tendsto_integral_of_dominated_convergence dom
    (fun n ↦ ((hQn n).integrable t).aestronglyMeasurable) hdom_int hdom htend
  have hsub_zero : ∫ ω, ((stoppedProcess W τ t ω) ^ 2 -
      (((min (t : WithTop ℝ≥0) (τ ω)).untopD 0 : ℝ≥0) : ℝ)) ∂P = 0 :=
    tendsto_nhds_unique hdct (tendsto_const_nhds.congr fun n ↦ (hint0 n).symm)
  rw [integral_sub (memLp_stoppedProcess_two hW hcont hτ t).integrable_sq
    (integrable_min_untopD hτ t)] at hsub_zero
  exact sub_eq_zero.mp hsub_zero

private lemma integral_martingale_sub_sq [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) {s t : ℝ≥0} (hst : s ≤ t)
    (hMs : MemLp (M s) 2 P) (hMt : MemLp (M t) 2 P) :
    ∫ ω, (M t ω - M s ω) ^ 2 ∂P = ∫ ω, (M t ω) ^ 2 ∂P - ∫ ω, (M s ω) ^ 2 ∂P := by
  have hD : MemLp (M t - M s) 2 P := hMt.sub hMs
  have hD_int : Integrable (M t - M s) P := hD.integrable one_le_two
  have hmul_int : Integrable (M s * (M t - M s)) P := hMs.integrable_mul hD
  have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ s)
    (hM.stronglyAdapted s) hmul_int hD_int
  have hcond_sub : P[M t - M s | ℱ s] =ᵐ[P] 0 := by
    have hlin := condExp_sub (m := ℱ s) (hM.integrable t) (hM.integrable s)
    have hself := condExp_of_stronglyMeasurable (ℱ.le s) (hM.stronglyAdapted s) (hM.integrable s)
    filter_upwards [hlin, hM.condExp_ae_eq hst] with ω h1 h2
    simp only [Pi.sub_apply, Pi.zero_apply] at h1 ⊢
    rw [h1, h2, hself]; ring
  have hcross_ae : P[M s * (M t - M s) | ℱ s] =ᵐ[P] 0 := by
    filter_upwards [hpull, hcond_sub] with ω hp hz
    simp only [Pi.mul_apply, Pi.zero_apply] at hp hz ⊢
    rw [hp, hz, mul_zero]
  have hcross : ∫ ω, M s ω * (M t ω - M s ω) ∂P = 0 := by
    calc
      ∫ ω, M s ω * (M t ω - M s ω) ∂P = ∫ ω, P[M s * (M t - M s) | ℱ s] ω ∂P :=
        (integral_condExp (ℱ.le s)).symm
      _ = 0 := by simpa using integral_congr_ae hcross_ae
  have h1 : Integrable (fun ω ↦ (M t ω) ^ 2 - (M s ω) ^ 2) P :=
    Integrable.sub hMt.integrable_sq hMs.integrable_sq
  have h2 : Integrable (fun ω ↦ 2 * (M s ω * (M t ω - M s ω))) P :=
    Integrable.const_mul hmul_int 2
  calc
    ∫ ω, (M t ω - M s ω) ^ 2 ∂P
      = ∫ ω, (((M t ω) ^ 2 - (M s ω) ^ 2) - 2 * (M s ω * (M t ω - M s ω))) ∂P :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    _ = ∫ ω, ((M t ω) ^ 2 - (M s ω) ^ 2) ∂P -
          ∫ ω, 2 * (M s ω * (M t ω - M s ω)) ∂P := integral_sub h1 h2
    _ = ∫ ω, (M t ω) ^ 2 ∂P - ∫ ω, (M s ω) ^ 2 ∂P := by
        rw [integral_sub hMt.integrable_sq hMs.integrable_sq, integral_const_mul, hcross,
          mul_zero, sub_zero]

/-- **Stopped increment variance identity**: for `0 ≤ s ≤ t` and any stopping time `τ`,
`𝔼[(W_{t ∧ τ} - W_{s ∧ τ})²] = 𝔼[t ∧ τ] - 𝔼[s ∧ τ]`. -/
theorem integral_sub_stoppedProcess_sq_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) (hτ : IsStoppingTime ℱ τ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (stoppedProcess W τ t ω - stoppedProcess W τ s ω) ^ 2 ∂P =
      ∫ ω, (((min (t : WithTop ℝ≥0) (τ ω)).untopD 0 : ℝ≥0) : ℝ) ∂P -
        ∫ ω, (((min (s : WithTop ℝ≥0) (τ ω)).untopD 0 : ℝ≥0) : ℝ) ∂P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  let τn : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ TauCeti.dyadicCeilTime n (τ ω)
  have hMn := martingale_stoppedProcess_dyadicCeilTime hW.martingale hτ
  have hL2 : ∀ n (u : ℝ≥0), u ≤ t → MemLp (stoppedProcess W (τn n) u) 2 P := fun n u hut ↦
    (memLp_runningAbsEnvelope_two hW hcont t).mono'
      (((hMn n).integrable u).aestronglyMeasurable)
      (ae_norm_stoppedProcess_le_envelope hcont (τn n) hut)
  have horth : ∀ n, ∫ ω, (stoppedProcess W (τn n) t ω - stoppedProcess W (τn n) s ω) ^ 2 ∂P =
      ∫ ω, (stoppedProcess W (τn n) t ω) ^ 2 ∂P -
        ∫ ω, (stoppedProcess W (τn n) s ω) ^ 2 ∂P :=
    fun n ↦ integral_martingale_sub_sq (hMn n) hst (hL2 n s hst) (hL2 n t le_rfl)
  have hdom_sq : Integrable (fun ω ↦ runningAbsEnvelope W t ω ^ 2) P :=
    (memLp_runningAbsEnvelope_two hW hcont t).integrable_sq
  have htend_u : ∀ u : ℝ≥0, u ≤ t →
      Tendsto (fun n ↦ ∫ ω, (stoppedProcess W (τn n) u ω) ^ 2 ∂P) atTop
        (𝓝 (∫ ω, (stoppedProcess W τ u ω) ^ 2 ∂P)) := by
    intro u hut
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ runningAbsEnvelope W t ω ^ 2)
      (fun n ↦ (hL2 n u hut).integrable_sq.aestronglyMeasurable) hdom_sq (fun n ↦ ?_)
      ((ae_tendsto_stoppedProcess_dyadicCeilTime hcont τ u).mono fun _ h ↦ h.pow 2)
    filter_upwards [ae_norm_stoppedProcess_le_envelope hcont (τn n) hut] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have habs : |stoppedProcess W (τn n) u ω| ≤ runningAbsEnvelope W t ω := by
      simpa [Real.norm_eq_abs] using hω
    nlinarith [abs_nonneg (stoppedProcess W (τn n) u ω), sq_abs (stoppedProcess W (τn n) u ω)]
  have htend_diff : Tendsto
      (fun n ↦ ∫ ω, (stoppedProcess W (τn n) t ω - stoppedProcess W (τn n) s ω) ^ 2 ∂P) atTop
      (𝓝 (∫ ω, (stoppedProcess W τ t ω - stoppedProcess W τ s ω) ^ 2 ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ 4 * runningAbsEnvelope W t ω ^ 2)
      (fun n ↦ ((hL2 n t le_rfl).sub (hL2 n s hst)).integrable_sq.aestronglyMeasurable)
      (hdom_sq.const_mul 4) (fun n ↦ ?_)
      (((ae_tendsto_stoppedProcess_dyadicCeilTime hcont τ t).and
        (ae_tendsto_stoppedProcess_dyadicCeilTime hcont τ s)).mono fun _ h ↦ (h.1.sub h.2).pow 2)
    filter_upwards [ae_norm_stoppedProcess_le_envelope hcont (τn n) le_rfl,
      ae_norm_stoppedProcess_le_envelope hcont (τn n) hst] with ω hωt hωs
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have ht_abs : |stoppedProcess W (τn n) t ω| ≤ runningAbsEnvelope W t ω := by
      simpa [Real.norm_eq_abs] using hωt
    have hs_abs : |stoppedProcess W (τn n) s ω| ≤ runningAbsEnvelope W t ω := by
      simpa [Real.norm_eq_abs] using hωs
    have hsub_abs : |stoppedProcess W (τn n) t ω - stoppedProcess W (τn n) s ω| ≤
        2 * runningAbsEnvelope W t ω := by
      linarith [abs_sub (stoppedProcess W (τn n) t ω) (stoppedProcess W (τn n) s ω)]
    nlinarith [abs_nonneg (stoppedProcess W (τn n) t ω - stoppedProcess W (τn n) s ω),
      sq_abs (stoppedProcess W (τn n) t ω - stoppedProcess W (τn n) s ω)]
  have heq_sq : ∫ ω, (stoppedProcess W τ t ω - stoppedProcess W τ s ω) ^ 2 ∂P =
      ∫ ω, (stoppedProcess W τ t ω) ^ 2 ∂P - ∫ ω, (stoppedProcess W τ s ω) ^ 2 ∂P := by
    refine tendsto_nhds_unique htend_diff ?_
    simpa [horth] using (htend_u t le_rfl).sub (htend_u s hst)
  rw [heq_sq, integral_stoppedProcess_sq_eq hW hcont hτ t,
    integral_stoppedProcess_sq_eq hW hcont hτ s]

end BoundedStopping

/-! ### 3. Wald's First and Second Identities under Finite Mean Stopping Time -/

section WaldIdentities

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

/-- Any stopping time with finite extended-real expectation is almost surely finite. -/
theorem ae_lt_top_of_lintegral_stoppingTimeENNReal_lt_top (hτ : IsStoppingTime ℱ τ)
    (hτ_int : ∫⁻ ω, stoppingTimeENNReal (τ ω) ∂P < ⊤) :
    ∀ᵐ ω ∂P, τ ω < ⊤ := by
  filter_upwards [ae_lt_top (measurable_stoppingTimeENNReal.comp hτ.measurable') hτ_int.ne]
    with ω hω
  exact stoppingTimeENNReal_lt_top_iff.mp hω

private lemma norm_toLp_two_sq {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ‖hf.toLp f‖ ^ 2 = ∫ ω, f ω ^ 2 ∂P := by
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat]
  have hnonneg : 0 ≤ ∫ ω, ‖f ω‖ ^ (2 : ℝ) ∂P :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg _), ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul hnonneg]
  norm_num

private lemma tendsto_integral_min_nat_stoppingTime [IsProbabilityMeasure P]
    (hτ : IsStoppingTime ℱ τ) (hτ_int : ∫⁻ ω, stoppingTimeENNReal (τ ω) ∂P < ⊤) :
    Tendsto (fun k : ℕ ↦ ∫ ω, (((min ((k : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopD 0 : ℝ≥0) : ℝ) ∂P)
      atTop (𝓝 (∫⁻ ω, stoppingTimeENNReal (τ ω) ∂P).toReal) := by
  let g : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ min (k : ℝ≥0∞) (stoppingTimeENNReal (τ ω))
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦
    measurable_const.min (measurable_stoppingTimeENNReal.comp hτ.measurable')
  have hg_mono : ∀ ω, Monotone fun k ↦ g k ω := fun ω m k hmk ↦
    min_le_min_right _ (Nat.cast_le.mpr hmk)
  have hg_iSup : ∀ ω, (⨆ k : ℕ, g k ω) = stoppingTimeENNReal (τ ω) := by
    intro ω
    refine le_antisymm (iSup_le fun k ↦ min_le_right _ _) ?_
    cases h : stoppingTimeENNReal (τ ω) using ENNReal.recTopCoe with
    | top =>
      rw [← ENNReal.iSup_natCast]
      exact iSup_mono fun k ↦ by simp [g, h]
    | coe r =>
      have hr : (r : ℝ≥0∞) ≤ (⌈r⌉₊ : ℝ≥0∞) := by exact_mod_cast Nat.le_ceil r
      calc
        (r : ℝ≥0∞) = min (⌈r⌉₊ : ℝ≥0∞) (r : ℝ≥0∞) := (min_eq_right hr).symm
        _ = g ⌈r⌉₊ ω := by simp [g, h]
        _ ≤ ⨆ k : ℕ, g k ω := le_iSup (fun k ↦ g k ω) ⌈r⌉₊
  have hlint_iSup : (⨆ k : ℕ, ∫⁻ ω, g k ω ∂P) = ∫⁻ ω, stoppingTimeENNReal (τ ω) ∂P := by
    rw [← lintegral_iSup hg_meas (fun m k hmk ω ↦ hg_mono ω hmk)]
    exact lintegral_congr hg_iSup
  have hlint_mono : Monotone fun k : ℕ ↦ ∫⁻ ω, g k ω ∂P := fun m k hmk ↦
    lintegral_mono fun ω ↦ hg_mono ω hmk
  have htend_enn : Tendsto (fun k : ℕ ↦ ∫⁻ ω, g k ω ∂P) atTop
      (𝓝 (∫⁻ ω, stoppingTimeENNReal (τ ω) ∂P)) := by
    rw [← hlint_iSup]
    exact tendsto_atTop_iSup hlint_mono
  have heq_k : ∀ k : ℕ,
      ∫ ω, (((min ((k : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopD 0 : ℝ≥0) : ℝ) ∂P =
        (∫⁻ ω, g k ω ∂P).toReal := by
    intro k
    have hint := integrable_min_untopD (P := P) hτ (k : ℝ≥0)
    have hofReal : ENNReal.ofReal
        (∫ ω, (((min ((k : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopD 0 : ℝ≥0) : ℝ) ∂P) =
          ∫⁻ ω, g k ω ∂P := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)]
      refine lintegral_congr fun ω ↦ ?_
      cases h : τ ω with
      | top =>
        rw [min_top_right, WithTop.untopD_coe, ENNReal.ofReal_coe_nnreal]
        simp [g, h]
      | coe r =>
        have hmin : min ((k : ℝ≥0) : WithTop ℝ≥0) (r : WithTop ℝ≥0) =
            ((min (k : ℝ≥0) r : ℝ≥0) : WithTop ℝ≥0) := rfl
        rw [hmin, WithTop.untopD_coe, ENNReal.ofReal_coe_nnreal]
        simp [g, h]
    have hnonneg : 0 ≤ ∫ ω, (((min ((k : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopD 0 : ℝ≥0) : ℝ) ∂P :=
      integral_nonneg fun _ ↦ NNReal.coe_nonneg _
    have htr := congrArg ENNReal.toReal hofReal
    rwa [ENNReal.toReal_ofReal hnonneg] at htr
  exact ((ENNReal.continuousAt_toReal hτ_int.ne).tendsto.comp htend_enn).congr fun k ↦
    (heq_k k).symm

private lemma exists_tendsto_toLp_stoppedValue (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) (hτ : IsStoppingTime ℱ τ)
    (hτ_int : ∫⁻ ω, stoppingTimeENNReal (τ ω) ∂P < ⊤) :
    ∃ hZ : MemLp (stoppedValue W τ) 2 P,
      Tendsto (fun k : ℕ ↦ (memLp_stoppedProcess_two hW hcont hτ (k : ℝ≥0)).toLp
        (stoppedProcess W τ (k : ℝ≥0))) atTop (𝓝 (hZ.toLp (stoppedValue W τ))) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  let hLk : ∀ k : ℕ, MemLp (stoppedProcess W τ (k : ℝ≥0)) 2 P :=
    fun k ↦ memLp_stoppedProcess_two hW hcont hτ (k : ℝ≥0)
  let L : ℕ → Lp ℝ 2 P := fun k ↦ (hLk k).toLp (stoppedProcess W τ (k : ℝ≥0))
  let a : ℕ → ℝ := fun k ↦
    ∫ ω, (((min ((k : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopD 0 : ℝ≥0) : ℝ) ∂P
  have ha_tend : Tendsto a atTop (𝓝 (∫⁻ ω, stoppingTimeENNReal (τ ω) ∂P).toReal) :=
    tendsto_integral_min_nat_stoppingTime hτ hτ_int
  have hdist_sq : ∀ {m k : ℕ}, m ≤ k → dist (L k) (L m) ^ 2 = a k - a m := by
    intro m k hmk
    rw [dist_eq_norm, ← MemLp.toLp_sub (hLk k) (hLk m),
      norm_toLp_two_sq ((hLk k).sub (hLk m))]
    exact integral_sub_stoppedProcess_sq_eq hW hcont hτ (Nat.cast_le.mpr hmk)
  have hL_cauchy : CauchySeq L := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha_tend.cauchySeq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have hsq_lt : dist (L m) (L k) ^ 2 < ε ^ 2 := by
      rcases le_total m k with hmk | hkm
      · rw [dist_comm, hdist_sq hmk]
        have hkm' := hN k hk m hm
        rw [Real.dist_eq] at hkm'
        exact (le_abs_self _).trans_lt hkm'
      · rw [hdist_sq hkm]
        have hmk' := hN m hm k hk
        rw [Real.dist_eq] at hmk'
        exact (le_abs_self _).trans_lt hmk'
    nlinarith [dist_nonneg (x := L m) (y := L k)]
  obtain ⟨Z, hZ_lim⟩ := cauchySeq_tendsto_of_complete hL_cauchy
  have hinMeas : TendstoInMeasure P (fun k ↦ (L k : Ω → ℝ)) atTop (Z : Ω → ℝ) :=
    tendstoInMeasure_of_tendsto_Lp hZ_lim
  obtain ⟨ns, hns_mono, hns_ae⟩ := hinMeas.exists_seq_tendsto_ae
  have hL_coe : ∀ᵐ ω ∂P, ∀ k : ℕ, (L k : Ω → ℝ) ω = stoppedProcess W τ (k : ℝ≥0) ω :=
    ae_all_iff.mpr fun k ↦ (hLk k).coeFn_toLp
  have hZ_eq : (Z : Ω → ℝ) =ᵐ[P] stoppedValue W τ := by
    filter_upwards [hns_ae, hL_coe,
      ae_lt_top_of_lintegral_stoppingTimeENNReal_lt_top hτ hτ_int] with ω hlim hcoe hfin
    have hev : ∀ᶠ j in atTop, stoppedProcess W τ (ns j : ℝ≥0) ω = stoppedValue W τ ω := by
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
      filter_upwards [hns_mono.tendsto_atTop.eventually_ge_atTop ⌈r⌉₊] with j hj
      have hrj : (r : WithTop ℝ≥0) ≤ ((ns j : ℝ≥0) : WithTop ℝ≥0) := by
        exact_mod_cast (Nat.le_ceil r).trans (by exact_mod_cast hj)
      simp only [stoppedProcess, stoppedValue, ← hr, min_eq_right hrj]
    have hlim' : Tendsto (fun j ↦ (L (ns j) : Ω → ℝ) ω) atTop (𝓝 (stoppedValue W τ ω)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with j hj
      rw [hcoe (ns j), hj]
    exact tendsto_nhds_unique hlim hlim'
  refine ⟨(Lp.memLp Z).ae_eq hZ_eq, ?_⟩
  convert hZ_lim using 2
  rw [Lp.ext_iff]
  exact ((Lp.memLp Z).ae_eq hZ_eq).coeFn_toLp.trans hZ_eq.symm

/-- Whenever `𝔼[τ] < ∞`, the stopped Brownian value `W_τ` belongs to `L²(P)`. -/
theorem memLp_stoppedValue_two (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) (hτ : IsStoppingTime ℱ τ)
    (hτ_int : ∫⁻ ω, stoppingTimeENNReal (τ ω) ∂P < ⊤) :
    MemLp (stoppedValue W τ) 2 P :=
  (exists_tendsto_toLp_stoppedValue hW hcont hτ hτ_int).choose

/-- Whenever `𝔼[τ] < ∞`, the stopped Brownian value `W_τ` is Bochner integrable. -/
theorem integrable_stoppedValue (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) (hτ : IsStoppingTime ℱ τ)
    (hτ_int : ∫⁻ ω, stoppingTimeENNReal (τ ω) ∂P < ⊤) :
    Integrable (stoppedValue W τ) P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  exact (memLp_stoppedValue_two hW hcont hτ hτ_int).integrable one_le_two

/-- **Wald's first identity for Brownian motion**: for any stopping time `τ` with `𝔼[τ] < ∞`,
`𝔼[W_τ] = 0`. -/
theorem wald_first_identity (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) (hτ : IsStoppingTime ℱ τ)
    (hτ_int : ∫⁻ ω, stoppingTimeENNReal (τ ω) ∂P < ⊤) :
    ∫ ω, stoppedValue W τ ω ∂P = 0 := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hZ, hZ_lim⟩ := exists_tendsto_toLp_stoppedValue hW hcont hτ hτ_int
  let hLk : ∀ k : ℕ, MemLp (stoppedProcess W τ (k : ℝ≥0)) 2 P :=
    fun k ↦ memLp_stoppedProcess_two hW hcont hτ (k : ℝ≥0)
  have hnorm_tend : Tendsto
      (fun k : ℕ ↦ ‖(hLk k).toLp (stoppedProcess W τ (k : ℝ≥0)) - hZ.toLp (stoppedValue W τ)‖)
      atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hZ_lim
  refine tendsto_nhds_unique (l := atTop)
    (f := fun k : ℕ ↦ ∫ ω, stoppedProcess W τ (k : ℝ≥0) ω ∂P) ?_
    (by simp [integral_stoppedProcess_eq_zero hW hcont hτ])
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hnorm_tend.eventually (gt_mem_nhds hε)] with k hk
  rw [Real.dist_eq, ← integral_sub ((hLk k).integrable one_le_two) (hZ.integrable one_le_two)]
  have hL1_le_L2 : ∫ ω, ‖stoppedProcess W τ (k : ℝ≥0) ω - stoppedValue W τ ω‖ ∂P ≤
      ‖(hLk k).toLp (stoppedProcess W τ (k : ℝ≥0)) - hZ.toLp (stoppedValue W τ)‖ := by
    let d : Ω → ℝ := stoppedProcess W τ (k : ℝ≥0) - stoppedValue W τ
    have hd : MemLp d 2 P := (hLk k).sub hZ
    have hd1 : MemLp d 1 P := hd.mono_exponent one_le_two
    rw [← MemLp.toLp_sub (hLk k) hZ, Lp.norm_toLp]
    have he1 : ∫ ω, ‖d ω‖ ∂P = (eLpNorm d 1 P).toReal := by
      rw [hd1.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top]
      simp only [ENNReal.toReal_one, inv_one, Real.rpow_one]
      exact (ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)).symm
    change ∫ ω, ‖d ω‖ ∂P ≤ (eLpNorm d 2 P).toReal
    rw [he1]
    exact ENNReal.toReal_mono hd.eLpNorm_lt_top.ne (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
  exact (norm_integral_le_integral_norm _).trans_lt (hL1_le_L2.trans_lt hk)

/-- **Wald's second identity for Brownian motion**: for any stopping time `τ` with `𝔼[τ] < ∞`,
`𝔼[W_τ²] = (∫⁻ ω, stoppingTimeENNReal (τ ω) ∂P).toReal`. -/
theorem wald_second_identity (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) (hτ : IsStoppingTime ℱ τ)
    (hτ_int : ∫⁻ ω, stoppingTimeENNReal (τ ω) ∂P < ⊤) :
    ∫ ω, (stoppedValue W τ ω) ^ 2 ∂P = (∫⁻ ω, stoppingTimeENNReal (τ ω) ∂P).toReal := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hZ, hZ_lim⟩ := exists_tendsto_toLp_stoppedValue hW hcont hτ hτ_int
  let hLk : ∀ k : ℕ, MemLp (stoppedProcess W τ (k : ℝ≥0)) 2 P :=
    fun k ↦ memLp_stoppedProcess_two hW hcont hτ (k : ℝ≥0)
  have hnorm_sq : Tendsto
      (fun k : ℕ ↦ ‖(hLk k).toLp (stoppedProcess W τ (k : ℝ≥0))‖ ^ 2)
      atTop (𝓝 (‖hZ.toLp (stoppedValue W τ)‖ ^ 2)) :=
    ((continuous_norm.tendsto _).comp hZ_lim).pow 2
  have hnorm_eq : ∀ k : ℕ,
      ‖(hLk k).toLp (stoppedProcess W τ (k : ℝ≥0))‖ ^ 2 =
        ∫ ω, (((min ((k : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopD 0 : ℝ≥0) : ℝ) ∂P := by
    intro k
    rw [norm_toLp_two_sq (hLk k), integral_stoppedProcess_sq_eq hW hcont hτ (k : ℝ≥0)]
  rw [← norm_toLp_two_sq hZ]
  exact tendsto_nhds_unique (by simpa only [hnorm_eq] using hnorm_sq)
    (tendsto_integral_min_nat_stoppingTime hτ hτ_int)

/-- When `𝔼[τ] < ∞`, the real-valued stopping time `ω ↦ ((τ ω).untopD 0 : ℝ)` is Bochner
integrable. -/
theorem integrable_untopD_of_lintegral_stoppingTimeENNReal_lt_top (hτ : IsStoppingTime ℱ τ)
    (hτ_int : ∫⁻ ω, stoppingTimeENNReal (τ ω) ∂P < ⊤) :
    Integrable (fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ)) P := by
  refine ⟨(measurable_untopD_real.comp hτ.measurable').aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)]
  refine (lintegral_mono fun ω ↦ ?_).trans_lt hτ_int
  cases h : τ ω with
  | top => simp
  | coe r => rw [WithTop.untopD_coe, ENNReal.ofReal_coe_nnreal, stoppingTimeENNReal_coe]

/-- **Wald's second identity (Bochner integral form)**: for any stopping time `τ` with `𝔼[τ] < ∞`,
`𝔼[W_τ²] = ∫ ω, (((τ ω).untopD 0 : ℝ≥0) : ℝ) ∂P`. -/
theorem wald_second_identity_untopD (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) (hτ : IsStoppingTime ℱ τ)
    (hτ_int : ∫⁻ ω, stoppingTimeENNReal (τ ω) ∂P < ⊤) :
    ∫ ω, (stoppedValue W τ ω) ^ 2 ∂P = ∫ ω, (((τ ω).untopD 0 : ℝ≥0) : ℝ) ∂P := by
  rw [wald_second_identity hW hcont hτ hτ_int]
  have hint := integrable_untopD_of_lintegral_stoppingTimeENNReal_lt_top hτ hτ_int
  have hofReal : ENNReal.ofReal (∫ ω, (((τ ω).untopD 0 : ℝ≥0) : ℝ) ∂P) =
      ∫⁻ ω, stoppingTimeENNReal (τ ω) ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_lt_top_of_lintegral_stoppingTimeENNReal_lt_top hτ hτ_int] with ω hfin
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
    rw [← hr, WithTop.untopD_coe, ENNReal.ofReal_coe_nnreal, stoppingTimeENNReal_coe]
  have hnonneg : 0 ≤ ∫ ω, (((τ ω).untopD 0 : ℝ≥0) : ℝ) ∂P :=
    integral_nonneg fun _ ↦ NNReal.coe_nonneg _
  simpa [ENNReal.toReal_ofReal hnonneg] using (congrArg ENNReal.toReal hofReal).symm

end WaldIdentities

/-! ### 4. Natural-Filtration Convenience Forms for `IsBrownianReal` -/

section NaturalFiltration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

/-- Bounded-horizon optional stopping `𝔼[W_{t ∧ τ}] = 0` for `IsBrownianReal` in its natural
filtration. -/
theorem IsBrownianReal.integral_stoppedProcess_eq_zero (hW : IsBrownianReal W P)
    (hmeas : ∀ t, StronglyMeasurable (W t))
    (hτ : IsStoppingTime (Filtration.natural W hmeas) τ) (t : ℝ≥0) :
    ∫ ω, stoppedProcess W τ t ω ∂P = 0 :=
  ProbabilityTheory.integral_stoppedProcess_eq_zero
    (hW.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hmeas) hW.cont hτ t

/-- Bounded-horizon quadratic identity `𝔼[W_{t ∧ τ}²] = 𝔼[t ∧ τ]` for `IsBrownianReal` in its
natural filtration. -/
theorem IsBrownianReal.integral_stoppedProcess_sq_eq (hW : IsBrownianReal W P)
    (hmeas : ∀ t, StronglyMeasurable (W t))
    (hτ : IsStoppingTime (Filtration.natural W hmeas) τ) (t : ℝ≥0) :
    ∫ ω, (stoppedProcess W τ t ω) ^ 2 ∂P =
      ∫ ω, (((min (t : WithTop ℝ≥0) (τ ω)).untopD 0 : ℝ≥0) : ℝ) ∂P :=
  ProbabilityTheory.integral_stoppedProcess_sq_eq
    (hW.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hmeas) hW.cont hτ t

/-- Wald's first identity `𝔼[W_τ] = 0` for `IsBrownianReal` in its natural filtration. -/
theorem IsBrownianReal.wald_first_identity (hW : IsBrownianReal W P)
    (hmeas : ∀ t, StronglyMeasurable (W t))
    (hτ : IsStoppingTime (Filtration.natural W hmeas) τ)
    (hτ_int : ∫⁻ ω, stoppingTimeENNReal (τ ω) ∂P < ⊤) :
    ∫ ω, stoppedValue W τ ω ∂P = 0 :=
  ProbabilityTheory.wald_first_identity
    (hW.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hmeas) hW.cont hτ hτ_int

/-- Wald's second identity `𝔼[W_τ²] = (∫⁻ stoppingTimeENNReal τ ∂P).toReal` for `IsBrownianReal`
in its natural filtration. -/
theorem IsBrownianReal.wald_second_identity (hW : IsBrownianReal W P)
    (hmeas : ∀ t, StronglyMeasurable (W t))
    (hτ : IsStoppingTime (Filtration.natural W hmeas) τ)
    (hτ_int : ∫⁻ ω, stoppingTimeENNReal (τ ω) ∂P < ⊤) :
    ∫ ω, (stoppedValue W τ ω) ^ 2 ∂P = (∫⁻ ω, stoppingTimeENNReal (τ ω) ∂P).toReal :=
  ProbabilityTheory.wald_second_identity
    (hW.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hmeas) hW.cont hτ hτ_int

/-- Bochner-integral form of Wald's second identity for `IsBrownianReal` in its natural
filtration. -/
theorem IsBrownianReal.wald_second_identity_untopD (hW : IsBrownianReal W P)
    (hmeas : ∀ t, StronglyMeasurable (W t))
    (hτ : IsStoppingTime (Filtration.natural W hmeas) τ)
    (hτ_int : ∫⁻ ω, stoppingTimeENNReal (τ ω) ∂P < ⊤) :
    ∫ ω, (stoppedValue W τ ω) ^ 2 ∂P = ∫ ω, (((τ ω).untopD 0 : ℝ≥0) : ℝ) ∂P :=
  ProbabilityTheory.wald_second_identity_untopD
    (hW.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hmeas) hW.cont hτ hτ_int

end NaturalFiltration

/-! ### 5. Sharpness of Finite Expectation -/

section Sharpness

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

/-- **Sharpness of `𝔼[τ] < ∞` in Wald's first identity**: any stopping time `τ` whose stopped
Brownian value has nonzero expectation (`∫ stoppedValue W τ ∂P ≠ 0`) necessarily has infinite
expectation `∫⁻ stoppingTimeENNReal τ ∂P = ⊤`. -/
theorem lintegral_stoppingTimeENNReal_eq_top_of_integral_stoppedValue_ne_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hτ : IsStoppingTime ℱ τ) (hne : ∫ ω, stoppedValue W τ ω ∂P ≠ 0) :
    ∫⁻ ω, stoppingTimeENNReal (τ ω) ∂P = ⊤ := by
  by_contra hlt
  exact hne (wald_first_identity hW hcont hτ (lt_top_iff_ne_top.mpr hlt))

/-- **Infinite mean of positive-level Brownian hitting times**: for any filtered Brownian motion
with continuous paths started at `0` and any positive threshold `a > 0`, the first-passage time
`levelPassageTime W a` is almost surely finite yet satisfies
`∫⁻ ω, stoppingTimeENNReal (levelPassageTime W a ω) ∂P = ⊤`. -/
theorem lintegral_stoppingTimeENNReal_levelPassageTime_eq_top
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {a : ℝ} (ha : 0 < a) :
    ∫⁻ ω, stoppingTimeENNReal (levelPassageTime W a ω) ∂P = ⊤ := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hτ : IsStoppingTime ℱ (levelPassageTime W a) :=
    isStoppingTime_levelPassageTime hW.adapted hcont a
  have hτ_meas : Measurable (levelPassageTime W a) :=
    measurable_levelPassageTime (fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl) hcont a
  have hfin : ∀ᵐ ω ∂P, levelPassageTime W a ω < ⊤ :=
    (mem_ae_iff_prob_eq_one (measurableSet_lt hτ_meas measurable_const)).mpr <| by
      simpa [driftedBrownian_zero_one] using
        hW.prob_levelPassageTime_driftedBrownian_lt_top hcont h0 (le_rfl : (0 : ℝ) ≤ 0) ha
  have hval : stoppedValue W (levelPassageTime W a) =ᵐ[P] fun _ ↦ a := by
    filter_upwards [hfin] with ω hω
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hω.ne
    have hspec := (levelPassageTime_spec_of_lt_top (hcont ω) (by linarith [h0 ω]) hω).1
    rw [← hr, WithTop.untopD_coe] at hspec
    rw [stoppedValue, ← hr]
    exact hspec
  have hint : ∫ ω, stoppedValue W (levelPassageTime W a) ω ∂P = a := by
    rw [integral_congr_ae hval]
    simp
  refine lintegral_stoppingTimeENNReal_eq_top_of_integral_stoppedValue_ne_zero
    hW (Filter.Eventually.of_forall hcont) hτ ?_
  rw [hint]
  exact ha.ne'

end Sharpness

end ProbabilityTheory

end
