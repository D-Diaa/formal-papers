module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.BrownianMotion.Filtered

import PaperLib.Probability.BorelCantelli.Conditional
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LevyCharacterization.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Continuous Bracket Martingales and Liptser's Strong Law of Large Numbers

This module develops continuous-time (`ℝ≥0`-indexed) quadratic-variation brackets and Liptser's
strong law of large numbers for continuous square-integrable real martingales:

1. **Continuous bracket martingales (`ProbabilityTheory.IsContinuousBracketMartingale`)**:
   definition, `@[simp, grind =]` characterization, second-moment identities
   `∫ M_t² = ∫ A_t` and `∫ (M_t - M_s)² = ∫ (A_t - A_s)`, scalar rescaling, closure under
   stopping at bracket level hitting times `hittingAfter A (Set.Ici K) 0`, and bridge from
   `TauCeti.Probability.IsFilteredPreBrownianReal`.
2. **Liptser's strong law of large numbers
   (`ProbabilityTheory.tendsto_div_bracket_ae_zero_of_tendsto_atTop`)**:
   for `P`-almost every `ω` with `A t ω → ∞` as `t → ∞`, `M t ω / A t ω → 0` as `t → ∞`, proved
   via stopping at integer bracket levels `τ_k = inf {t : A t ω ≥ k}`, $L^2$ orthogonality of
   stopped increments, Doob's $L^2$ maximal inequality, Borel–Cantelli, and Kronecker's lemma.
3. **Non-vacuity witness on canonical Wiener space
   (`ProbabilityTheory.exists_isContinuousBracketMartingale_nontrivial`)**:
   existence of a nontrivial Wiener probability space, filtration, and continuous bracket
   martingale `(M, A)` with `A t ω → ∞` everywhere as `t → ∞`.

## Main declarations

* `ProbabilityTheory.IsContinuousBracketMartingale`,
  `ProbabilityTheory.isContinuousBracketMartingale_def`,
  `ProbabilityTheory.isContinuousBracketMartingale_iff`,
  `ProbabilityTheory.IsContinuousBracketMartingale.isProbabilityMeasure`,
  `ProbabilityTheory.IsContinuousBracketMartingale.nonneg_right`,
  `ProbabilityTheory.IsContinuousBracketMartingale.integral_sq_eq_integral_bracket`,
  `ProbabilityTheory.IsContinuousBracketMartingale.integral_sub_sq_eq_integral_sub_bracket`,
  `ProbabilityTheory.IsContinuousBracketMartingale.smul`,
  `ProbabilityTheory.IsContinuousBracketMartingale.stoppedProcess_bracket_le`,
  `ProbabilityTheory.IsContinuousBracketMartingale.stoppedProcess_hittingAfter_Ici`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.isContinuousBracketMartingale`.
* `ProbabilityTheory.tendsto_div_bracket_ae_zero_of_tendsto_atTop`,
  `ProbabilityTheory.exists_isContinuousBracketMartingale_nontrivial`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Continuous Bracket Martingales and Stopping Properties -/

namespace ProbabilityTheory

section ContinuousBracket

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A pair `(M, A)` of `ℝ≥0`-indexed real processes on `(Ω, ℱ, P)` is a **continuous bracket
martingale** if `M` is an `ℱ`-martingale with everywhere continuous paths starting at `0` and
`M t ∈ L²(P)`, `A` is an `ℱ`-adapted integrable process with everywhere continuous nondecreasing
paths starting at `0`, and `M² - A` is an `ℱ`-martingale. -/
def IsContinuousBracketMartingale (ℱ : Filtration ℝ≥0 mΩ) (M A : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop :=
  Martingale M ℱ P ∧ (∀ ω, Continuous (M · ω)) ∧ (∀ ω, M 0 ω = 0) ∧
    Adapted ℱ A ∧ (∀ ω, Continuous (A · ω)) ∧ (∀ ω, Monotone (A · ω)) ∧ (∀ ω, A 0 ω = 0) ∧
    (∀ t, MemLp (M t) 2 P) ∧ (∀ t, Integrable (A t) P) ∧
    Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) ℱ P

/-- Definitional expansion of `IsContinuousBracketMartingale`. -/
theorem isContinuousBracketMartingale_def (ℱ : Filtration ℝ≥0 mΩ) (M A : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω := by volume_tac) :
    IsContinuousBracketMartingale ℱ M A P ↔
      Martingale M ℱ P ∧ (∀ ω, Continuous (M · ω)) ∧ (∀ ω, M 0 ω = 0) ∧
        Adapted ℱ A ∧ (∀ ω, Continuous (A · ω)) ∧ (∀ ω, Monotone (A · ω)) ∧ (∀ ω, A 0 ω = 0) ∧
        (∀ t, MemLp (M t) 2 P) ∧ (∀ t, Integrable (A t) P) ∧
        Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) ℱ P :=
  Iff.rfl

/-- Simp/grind characterization of `IsContinuousBracketMartingale`. -/
@[simp, grind =]
theorem isContinuousBracketMartingale_iff {ℱ : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} :
    IsContinuousBracketMartingale ℱ M A P ↔
      Martingale M ℱ P ∧ (∀ ω, Continuous (M · ω)) ∧ (∀ ω, M 0 ω = 0) ∧
        Adapted ℱ A ∧ (∀ ω, Continuous (A · ω)) ∧ (∀ ω, Monotone (A · ω)) ∧ (∀ ω, A 0 ω = 0) ∧
        (∀ t, MemLp (M t) 2 P) ∧ (∀ t, Integrable (A t) P) ∧
        Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) ℱ P :=
  Iff.rfl

namespace IsContinuousBracketMartingale

variable {ℱ : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- The underlying martingale `M`. -/
theorem martingale (h : IsContinuousBracketMartingale ℱ M A P) : Martingale M ℱ P := h.1

/-- Pathwise continuity of `M`. -/
theorem continuous_left (h : IsContinuousBracketMartingale ℱ M A P) (ω : Ω) :
    Continuous (M · ω) := h.2.1 ω

/-- Initial value `M 0 ω = 0`. -/
theorem eval_zero_left (h : IsContinuousBracketMartingale ℱ M A P) (ω : Ω) : M 0 ω = 0 :=
  h.2.2.1 ω

/-- Adaptedness of the bracket `A`. -/
theorem adapted_right (h : IsContinuousBracketMartingale ℱ M A P) : Adapted ℱ A := h.2.2.2.1

/-- Pathwise continuity of the bracket `A`. -/
theorem continuous_right (h : IsContinuousBracketMartingale ℱ M A P) (ω : Ω) :
    Continuous (A · ω) := h.2.2.2.2.1 ω

/-- Pathwise monotonicity of the bracket `A`. -/
theorem monotone_right (h : IsContinuousBracketMartingale ℱ M A P) (ω : Ω) :
    Monotone (A · ω) := h.2.2.2.2.2.1 ω

/-- Initial value `A 0 ω = 0` of the bracket. -/
theorem eval_zero_right (h : IsContinuousBracketMartingale ℱ M A P) (ω : Ω) : A 0 ω = 0 :=
  h.2.2.2.2.2.2.1 ω

/-- Square-integrability `M t ∈ L²(P)` for every `t : ℝ≥0`. -/
theorem memLp_two (h : IsContinuousBracketMartingale ℱ M A P) (t : ℝ≥0) : MemLp (M t) 2 P :=
  h.2.2.2.2.2.2.2.1 t

/-- Bochner integrability `A t ∈ L¹(P)` for every `t : ℝ≥0`. -/
theorem integrable_right (h : IsContinuousBracketMartingale ℱ M A P) (t : ℝ≥0) :
    Integrable (A t) P := h.2.2.2.2.2.2.2.2.1 t

/-- Martingale property of `M² - A`. -/
theorem martingale_sq_sub (h : IsContinuousBracketMartingale ℱ M A P) :
    Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) ℱ P := h.2.2.2.2.2.2.2.2.2

/-- Probability measure instance accessor when `P` is implicit in `h`. -/
theorem isProbabilityMeasure [hP : IsProbabilityMeasure P]
    (_h : IsContinuousBracketMartingale ℱ M A P) : IsProbabilityMeasure P := hP

/-- Nonnegativity `0 ≤ A t ω` for all `t : ℝ≥0` and `ω : Ω`. -/
theorem nonneg_right (h : IsContinuousBracketMartingale ℱ M A P) (t : ℝ≥0) (ω : Ω) :
    0 ≤ A t ω := by
  rw [← h.eval_zero_right ω]
  exact h.monotone_right ω bot_le

/-- Second-moment identity `∫ M_t² ∂P = ∫ A_t ∂P` on a finite measure space. -/
theorem integral_sq_eq_integral_bracket [IsFiniteMeasure P]
    (h : IsContinuousBracketMartingale ℱ M A P) (t : ℝ≥0) :
    ∫ ω, M t ω ^ 2 ∂P = ∫ ω, A t ω ∂P := by
  have h0 : ∫ ω, (M t ω ^ 2 - A t ω) ∂P = ∫ ω, (M 0 ω ^ 2 - A 0 ω) ∂P := by
    simpa only [Measure.restrict_univ] using
      (Martingale.setIntegral_eq h.martingale_sq_sub
        (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ).symm
  have hrhs : ∫ ω, (M 0 ω ^ 2 - A 0 ω) ∂P = 0 := by
    simp [h.eval_zero_left, h.eval_zero_right]
  rw [integral_sub (h.memLp_two t).integrable_sq (h.integrable_right t), hrhs, sub_eq_zero] at h0
  exact h0

/-- Increment second-moment identity `∫ (M_t - M_s)² ∂P = ∫ (A_t - A_s) ∂P` for `s ≤ t`. -/
theorem integral_sub_sq_eq_integral_sub_bracket [IsFiniteMeasure P]
    (h : IsContinuousBracketMartingale ℱ M A P) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (M t ω - M s ω) ^ 2 ∂P = ∫ ω, (A t ω - A s ω) ∂P := by
  have hMs_sm : StronglyMeasurable[ℱ s] (M s) := h.martingale.stronglyAdapted s
  have hdiff_int : Integrable (M t - M s) P :=
    (h.martingale.integrable t).sub (h.martingale.integrable s)
  have hprod_int : Integrable (fun ω ↦ M s ω * (M t ω - M s ω)) P :=
    (h.memLp_two s).integrable_mul ((h.memLp_two t).sub (h.memLp_two s))
  have hce_diff : P[M t - M s | ℱ s] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub (h.martingale.integrable t) (h.martingale.integrable s) (ℱ s),
      h.martingale.condExp_ae_eq hst] with ω h1 h2
    simp only [Pi.sub_apply, Pi.zero_apply] at h1 ⊢
    rw [h1, h2, condExp_of_stronglyMeasurable (ℱ.le s) hMs_sm (h.martingale.integrable s), sub_self]
  have hcross_zero : ∫ ω, M s ω * (M t ω - M s ω) ∂P = 0 := by
    have hmul_eq : (fun ω ↦ M s ω * (M t ω - M s ω)) = M s * (M t - M s) := rfl
    have hce_mul : P[M s * (M t - M s) | ℱ s] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hMs_sm hprod_int hdiff_int,
        hce_diff] with ω h1 h2
      simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
      exact h1.trans (by rw [show (fun ω ↦ M t ω - M s ω) = M t - M s from rfl, h2, mul_zero])
    rw [hmul_eq, ← integral_condExp (ℱ.le s), integral_congr_ae hce_mul, integral_const, smul_zero]
  have hsq_eq : (fun ω ↦ (M t ω - M s ω) ^ 2) =
      fun ω ↦ (M t ω ^ 2 - M s ω ^ 2) - 2 * (M s ω * (M t ω - M s ω)) := by
    ext ω; ring
  have hdiff2 : Integrable (fun ω ↦ M t ω ^ 2 - M s ω ^ 2) P :=
    (h.memLp_two t).integrable_sq.sub (h.memLp_two s).integrable_sq
  rw [hsq_eq, integral_sub hdiff2 (hprod_int.const_mul 2), integral_const_mul, hcross_zero,
    mul_zero, sub_zero, integral_sub (h.memLp_two t).integrable_sq (h.memLp_two s).integrable_sq,
    integral_sub (h.integrable_right t) (h.integrable_right s),
    h.integral_sq_eq_integral_bracket t, h.integral_sq_eq_integral_bracket s]

/-- Scalar rescaling `(c • M, c ^ 2 • A)` of a continuous bracket martingale. -/
theorem smul (h : IsContinuousBracketMartingale ℱ M A P) (c : ℝ) :
    IsContinuousBracketMartingale ℱ (fun t ω ↦ c * M t ω) (fun t ω ↦ c ^ 2 * A t ω) P := by
  refine ⟨?_, fun ω ↦ continuous_const.mul (h.continuous_left ω),
    fun ω ↦ by simp [h.eval_zero_left],
    fun t ↦ (h.adapted_right t).const_mul (c ^ 2),
    fun ω ↦ continuous_const.mul (h.continuous_right ω),
    fun ω s t hst ↦ mul_le_mul_of_nonneg_left (h.monotone_right ω hst) (sq_nonneg c),
    fun ω ↦ by simp [h.eval_zero_right],
    fun t ↦ (h.memLp_two t).const_smul c,
    fun t ↦ (h.integrable_right t).const_mul (c ^ 2), ?_⟩
  · have heq : (fun t ω ↦ c * M t ω) = c • M := by ext t ω; simp
    rw [heq]
    exact h.martingale.smul c
  · have heq : (fun t ω ↦ (c * M t ω) ^ 2 - c ^ 2 * A t ω) =
        c ^ 2 • (fun t ω ↦ M t ω ^ 2 - A t ω) := by
      ext t ω; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [heq]
    exact h.martingale_sq_sub.smul (c ^ 2)

/-- Stopping `A` at the first hitting time of `[K, ∞)` (`0 ≤ K`) keeps the stopped bracket
uniformly bounded in `[0, K]`. -/
theorem stoppedProcess_bracket_le (h : IsContinuousBracketMartingale ℱ M A P)
    {K : ℝ} (hK : 0 ≤ K) (t : ℝ≥0) (ω : Ω) :
    0 ≤ stoppedProcess A (hittingAfter A (Set.Ici K) 0) t ω ∧
      stoppedProcess A (hittingAfter A (Set.Ici K) 0) t ω ≤ K := by
  let τ : Ω → WithTop ℝ≥0 := hittingAfter A (Set.Ici K) 0
  let v : ℝ≥0 := (min (t : WithTop ℝ≥0) (τ ω)).untopA
  have hv_coe : (v : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (τ ω) := by
    cases hτ : τ ω with
    | top => simp only [v, hτ, le_top, min_eq_left]; rfl
    | coe c => simp only [v, hτ, ← WithTop.coe_min]; rfl
  refine ⟨h.nonneg_right v ω, ?_⟩
  change A v ω ≤ K
  by_contra! hgt
  have hmem : K ∈ Set.Icc (A 0 ω) (A v ω) := by
    rw [h.eval_zero_right ω]; exact ⟨hK, hgt.le⟩
  obtain ⟨q, hqIcc, hqeq⟩ := intermediate_value_Icc (bot_le : (0 : ℝ≥0) ≤ v)
    (h.continuous_right ω).continuousOn hmem
  have hqlt : (q : WithTop ℝ≥0) < (v : WithTop ℝ≥0) :=
    WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hqIcc.2 fun hqv ↦ hgt.ne' (hqv ▸ hqeq))
  exact not_lt_of_ge (hv_coe ▸ min_le_right (t : WithTop ℝ≥0) (τ ω))
    ((hittingAfter_le_of_mem hqIcc.1 (by simp [hqeq])).trans_lt hqlt)

private lemma min_untopA_mono {s t : ℝ≥0} (hst : s ≤ t) (c : WithTop ℝ≥0) :
    (min (s : WithTop ℝ≥0) c).untopA ≤ (min (t : WithTop ℝ≥0) c).untopA := by
  cases c with
  | top =>
    rw [min_eq_left le_top, min_eq_left le_top]
    exact hst
  | coe r =>
    rw [← WithTop.coe_min s r, ← WithTop.coe_min t r]
    exact min_le_min_right r hst

/-- Stopping a continuous bracket martingale `(M, A)` at the first hitting time
`τ = hittingAfter A (Set.Ici K) 0` (`0 ≤ K`) yields a continuous bracket martingale whose
bracket is uniformly bounded by `K`. -/
theorem stoppedProcess_hittingAfter_Ici [IsFiniteMeasure P]
    (h : IsContinuousBracketMartingale ℱ M A P) {K : ℝ} (hK : 0 ≤ K) :
    IsContinuousBracketMartingale ℱ
      (stoppedProcess M (hittingAfter A (Set.Ici K) 0))
      (stoppedProcess A (hittingAfter A (Set.Ici K) 0)) P := by
  let τ : Ω → WithTop ℝ≥0 := hittingAfter A (Set.Ici K) 0
  have hτ : IsStoppingTime ℱ τ :=
    Adapted.isStoppingTime_hittingAfter_of_isClosed h.adapted_right h.continuous_right
      isClosed_Ici 0
  have hMτ : Martingale (stoppedProcess M τ) ℱ P :=
    Martingale.stoppedProcess_of_continuous h.martingale h.continuous_left hτ
  have hAτ_sa : StronglyAdapted ℱ (stoppedProcess A τ) :=
    (((StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ (h.adapted_right t).stronglyMeasurable) h.continuous_right).isStronglyProgressive
      ).stoppedProcess hτ).stronglyAdapted
  have hAτ_int : ∀ t, Integrable (stoppedProcess A τ t) P := fun t ↦
    Integrable.of_bound ((hAτ_sa t).mono (ℱ.le t)).aestronglyMeasurable K
      (.of_forall fun ω ↦ by
        have hb := h.stoppedProcess_bracket_le hK t ω
        rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)
  have hQτ : Martingale (fun t ω ↦ stoppedProcess M τ t ω ^ 2 - stoppedProcess A τ t ω) ℱ P :=
    Martingale.stoppedProcess_of_continuous h.martingale_sq_sub
      (fun ω ↦ ((h.continuous_left ω).pow 2).sub (h.continuous_right ω)) hτ
  have h0τ : ∀ ω, (min (0 : WithTop ℝ≥0) (τ ω)).untopA = 0 := fun ω ↦ by
    cases hτ : τ ω with
    | top => simp
    | coe c =>
      have hm : min (0 : WithTop ℝ≥0) (c : WithTop ℝ≥0) = (0 : WithTop ℝ≥0) :=
        min_eq_left bot_le
      rw [hm]; rfl
  refine ⟨hMτ, fun ω ↦ continuous_stoppedProcess (h.continuous_left ω) τ,
    fun ω ↦ by change M (min (0 : WithTop ℝ≥0) (τ ω)).untopA ω = 0; rw [h0τ, h.eval_zero_left],
    fun t ↦ (hAτ_sa t).measurable, fun ω ↦ continuous_stoppedProcess (h.continuous_right ω) τ,
    fun ω s t hst ↦ h.monotone_right ω (min_untopA_mono hst (τ ω)),
    fun ω ↦ by change A (min (0 : WithTop ℝ≥0) (τ ω)).untopA ω = 0; rw [h0τ, h.eval_zero_right],
    fun t ↦ ?_, hAτ_int, hQτ⟩
  have hsq_eq : (fun ω ↦ stoppedProcess M τ t ω ^ 2) =
      (fun ω ↦ stoppedProcess M τ t ω ^ 2 - stoppedProcess A τ t ω) + stoppedProcess A τ t := by
    ext ω; simp
  refine memLp_two_iff_integrable_sq
    ((hMτ.stronglyMeasurable t).mono (ℱ.le t)).aestronglyMeasurable |>.mpr ?_
  rw [hsq_eq]
  exact (hQτ.integrable t).add (hAτ_int t)

end IsContinuousBracketMartingale

end ContinuousBracket

end ProbabilityTheory

namespace TauCeti.Probability.IsFilteredPreBrownianReal

/-- Any filtered pre-Brownian motion with everywhere continuous paths starting at `0` is a
continuous bracket martingale with deterministic linear bracket `A t ω = t`. -/
theorem isContinuousBracketMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) :
    ProbabilityTheory.IsContinuousBracketMartingale ℱ W
      (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨hW.martingale, hc, h0, fun _ ↦ measurable_const,
    fun _ ↦ NNReal.continuous_coe, fun _ _ _ hst ↦ NNReal.coe_le_coe.mpr hst,
    fun _ ↦ rfl, fun t ↦ ?_, fun _ ↦ integrable_const _, hW.martingale_sq_sub⟩
  have hsq_eq : (fun ω ↦ W t ω ^ 2) =
      (fun ω ↦ W t ω ^ 2 - (t : ℝ)) + fun _ ↦ (t : ℝ) := by
    ext ω; simp only [Pi.add_apply]; ring
  refine memLp_two_iff_integrable_sq
    ((hW.martingale.stronglyMeasurable t).mono (ℱ.le t)).aestronglyMeasurable |>.mpr ?_
  rw [hsq_eq]
  exact (hW.martingale_sq_sub.integrable t).add (integrable_const _)

end TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### Strong and Weak Laws of Large Numbers for Continuous Bracket Martingales -/

namespace ProbabilityTheory

section BracketLawsOfLargeNumbers

private lemma hittingAfter_Ici_mono {Ω : Type*} {A : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous (A · ω)) {a b : ℝ} (hab : a ≤ b) (ω : Ω) :
    hittingAfter A (Set.Ici a) 0 ω ≤ hittingAfter A (Set.Ici b) 0 ω := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc_gt ↦ ?_
  cases c with
  | top => exact le_top
  | coe t =>
    have hb_le : hittingAfter A (Set.Ici b) 0 ω ≤ (t : WithTop ℝ≥0) := hc_gt.le
    rw [isClosed_Ici.hittingAfter_le_iff (hc ω)] at hb_le ⊢
    obtain ⟨u, hu_le, hu_mem⟩ := hb_le
    exact ⟨u, hu_le, hab.trans hu_mem⟩

private lemma stoppedProcess_bracket_diff_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (h : IsContinuousBracketMartingale ℱ M A P) (k : ℕ) (T : ℝ≥0) (ω : Ω) :
    0 ≤ stoppedProcess A (hittingAfter A (Set.Ici ((k + 1 : ℕ) : ℝ)) 0) T ω -
          stoppedProcess A (hittingAfter A (Set.Ici (k : ℝ)) 0) T ω ∧
      stoppedProcess A (hittingAfter A (Set.Ici ((k + 1 : ℕ) : ℝ)) 0) T ω -
          stoppedProcess A (hittingAfter A (Set.Ici (k : ℝ)) 0) T ω ≤ 1 := by
  let τ₁ : Ω → WithTop ℝ≥0 := hittingAfter A (Set.Ici (k : ℝ)) 0
  let τ₂ : Ω → WithTop ℝ≥0 := hittingAfter A (Set.Ici ((k + 1 : ℕ) : ℝ)) 0
  have hτ_le : τ₁ ω ≤ τ₂ ω :=
    hittingAfter_Ici_mono h.continuous_right (by exact_mod_cast Nat.le_succ k) ω
  have h_le : stoppedProcess A τ₁ T ω ≤ stoppedProcess A τ₂ T ω := by
    change A (min (T : WithTop ℝ≥0) (τ₁ ω)).untopA ω ≤
      A (min (T : WithTop ℝ≥0) (τ₂ ω)).untopA ω
    refine h.monotone_right ω ?_
    have hmin : min (T : WithTop ℝ≥0) (τ₁ ω) ≤ min (T : WithTop ℝ≥0) (τ₂ ω) :=
      min_le_min_left _ hτ_le
    cases h1 : min (T : WithTop ℝ≥0) (τ₁ ω) with
    | top =>
      rw [h1] at hmin
      rw [top_le_iff.mp hmin]
    | coe r₁ =>
      cases h2 : min (T : WithTop ℝ≥0) (τ₂ ω) with
      | top =>
        have hleT : min (T : WithTop ℝ≥0) (τ₂ ω) ≤ (T : WithTop ℝ≥0) := min_le_left _ _
        rw [h2] at hleT
        exact absurd hleT (WithTop.not_top_le_coe _)
      | coe r₂ =>
        rw [h1, h2] at hmin
        exact WithTop.coe_le_coe.mp hmin
  refine ⟨sub_nonneg.mpr h_le, ?_⟩
  have hub₂ := (h.stoppedProcess_bracket_le (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) T ω).2
  by_cases hT : (T : WithTop ℝ≥0) ≤ τ₁ ω
  · have hT₂ : (T : WithTop ℝ≥0) ≤ τ₂ ω := hT.trans hτ_le
    have heq : stoppedProcess A τ₂ T ω = stoppedProcess A τ₁ T ω := by
      rw [stoppedProcess_eq_of_le hT₂, stoppedProcess_eq_of_le hT]
    linarith
  · push Not at hT
    cases hτ₁ : τ₁ ω with
    | top => rw [hτ₁] at hT; exact absurd le_top (not_le.mpr hT)
    | coe c =>
      have hc_le : τ₁ ω ≤ (c : WithTop ℝ≥0) := hτ₁.le
      rw [isClosed_Ici.hittingAfter_le_iff (h.continuous_right ω)] at hc_le
      obtain ⟨u, huc, huk⟩ := hc_le
      have hAc : (k : ℝ) ≤ A c ω := huk.trans (h.monotone_right ω huc.2)
      have hAτ₁ : (k : ℝ) ≤ stoppedProcess A τ₁ T ω := by
        rw [stoppedProcess_eq_of_ge hT.le, hτ₁]
        exact hAc
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      linarith

private lemma integral_stoppedProcess_mul_eq_integral_sq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hX : Martingale X ℱ P) (hcX : ∀ ω, Continuous (X · ω)) (hXL2 : ∀ t, MemLp (X t) 2 P)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) (T : ℝ≥0) :
    ∫ ω, X T ω * stoppedProcess X σ T ω ∂P = ∫ ω, (stoppedProcess X σ T ω) ^ 2 ∂P := by
  let M_sup : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |X t ω|) '' Set.Icc 0 T)
  have hM_sup_L2 : MemLp M_sup 2 P :=
    MeasureTheory.Martingale.memLp_sSup_abs_Icc hX (.of_forall hcX) T (hXL2 T)
  let κ (d : ℕ) (ω : Ω) : WithTop ℝ≥0 := min (T : WithTop ℝ≥0) (TauCeti.dyadicCeilTime d (σ ω))
  have hκ (d : ℕ) : IsStoppingTime ℱ (κ d) := (isStoppingTime_const ℱ T).min (hσ.dyadicCeilTime d)
  have hcκ (d : ℕ) : (Set.range (κ d)).Countable :=
    ((Set.countable_singleton (T : WithTop ℝ≥0)).mono Set.range_const_subset).range_min
      (TauCeti.countable_range_dyadicCeilTime σ d)
  have hκ_le (d : ℕ) (ω : Ω) : κ d ω ≤ (T : WithTop ℝ≥0) := min_le_left _ _
  let approx (d : ℕ) : Ω → ℝ := stoppedValue X (κ d)
  have h_approx_sm (d : ℕ) : StronglyMeasurable[(hκ d).measurableSpace] (approx d) :=
    hX.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range (hκ d) (hcκ d)
  have h_approx_le (d : ℕ) (ω : Ω) : |approx d ω| ≤ M_sup ω := by
    have hle : (κ d ω).untopA ≤ T := by
      have h1 := hκ_le d ω
      cases h2 : κ d ω with
      | top => rw [h2] at h1; exact absurd h1 (WithTop.not_top_le_coe _)
      | coe c => rw [h2] at h1; exact WithTop.coe_le_coe.mp h1
    exact le_csSup ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).bddAbove_image
      (hcX ω).abs.continuousOn) ⟨(κ d ω).untopA, ⟨zero_le, hle⟩, rfl⟩
  have h_approx_step (d : ℕ) :
      ∫ ω, X T ω * approx d ω ∂P = ∫ ω, approx d ω ^ 2 ∂P := by
    have h_sv_ae : approx d =ᵐ[P] P[X T | (hκ d).measurableSpace] :=
      hX.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hκ d) (hκ_le d) (hcκ d)
    have h_sv_L2 : MemLp (approx d) 2 P :=
      hM_sup_L2.mono ((h_approx_sm d).mono ((hκ d).measurableSpace_le)).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ((abs_nonneg _).trans (h_approx_le d ω))]
          exact h_approx_le d ω)
    have hce_mul : P[approx d * X T | (hκ d).measurableSpace] =ᵐ[P] fun ω ↦ approx d ω ^ 2 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (h_approx_sm d)
        (h_sv_L2.integrable_mul (hXL2 T)) (hX.integrable T), h_sv_ae] with ω h1 h2
      simp only [Pi.mul_apply] at h1; rw [h1, ← h2, sq]
    have hXT_eq : (fun ω ↦ X T ω * approx d ω) = fun ω ↦ (approx d * X T) ω := by
      ext ω; simp [mul_comm]
    rw [hXT_eq, ← integral_condExp ((hκ d).measurableSpace_le), integral_congr_ae hce_mul]
  have h_tendsto (ω : Ω) : Tendsto (fun d ↦ approx d ω) atTop (𝓝 (stoppedProcess X σ T ω)) :=
    TauCeti.tendsto_stoppedProcess_dyadicCeilTime X σ T ω
      (hcX ω).continuousAt.continuousWithinAt
  have h_lhs : Tendsto (fun d ↦ ∫ ω, X T ω * approx d ω ∂P) atTop
      (𝓝 (∫ ω, X T ω * stoppedProcess X σ T ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ |X T ω| * M_sup ω)
      (fun d ↦ (hXL2 T).aestronglyMeasurable.mul
        ((h_approx_sm d).mono ((hκ d).measurableSpace_le)).aestronglyMeasurable)
      ((hXL2 T).norm.integrable_mul hM_sup_L2)
      (fun d ↦ .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (h_approx_le d ω) (abs_nonneg _))
      (.of_forall fun ω ↦ tendsto_const_nhds.mul (h_tendsto ω))
  have h_rhs : Tendsto (fun d ↦ ∫ ω, approx d ω ^ 2 ∂P) atTop
      (𝓝 (∫ ω, (stoppedProcess X σ T ω) ^ 2 ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ M_sup ω ^ 2)
      (fun d ↦ (((h_approx_sm d).mono ((hκ d).measurableSpace_le)).pow 2).aestronglyMeasurable)
      hM_sup_L2.integrable_sq
      (fun d ↦ .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg ((abs_nonneg _).trans (h_approx_le d ω))]
          exact h_approx_le d ω))
      (.of_forall fun ω ↦ (h_tendsto ω).pow 2)
  exact tendsto_nhds_unique h_lhs (h_rhs.congr fun d ↦ (h_approx_step d).symm)

private lemma integral_stoppedProcess_sub_sq_le_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousBracketMartingale ℱ M A P) (k : ℕ) (T : ℝ≥0) :
    ∫ ω, (stoppedProcess M (hittingAfter A (Set.Ici ((k + 1 : ℕ) : ℝ)) 0) T ω -
      stoppedProcess M (hittingAfter A (Set.Ici (k : ℝ)) 0) T ω) ^ 2 ∂P ≤ 1 := by
  let τ₁ : Ω → WithTop ℝ≥0 := hittingAfter A (Set.Ici (k : ℝ)) 0
  let τ₂ : Ω → WithTop ℝ≥0 := hittingAfter A (Set.Ici ((k + 1 : ℕ) : ℝ)) 0
  have h₁ := h.stoppedProcess_hittingAfter_Ici (by positivity : (0 : ℝ) ≤ (k : ℝ))
  have h₂ := h.stoppedProcess_hittingAfter_Ici
    (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
  have hτ₁ : IsStoppingTime ℱ τ₁ :=
    Adapted.isStoppingTime_hittingAfter_of_isClosed h.adapted_right h.continuous_right
      isClosed_Ici 0
  have h_iter : stoppedProcess (stoppedProcess M τ₂) τ₁ = stoppedProcess M τ₁ := by
    rw [stoppedProcess_stoppedProcess']
    congr 1; ext ω
    exact min_eq_left (hittingAfter_Ici_mono h.continuous_right
      (by exact_mod_cast Nat.le_succ k) ω)
  have h_orth := integral_stoppedProcess_mul_eq_integral_sq h₂.martingale h₂.continuous_left
    h₂.memLp_two hτ₁ T
  rw [h_iter] at h_orth
  have hsq_expand : (fun ω ↦ (stoppedProcess M τ₂ T ω - stoppedProcess M τ₁ T ω) ^ 2) =
      (fun ω ↦ stoppedProcess M τ₂ T ω ^ 2 + stoppedProcess M τ₁ T ω ^ 2) -
        fun ω ↦ 2 * (stoppedProcess M τ₂ T ω * stoppedProcess M τ₁ T ω) := by
    ext ω; simp only [Pi.sub_apply]; ring
  have hint1 : Integrable (fun ω ↦ stoppedProcess M τ₂ T ω ^ 2 + stoppedProcess M τ₁ T ω ^ 2) P :=
    (h₂.memLp_two T).integrable_sq.add (h₁.memLp_two T).integrable_sq
  have hint2 : Integrable (fun ω ↦ 2 * (stoppedProcess M τ₂ T ω * stoppedProcess M τ₁ T ω)) P :=
    ((h₂.memLp_two T).integrable_mul (h₁.memLp_two T)).const_mul 2
  rw [hsq_expand]
  change ∫ ω, ((stoppedProcess M τ₂ T ω ^ 2 + stoppedProcess M τ₁ T ω ^ 2) -
    2 * (stoppedProcess M τ₂ T ω * stoppedProcess M τ₁ T ω)) ∂P ≤ 1
  rw [integral_sub hint1 hint2,
    integral_add (h₂.memLp_two T).integrable_sq (h₁.memLp_two T).integrable_sq,
    integral_const_mul, h_orth, h₂.integral_sq_eq_integral_bracket T,
    h₁.integral_sq_eq_integral_bracket T]
  have hsub_eq : ∫ ω, stoppedProcess A τ₂ T ω ∂P + ∫ ω, stoppedProcess A τ₁ T ω ∂P -
      2 * ∫ ω, stoppedProcess A τ₁ T ω ∂P =
      ∫ ω, (stoppedProcess A τ₂ T ω - stoppedProcess A τ₁ T ω) ∂P := by
    rw [integral_sub (h₂.integrable_right T) (h₁.integrable_right T)]; ring
  rw [hsub_eq]
  calc ∫ ω, (stoppedProcess A τ₂ T ω - stoppedProcess A τ₁ T ω) ∂P
      ≤ ∫ _, (1 : ℝ) ∂P := integral_mono
          ((h₂.integrable_right T).sub (h₁.integrable_right T)) (integrable_const _)
          fun ω ↦ (stoppedProcess_bracket_diff_bounds h k T ω).2
    _ = P.real Set.univ := by simp
    _ ≤ 1 := measureReal_le_one

private lemma integral_stoppedProcess_sub_mul_eq_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousBracketMartingale ℱ M A P) {i j : ℕ} (hij : i < j) (T : ℝ≥0) :
    let τ (k : ℕ) : Ω → WithTop ℝ≥0 := hittingAfter A (Set.Ici (k : ℝ)) 0
    let D (k : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
      stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω
    ∫ ω, D i T ω * D j T ω ∂P = 0 := by
  intro τ D
  have h_cross {a b : ℕ} (hab : a ≤ b) :
      ∫ ω, stoppedProcess M (τ b) T ω * stoppedProcess M (τ a) T ω ∂P =
        ∫ ω, (stoppedProcess M (τ a) T ω) ^ 2 ∂P := by
    have hb := h.stoppedProcess_hittingAfter_Ici (by positivity : (0 : ℝ) ≤ (b : ℝ))
    have hτa : IsStoppingTime ℱ (τ a) :=
      Adapted.isStoppingTime_hittingAfter_of_isClosed h.adapted_right h.continuous_right
        isClosed_Ici 0
    have h_iter : stoppedProcess (stoppedProcess M (τ b)) (τ a) = stoppedProcess M (τ a) := by
      rw [stoppedProcess_stoppedProcess']
      congr 1; ext ω
      exact min_eq_left (hittingAfter_Ici_mono h.continuous_right
        (by exact_mod_cast hab) ω)
    have h_orth := integral_stoppedProcess_mul_eq_integral_sq hb.martingale hb.continuous_left
      hb.memLp_two hτa T
    rwa [h_iter] at h_orth
  have h_alg : ∀ ω, D i T ω * D j T ω =
      ((stoppedProcess M (τ (j + 1)) T ω * stoppedProcess M (τ (i + 1)) T ω -
          stoppedProcess M (τ (j + 1)) T ω * stoppedProcess M (τ i) T ω) -
        (stoppedProcess M (τ j) T ω * stoppedProcess M (τ (i + 1)) T ω -
          stoppedProcess M (τ j) T ω * stoppedProcess M (τ i) T ω)) := fun ω ↦ by
    dsimp only [D]; ring
  have hL2 (k : ℕ) : MemLp (stoppedProcess M (τ k) T) 2 P :=
    (h.stoppedProcess_hittingAfter_Ici (by positivity : (0 : ℝ) ≤ (k : ℝ))).memLp_two T
  have hint_prod (a b : ℕ) : Integrable
      (fun ω ↦ stoppedProcess M (τ a) T ω * stoppedProcess M (τ b) T ω) P :=
    (hL2 a).integrable_mul (hL2 b)
  have hint1 : Integrable (fun ω ↦
      stoppedProcess M (τ (j + 1)) T ω * stoppedProcess M (τ (i + 1)) T ω -
        stoppedProcess M (τ (j + 1)) T ω * stoppedProcess M (τ i) T ω) P :=
    (hint_prod (j + 1) (i + 1)).sub (hint_prod (j + 1) i)
  have hint2 : Integrable (fun ω ↦
      stoppedProcess M (τ j) T ω * stoppedProcess M (τ (i + 1)) T ω -
        stoppedProcess M (τ j) T ω * stoppedProcess M (τ i) T ω) P :=
    (hint_prod j (i + 1)).sub (hint_prod j i)
  simp_rw [h_alg]
  rw [integral_sub hint1 hint2,
    integral_sub (hint_prod (j + 1) (i + 1)) (hint_prod (j + 1) i),
    integral_sub (hint_prod j (i + 1)) (hint_prod j i),
    h_cross (Nat.succ_le_of_lt (Nat.lt_succ_of_lt hij)),
    h_cross (Nat.le_of_lt (Nat.lt_succ_of_lt hij)),
    h_cross (Nat.succ_le_of_lt hij),
    h_cross (Nat.le_of_lt hij)]
  ring

private lemma martingale_stoppedProcess_hittingAfter_sub
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousBracketMartingale ℱ M A P) (k : ℕ) :
    Martingale (fun t ω ↦
      stoppedProcess M (hittingAfter A (Set.Ici ((k + 1 : ℕ) : ℝ)) 0) t ω -
        stoppedProcess M (hittingAfter A (Set.Ici (k : ℝ)) 0) t ω) ℱ P :=
  (h.stoppedProcess_hittingAfter_Ici (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))).martingale.sub
    (h.stoppedProcess_hittingAfter_Ici (by positivity : (0 : ℝ) ≤ (k : ℝ))).martingale

private lemma memLp_stoppedProcess_hittingAfter_sub_div
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousBracketMartingale ℱ M A P) (j : ℕ) (T : ℝ≥0) :
    MemLp (fun ω ↦
      (stoppedProcess M (hittingAfter A (Set.Ici ((j + 1 : ℕ) : ℝ)) 0) T ω -
        stoppedProcess M (hittingAfter A (Set.Ici (j : ℝ)) 0) T ω) /
        ((j : ℝ) + 1)) 2 P :=
  ((((h.stoppedProcess_hittingAfter_Ici (by positivity : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ))
    ).memLp_two T).sub
    ((h.stoppedProcess_hittingAfter_Ici (by positivity : (0 : ℝ) ≤ (j : ℝ))).memLp_two T)
    ).const_mul (((j : ℝ) + 1)⁻¹)).ae_eq (.of_forall fun ω ↦ by simp [div_eq_inv_mul])

private lemma integral_sq_sum_Ico_stoppedProcess_sub_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousBracketMartingale ℱ M A P) (a b : ℕ) (T : ℝ≥0) :
    let τ (k : ℕ) : Ω → WithTop ℝ≥0 := hittingAfter A (Set.Ici (k : ℝ)) 0
    let D (k : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
      stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω
    ∫ ω, (∑ j ∈ Finset.Ico a b, D j T ω / ((j : ℝ) + 1)) ^ 2 ∂P ≤
      ∑ j ∈ Finset.Ico a b, 1 / ((j : ℝ) + 1) ^ 2 := by
  intro τ D
  have hD_L2 (j : ℕ) : MemLp (fun ω ↦ D j T ω / ((j : ℝ) + 1)) 2 P :=
    memLp_stoppedProcess_hittingAfter_sub_div h j T
  have hsum_L2 (K : ℕ) : MemLp (fun ω ↦ ∑ j ∈ Finset.Ico a K, D j T ω / ((j : ℝ) + 1)) 2 P := by
    induction K with
    | zero => simp
    | succ m ih =>
      by_cases ham : a ≤ m
      · have heq : (fun ω ↦ ∑ j ∈ Finset.Ico a (m + 1), D j T ω / ((j : ℝ) + 1)) =
            (fun ω ↦ ∑ j ∈ Finset.Ico a m, D j T ω / ((j : ℝ) + 1)) +
              fun ω ↦ D m T ω / ((m : ℝ) + 1) := by
          ext ω; simp [Finset.sum_Ico_succ_top ham]
        rw [heq]; exact ih.add (hD_L2 m)
      · have hempty : Finset.Ico a (m + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
        rw [hempty]; simp
  induction b with
  | zero => simp
  | succ m ih =>
    by_cases ham : a ≤ m
    · have hexp : ∀ ω, (∑ j ∈ Finset.Ico a (m + 1), D j T ω / ((j : ℝ) + 1)) ^ 2 =
          ((∑ j ∈ Finset.Ico a m, D j T ω / ((j : ℝ) + 1)) ^ 2 +
            (D m T ω / ((m : ℝ) + 1)) ^ 2) +
          2 * ((∑ j ∈ Finset.Ico a m, D j T ω / ((j : ℝ) + 1)) *
            (D m T ω / ((m : ℝ) + 1))) := fun ω ↦ by
        simp only [Finset.sum_Ico_succ_top ham]; ring
      have hcross : ∫ ω, (∑ j ∈ Finset.Ico a m, D j T ω / ((j : ℝ) + 1)) *
          (D m T ω / ((m : ℝ) + 1)) ∂P = 0 := by
        have h_eq : (fun ω ↦ (∑ j ∈ Finset.Ico a m, D j T ω / ((j : ℝ) + 1)) *
            (D m T ω / ((m : ℝ) + 1))) =
            fun ω ↦ ∑ j ∈ Finset.Ico a m,
              ((1 / (((j : ℝ) + 1) * ((m : ℝ) + 1))) * (D j T ω * D m T ω)) := by
          ext ω; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp
        rw [h_eq, integral_finsetSum (Finset.Ico a m) fun j _ ↦
          (((hD_L2 j).integrable_mul (hD_L2 m)).congr
            (.of_forall fun ω ↦ by dsimp only [Pi.mul_apply]; field_simp))]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [integral_const_mul, integral_stoppedProcess_sub_mul_eq_zero h
          (Finset.mem_Ico.mp hj).2 T, mul_zero]
      have hint_sq : Integrable (fun ω ↦ (∑ j ∈ Finset.Ico a m, D j T ω / ((j : ℝ) + 1)) ^ 2 +
          (D m T ω / ((m : ℝ) + 1)) ^ 2) P :=
        (hsum_L2 m).integrable_sq.add (hD_L2 m).integrable_sq
      have hint_cr : Integrable (fun ω ↦ 2 * ((∑ j ∈ Finset.Ico a m, D j T ω / ((j : ℝ) + 1)) *
          (D m T ω / ((m : ℝ) + 1)))) P :=
        ((hsum_L2 m).integrable_mul (hD_L2 m)).const_mul 2
      simp_rw [hexp]
      rw [integral_add hint_sq hint_cr,
        integral_add (hsum_L2 m).integrable_sq (hD_L2 m).integrable_sq,
        integral_const_mul, hcross, mul_zero, add_zero, Finset.sum_Ico_succ_top ham]
      refine add_le_add ih ?_
      have hterm : ∫ ω, (D m T ω / ((m : ℝ) + 1)) ^ 2 ∂P =
          (1 / ((m : ℝ) + 1) ^ 2) * ∫ ω, D m T ω ^ 2 ∂P := by
        rw [← integral_const_mul]
        congr 1; ext ω; field_simp
      rw [hterm]
      exact mul_le_of_le_one_right (by positivity) (integral_stoppedProcess_sub_sq_le_one h m T)
    · have hempty : Finset.Ico a (m + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
      simp [hempty]

private lemma measurable_sSup_abs_Icc
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hadapt : Adapted ℱ X) (hcont : ∀ ω, Continuous (X · ω)) (T : ℝ≥0) :
    Measurable (fun ω ↦ sSup ((fun t ↦ |X t ω|) '' Set.Icc 0 T)) := by
  have heq : (fun ω ↦ sSup ((fun t ↦ |X t ω|) '' Set.Icc 0 T)) = fun ω ↦ ⨆ q : ℚ,
      if (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ T then
        |X (Real.toNNReal (q : ℝ)) ω| else 0 := by
    ext ω
    have hbdd_img : BddAbove ((fun t ↦ |X t ω|) '' Set.Icc 0 T) :=
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).bddAbove_image (hcont ω).abs.continuousOn
    have hbdd_q : BddAbove (range fun r : ℚ ↦
        if (0 : ℝ) ≤ r ∧ (r : ℝ) ≤ T then
          |X (Real.toNNReal (r : ℝ)) ω| else 0) := by
      refine ⟨sSup ((fun t ↦ |X t ω|) '' Set.Icc 0 T), ?_⟩
      rintro _ ⟨r, rfl⟩
      dsimp only
      split_ifs with hr
      · exact le_csSup hbdd_img ⟨Real.toNNReal (r : ℝ),
          ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩, rfl⟩
      · exact (abs_nonneg _).trans (le_csSup hbdd_img ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨|X 0 ω|, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
        ((hcont ω).continuousAt (x := t)) ε hε
      obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn
        (show (t : ℝ) < (t : ℝ) + min δ 1 by linarith [lt_min hδ zero_lt_one])
      by_cases hqT : (q : ℝ) ≤ T
      · have hq0 : (0 : ℝ) ≤ q := (NNReal.coe_nonneg t).trans hq_gt.le
        let tq : ℝ≥0 := Real.toNNReal (q : ℝ)
        have hdist : dist tq t < δ := by
          rw [NNReal.dist_eq, Real.coe_toNNReal (q : ℝ) hq0,
            abs_of_pos (sub_pos.mpr hq_gt)]
          linarith [min_le_left δ 1]
        have hlt := hclose (Metric.mem_ball.mpr hdist)
        rw [Real.dist_eq] at hlt
        have hle_sup : |X tq ω| ≤ ⨆ r : ℚ,
            if (0 : ℝ) ≤ r ∧ (r : ℝ) ≤ T then
              |X (Real.toNNReal (r : ℝ)) ω| else 0 := by
          have h1 := le_ciSup hbdd_q q
          simp only [hq0, hqT, and_self, ↓reduceIte] at h1
          exact h1
        linarith [(abs_sub_abs_le_abs_sub (X t ω) (X tq ω)).trans_lt
          (by rw [abs_sub_comm]; exact hlt)]
      · push Not at hqT
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with rfl | hTpos
        · have ht0 : t = 0 := le_bot_iff.mp ht.2
          subst ht0
          have h0_le : |X 0 ω| ≤ ⨆ r : ℚ,
              if (0 : ℝ) ≤ r ∧ (r : ℝ) ≤ (0 : ℝ≥0) then
                |X (Real.toNNReal (r : ℝ)) ω| else 0 := by
            have h1 := le_ciSup hbdd_q (0 : ℚ)
            simp only [Rat.cast_zero, le_rfl, NNReal.coe_zero, and_self, ↓reduceIte] at h1
            simpa using h1
          linarith
        · obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn
            (show max 0 ((T : ℝ) - min δ 1) < (T : ℝ) by
              exact max_lt hTpos (by linarith [lt_min hδ zero_lt_one]))
          have hr0 : (0 : ℝ) ≤ r := (le_max_left _ _).trans hr_gt.le
          let tr : ℝ≥0 := Real.toNNReal (r : ℝ)
          have htr_eq : (tr : ℝ) = (r : ℝ) := Real.coe_toNNReal (r : ℝ) hr0
          have hdist : dist tr t < δ := by
            rw [NNReal.dist_eq, htr_eq, abs_lt]
            have htT : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht.2
            have h1 : (T : ℝ) - min δ 1 < (r : ℝ) := (le_max_right _ _).trans_lt hr_gt
            constructor <;> linarith [min_le_left δ 1]
          have hlt := hclose (Metric.mem_ball.mpr hdist)
          rw [Real.dist_eq] at hlt
          have hle_sup : |X tr ω| ≤ ⨆ s : ℚ,
              if (0 : ℝ) ≤ s ∧ (s : ℝ) ≤ T then
                |X (Real.toNNReal (s : ℝ)) ω| else 0 := by
            have h1 := le_ciSup hbdd_q r
            simp only [hr0, hr_lt.le, and_self, ↓reduceIte] at h1
            exact h1
          linarith [(abs_sub_abs_le_abs_sub (X t ω) (X tr ω)).trans_lt
            (by rw [abs_sub_comm]; exact hlt)]
    · refine ciSup_le fun q ↦ ?_
      split_ifs with hq
      · exact le_csSup hbdd_img ⟨Real.toNNReal (q : ℝ),
          ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hq.2⟩, rfl⟩
      · exact (abs_nonneg _).trans (le_csSup hbdd_img ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  rw [heq]
  refine Measurable.iSup fun q ↦ ?_
  by_cases hq : (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ T
  · simp only [hq, and_self, ↓reduceIte]
    exact continuous_abs.measurable.comp ((hadapt _).mono (ℱ.le _) le_rfl)
  · simp only [hq, ↓reduceIte]; exact measurable_const

private lemma continuous_stoppedProcess_hittingAfter_sub
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousBracketMartingale ℱ M A P) (k : ℕ) (ω : Ω) :
    Continuous (fun t ↦
      stoppedProcess M (hittingAfter A (Set.Ici ((k + 1 : ℕ) : ℝ)) 0) t ω -
        stoppedProcess M (hittingAfter A (Set.Ici (k : ℝ)) 0) t ω) :=
  ((h.stoppedProcess_hittingAfter_Ici (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
    ).continuous_left ω).sub
    ((h.stoppedProcess_hittingAfter_Ici (by positivity : (0 : ℝ) ≤ (k : ℝ))).continuous_left ω)

private lemma tendsto_sup_stoppedProcess_sub_div_ae_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousBracketMartingale ℱ M A P) :
    let τ (k : ℕ) : Ω → WithTop ℝ≥0 := hittingAfter A (Set.Ici (k : ℝ)) 0
    let D (k : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
      stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω
    let R (k : ℕ) (ω : Ω) : ℝ≥0∞ :=
      ⨆ N : ℕ, ENNReal.ofReal (sSup ((fun t ↦ |D k t ω|) '' Set.Icc 0 (N : ℝ≥0)))
    ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ k : ℕ in atTop,
      R k ω < ENNReal.ofReal ((1 / ((m : ℝ) + 1)) * ((k : ℝ) + 1)) := by
  intro τ D R
  have hD_mart (k : ℕ) : Martingale (D k) ℱ P := martingale_stoppedProcess_hittingAfter_sub h k
  have hD_cont (k : ℕ) (ω : Ω) : Continuous (D k · ω) :=
    continuous_stoppedProcess_hittingAfter_sub h k ω
  have hD_L2 (k : ℕ) (T : ℝ≥0) : MemLp (D k T) 2 P :=
    ((h.stoppedProcess_hittingAfter_Ici (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
      ).memLp_two T).sub
      ((h.stoppedProcess_hittingAfter_Ici (by positivity : (0 : ℝ) ≤ (k : ℝ))).memLp_two T)
  let R_fin (k N : ℕ) (ω : Ω) : ℝ := sSup ((fun t ↦ |D k t ω|) '' Set.Icc 0 (N : ℝ≥0))
  have hR_fin_meas (k N : ℕ) : Measurable (R_fin k N) :=
    measurable_sSup_abs_Icc (hD_mart k).stronglyAdapted.adapted (hD_cont k) (N : ℝ≥0)
  have hR_fin_nonneg (k N : ℕ) (ω : Ω) : 0 ≤ R_fin k N ω :=
    (abs_nonneg (D k 0 ω)).trans (le_csSup
      ((isCompact_Icc (a := (0 : ℝ≥0)) (b := (N : ℝ≥0))).bddAbove_image
        (hD_cont k ω).abs.continuousOn) ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  have hR_mono (k : ℕ) (ω : Ω) : Monotone (fun N : ℕ ↦ ENNReal.ofReal (R_fin k N ω)) := by
    intro N₁ N₂ hN
    refine ENNReal.ofReal_le_ofReal (csSup_le_csSup
      ((isCompact_Icc (a := (0 : ℝ≥0)) (b := (N₂ : ℝ≥0))).bddAbove_image
        (hD_cont k ω).abs.continuousOn)
      ⟨|D k 0 ω|, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, ⟨ht.1, ht.2.trans (Nat.cast_le.mpr hN)⟩, rfl⟩
  have hR_lintegral (k : ℕ) : ∫⁻ ω, R k ω ^ 2 ∂P ≤ ENNReal.ofReal 4 := by
    have hpow : (fun ω ↦ R k ω ^ 2) = fun ω ↦ ⨆ N : ℕ, ENNReal.ofReal (R_fin k N ω ^ 2) := by
      ext ω
      have h_iSup_sq : (⨆ N : ℕ, ENNReal.ofReal (R_fin k N ω)) ^ 2 =
          ⨆ N : ℕ, (ENNReal.ofReal (R_fin k N ω)) ^ 2 := by
        refine le_antisymm ?_
          (iSup_le fun N ↦ pow_le_pow_left' (le_iSup (fun n ↦ ENNReal.ofReal (R_fin k n ω)) N) 2)
        have hm := hR_mono k ω
        rw [sq, ENNReal.iSup_mul]
        refine iSup_le fun N₁ ↦ ?_
        rw [ENNReal.mul_iSup]
        refine iSup_le fun N₂ ↦ ?_
        rcases le_total N₁ N₂ with h12 | h21
        · exact (mul_le_mul_of_nonneg_right (hm h12) zero_le).trans
            ((sq _).symm.trans_le (le_iSup (fun N ↦ ENNReal.ofReal (R_fin k N ω) ^ 2) N₂))
        · exact (mul_le_mul_of_nonneg_left (hm h21) zero_le).trans
            ((sq _).symm.trans_le (le_iSup (fun N ↦ ENNReal.ofReal (R_fin k N ω) ^ 2) N₁))
      rw [h_iSup_sq]
      congr 1; ext N
      rw [sq, ← ENNReal.ofReal_mul (hR_fin_nonneg k N ω), sq]
    rw [hpow, lintegral_iSup (fun N ↦ ((hR_fin_meas k N).pow_const 2).ennreal_ofReal)
      (fun N₁ N₂ h12 ω ↦ by
        rw [sq, sq]
        exact ENNReal.ofReal_le_ofReal (mul_self_le_mul_self (hR_fin_nonneg k N₁ ω)
          ((ENNReal.ofReal_le_ofReal_iff (hR_fin_nonneg k N₂ ω)).mp (hR_mono k ω h12))))]
    refine iSup_le fun N ↦ ?_
    have hdoob := MeasureTheory.Martingale.integral_sq_sSup_abs_Icc_le (hD_mart k)
      (.of_forall (hD_cont k)) (N : ℝ≥0) (hD_L2 k N)
    rw [← ofReal_integral_eq_lintegral_ofReal
      (MeasureTheory.Martingale.memLp_sSup_abs_Icc (hD_mart k)
        (.of_forall (hD_cont k)) (N : ℝ≥0) (hD_L2 k N)).integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [integral_stoppedProcess_sub_sq_le_one h k (N : ℝ≥0)]
  rw [ae_all_iff]
  intro m
  let c : ℝ := 1 / ((m : ℝ) + 1)
  have hc_pos : 0 < c := by positivity
  let E (k : ℕ) : Set Ω := {ω | ENNReal.ofReal (c * ((k : ℝ) + 1)) ≤ R k ω}
  have h_summ : ∑' k : ℕ, P (E k) ≠ ⊤ := by
    have h_le (k : ℕ) : P (E k) ≤ ENNReal.ofReal (4 / c ^ 2) *
        ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) := by
      have hck_pos : 0 < c * ((k : ℝ) + 1) := by positivity
      have h_markov := mul_meas_ge_le_lintegral₀ (μ := P)
        ((Measurable.iSup fun N ↦ (hR_fin_meas k N).ennreal_ofReal).pow_const 2).aemeasurable
        (ε := ENNReal.ofReal (c * ((k : ℝ) + 1)) ^ 2)
      have hsub : E k ⊆ {ω | ENNReal.ofReal (c * ((k : ℝ) + 1)) ^ 2 ≤ R k ω ^ 2} :=
        fun ω hω ↦ by simp only [E, Set.mem_ofPred_eq] at hω ⊢; exact pow_le_pow_left' hω 2
      have hm1 : P (E k) * ENNReal.ofReal (c * ((k : ℝ) + 1)) ^ 2 ≤ ENNReal.ofReal 4 := by
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
          (h_markov.trans (hR_lintegral k))
      have hne_zero : ENNReal.ofReal (c * ((k : ℝ) + 1)) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hck_pos).ne'
      have hne_top : ENNReal.ofReal (c * ((k : ℝ) + 1)) ^ 2 ≠ ⊤ :=
        ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      rw [← ENNReal.le_div_iff_mul_le (Or.inl hne_zero) (Or.inl hne_top)] at hm1
      refine hm1.trans ?_
      rw [← ENNReal.ofReal_pow hck_pos.le,
        ← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hck_pos),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      field_simp
    have h_ser : Summable (fun k : ℕ ↦ 4 / c ^ 2 * (1 / ((k : ℝ) + 1) ^ 2)) :=
      (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left _)
        |>.congr fun k ↦ by push_cast; rfl
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' k : ℕ, 4 / c ^ 2 *
      (1 / ((k : ℝ) + 1) ^ 2))) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h_ser]
    refine tsum_le_tsum fun k ↦ (h_le k).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
  filter_upwards [ae_eventually_notMem h_summ] with ω hω
  exact hω.mono fun k hk ↦ not_le.mp hk

private lemma card_Ico_cube_le (r : ℕ) :
    ((Finset.Ico ((r + 1) ^ 3) ((r + 2) ^ 3)).card : ℝ) ≤ 7 * ((r : ℝ) + 1) ^ 2 := by
  rw [Nat.card_Ico]
  have hle : (r + 1) ^ 3 ≤ (r + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  rw [Nat.cast_sub hle]; push_cast
  have h1 : ((r : ℝ) + 2) ^ 3 - ((r : ℝ) + 1) ^ 3 = 3 * (r : ℝ) ^ 2 + 9 * (r : ℝ) + 7 := by ring
  have h2 : 7 * ((r : ℝ) + 1) ^ 2 = 7 * (r : ℝ) ^ 2 + 14 * (r : ℝ) + 7 := by ring
  nlinarith [sq_nonneg (r : ℝ)]

private lemma sum_Ico_cube_inv_sq_le (r : ℕ) :
    ∑ j ∈ Finset.Ico ((r + 1) ^ 3 : ℕ) ((r + 2) ^ 3), (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤
      7 / ((r : ℝ) + 1) ^ 4 := by
  let I : Finset ℕ := Finset.Ico ((r + 1) ^ 3) ((r + 2) ^ 3)
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hterm : ∀ j ∈ I, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ (1 : ℝ) / ((r : ℝ) + 1) ^ 6 := fun j hj ↦ by
    have hj_ge : (((r + 1) ^ 3 : ℕ) : ℝ) ≤ (j : ℝ) :=
      Nat.cast_le.mpr (Finset.mem_Ico.mp hj).1
    push_cast at hj_ge
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
    calc ((r : ℝ) + 1) ^ 6 = (((r : ℝ) + 1) ^ 3) ^ 2 := by ring
      _ ≤ ((j : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  calc ∑ j ∈ I, (1 : ℝ) / ((j : ℝ) + 1) ^ 2
      ≤ ∑ _ ∈ I, ((1 : ℝ) / ((r : ℝ) + 1) ^ 6) := Finset.sum_le_sum hterm
    _ = (I.card : ℝ) * ((1 : ℝ) / ((r : ℝ) + 1) ^ 6) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (7 * ((r : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((r : ℝ) + 1) ^ 6) :=
        mul_le_mul_of_nonneg_right (card_Ico_cube_le r) (by positivity)
    _ = 7 / ((r : ℝ) + 1) ^ 4 := by field_simp

private lemma tendsto_stoppedProcess_sub_eventually_eq_untopA
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousBracketMartingale ℱ M A P) {ω : Ω}
    (hω : Tendsto (fun t ↦ A t ω) atTop atTop) (j : ℕ) :
    let τ (k : ℕ) : Ω → WithTop ℝ≥0 := hittingAfter A (Set.Ici (k : ℝ)) 0
    ∀ᶠ N : ℕ in atTop,
      (stoppedProcess M (τ (j + 1)) (N : ℝ≥0) ω - stoppedProcess M (τ j) (N : ℝ≥0) ω) =
        M (τ (j + 1) ω).untopA ω - M (τ j ω).untopA ω := by
  intro τ
  obtain ⟨T, hT⟩ := eventually_atTop.mp (Filter.tendsto_atTop.mp hω ((j + 1 : ℕ) : ℝ))
  have hle_T : τ (j + 1) ω ≤ (T : WithTop ℝ≥0) := by
    rw [isClosed_Ici.hittingAfter_le_iff (h.continuous_right ω)]
    exact ⟨T, ⟨zero_le, le_rfl⟩, hT T le_rfl⟩
  cases hτ₂ : τ (j + 1) ω with
  | top => rw [hτ₂] at hle_T; exact absurd hle_T (WithTop.not_top_le_coe _)
  | coe c₂ =>
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (c₂ : ℝ)
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hc₂N : c₂ ≤ (N : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]; exact hN₀.trans (Nat.cast_le.mpr hN)
    have hle₂ : τ (j + 1) ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0) := by
      rw [hτ₂]; exact WithTop.coe_le_coe.mpr hc₂N
    have hle₁ : τ j ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0) :=
      (hittingAfter_Ici_mono h.continuous_right (by exact_mod_cast Nat.le_succ j) ω).trans hle₂
    rw [stoppedProcess_eq_of_ge hle₂, stoppedProcess_eq_of_ge hle₁, hτ₂]

private lemma cube_step_lintegral_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousBracketMartingale ℱ M A P)
    {E_inf : Set Ω} (hE_inf_meas : MeasurableSet E_inf)
    (hE_inf_sub : E_inf ⊆ {ω | Tendsto (fun t ↦ A t ω) atTop atTop}) (r : ℕ) :
    let τ (k : ℕ) : Ω → WithTop ℝ≥0 := hittingAfter A (Set.Ici (k : ℝ)) 0
    let Δ (j : ℕ) (ω : Ω) : ℝ := M (τ (j + 1) ω).untopA ω - M (τ j ω).untopA ω
    ∫⁻ ω, ENNReal.ofReal (E_inf.indicator
      (fun ω' ↦ (∑ j ∈ Finset.Ico ((r + 1) ^ 3) ((r + 2) ^ 3), Δ j ω' / ((j : ℝ) + 1)) ^ 2) ω) ∂P ≤
      ENNReal.ofReal (7 / ((r : ℝ) + 1) ^ 4) := by
  intro τ Δ
  let I : Finset ℕ := Finset.Ico ((r + 1) ^ 3) ((r + 2) ^ 3)
  let D (k : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
    stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω
  let fN (N : ℕ) (ω : Ω) : ENNReal := ENNReal.ofReal (E_inf.indicator
    (fun ω' ↦ (∑ j ∈ I, D j N ω' / ((j : ℝ) + 1)) ^ 2) ω)
  have hfN_meas (N : ℕ) : Measurable (fN N) :=
    (((Finset.measurable_sum _ fun j _ ↦
      (((martingale_stoppedProcess_hittingAfter_sub h j).stronglyAdapted (N : ℝ≥0)).measurable.mono
        (ℱ.le _) le_rfl).div_const _).pow_const 2).indicator hE_inf_meas).ennreal_ofReal
  have hliminf : ∀ ω, ENNReal.ofReal (E_inf.indicator
      (fun ω' ↦ (∑ j ∈ I, Δ j ω' / ((j : ℝ) + 1)) ^ 2) ω) ≤
      liminf (fun N ↦ fN N ω) atTop := by
    intro ω
    by_cases hω : ω ∈ E_inf
    · refine le_of_eq (Tendsto.liminf_eq ?_).symm
      have hall : ∀ᶠ N : ℕ in atTop, ∀ j ∈ I, D j N ω = Δ j ω :=
        eventually_all_finset _ |>.mpr fun j _ ↦
          tendsto_stoppedProcess_sub_eventually_eq_untopA h (hE_inf_sub hω) j
      refine tendsto_nhds_of_eventually_eq (hall.mono fun N hN ↦ ?_)
      simp only [fN, Set.indicator_of_mem hω]
      congr 2
      exact Finset.sum_congr rfl fun j hj ↦ by rw [hN j hj]
    · simp [fN, Set.indicator_of_notMem hω]
  calc ∫⁻ ω, ENNReal.ofReal (E_inf.indicator
        (fun ω' ↦ (∑ j ∈ I, Δ j ω' / ((j : ℝ) + 1)) ^ 2) ω) ∂P
      ≤ ∫⁻ ω, liminf (fun N ↦ fN N ω) atTop ∂P := lintegral_mono hliminf
    _ ≤ liminf (fun N ↦ ∫⁻ ω, fN N ω ∂P) atTop := lintegral_liminf_le hfN_meas
    _ ≤ ENNReal.ofReal (7 / ((r : ℝ) + 1) ^ 4) := by
        refine liminf_le_of_frequently_le' (Frequently.of_forall fun N ↦ ?_)
        have hsum_L2 : MemLp (fun ω ↦ ∑ j ∈ I, D j N ω / ((j : ℝ) + 1)) 2 P := by
          refine Finset.induction_on I (by simp) ?_
          intro j s hjs ih
          have heq : (fun ω ↦ ∑ i ∈ insert j s, D i N ω / ((i : ℝ) + 1)) =
              (fun ω ↦ D j N ω / ((j : ℝ) + 1)) +
                fun ω ↦ ∑ i ∈ s, D i N ω / ((i : ℝ) + 1) := by
            ext ω; simp [Finset.sum_insert hjs]
          rw [heq]; exact (memLp_stoppedProcess_hittingAfter_sub_div h j N).add ih
        have h_ind_int : Integrable (E_inf.indicator fun ω' ↦
            (∑ j ∈ I, D j N ω' / ((j : ℝ) + 1)) ^ 2) P :=
          hsum_L2.integrable_sq.mono'
            ((((Finset.measurable_sum _ fun j _ ↦
              (((martingale_stoppedProcess_hittingAfter_sub h j).stronglyAdapted
                (N : ℝ≥0)).measurable.mono (ℱ.le _) le_rfl).div_const _
              ).pow_const 2).indicator hE_inf_meas).aestronglyMeasurable)
            (.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
              exact Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) ω)
        dsimp only [fN]
        rw [← ofReal_integral_eq_lintegral_ofReal h_ind_int
          (.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
        refine ENNReal.ofReal_le_ofReal ?_
        exact ((integral_mono h_ind_int hsum_L2.integrable_sq fun ω ↦
          Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) ω).trans
          (integral_sq_sum_Ico_stoppedProcess_sub_le h ((r + 1) ^ 3) ((r + 2) ^ 3) N)).trans
          (sum_Ico_cube_inv_sq_le r)

private lemma block_osc_lintegral_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousBracketMartingale ℱ M A P)
    {E_inf : Set Ω} (hE_inf_meas : MeasurableSet E_inf)
    (hE_inf_sub : E_inf ⊆ {ω | Tendsto (fun t ↦ A t ω) atTop atTop}) (r : ℕ) :
    let τ (k : ℕ) : Ω → WithTop ℝ≥0 := hittingAfter A (Set.Ici (k : ℝ)) 0
    let Δ (j : ℕ) (ω : Ω) : ℝ := M (τ (j + 1) ω).untopA ω - M (τ j ω).untopA ω
    ∫⁻ ω, ENNReal.ofReal (E_inf.indicator
      (fun ω' ↦ (∑ j ∈ Finset.Ico ((r + 1) ^ 3) ((r + 2) ^ 3),
        |Δ j ω' / ((j : ℝ) + 1)|) ^ 2) ω) ∂P ≤
      ENNReal.ofReal (49 / ((r : ℝ) + 1) ^ 2) := by
  intro τ Δ
  let I : Finset ℕ := Finset.Ico ((r + 1) ^ 3) ((r + 2) ^ 3)
  let D (k : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
    stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω
  let gN (N : ℕ) (ω : Ω) : ENNReal := ENNReal.ofReal (E_inf.indicator
    (fun ω' ↦ (∑ j ∈ I, |D j N ω' / ((j : ℝ) + 1)|) ^ 2) ω)
  have hgN_meas (N : ℕ) : Measurable (gN N) :=
    (((Finset.measurable_sum _ fun j _ ↦ continuous_abs.measurable.comp
      ((((martingale_stoppedProcess_hittingAfter_sub h j).stronglyAdapted
        (N : ℝ≥0)).measurable.mono (ℱ.le _) le_rfl).div_const _)
      ).pow_const 2).indicator hE_inf_meas).ennreal_ofReal
  have hliminf : ∀ ω, ENNReal.ofReal (E_inf.indicator
      (fun ω' ↦ (∑ j ∈ I, |Δ j ω' / ((j : ℝ) + 1)|) ^ 2) ω) ≤
      liminf (fun N ↦ gN N ω) atTop := by
    intro ω
    by_cases hω : ω ∈ E_inf
    · refine le_of_eq (Tendsto.liminf_eq ?_).symm
      have hall : ∀ᶠ N : ℕ in atTop, ∀ j ∈ I, D j N ω = Δ j ω :=
        eventually_all_finset _ |>.mpr fun j _ ↦
          tendsto_stoppedProcess_sub_eventually_eq_untopA h (hE_inf_sub hω) j
      refine tendsto_nhds_of_eventually_eq (hall.mono fun N hN ↦ ?_)
      simp only [gN, Set.indicator_of_mem hω]
      congr 2
      exact Finset.sum_congr rfl fun j hj ↦ by rw [hN j hj]
    · simp [gN, Set.indicator_of_notMem hω]
  calc ∫⁻ ω, ENNReal.ofReal (E_inf.indicator
        (fun ω' ↦ (∑ j ∈ I, |Δ j ω' / ((j : ℝ) + 1)|) ^ 2) ω) ∂P
      ≤ ∫⁻ ω, liminf (fun N ↦ gN N ω) atTop ∂P := lintegral_mono hliminf
    _ ≤ liminf (fun N ↦ ∫⁻ ω, gN N ω ∂P) atTop := lintegral_liminf_le hgN_meas
    _ ≤ ENNReal.ofReal (49 / ((r : ℝ) + 1) ^ 2) := by
        refine liminf_le_of_frequently_le' (Frequently.of_forall fun N ↦ ?_)
        have hcs (ω : Ω) : (∑ j ∈ I, |D j N ω / ((j : ℝ) + 1)|) ^ 2 ≤
            7 * ((r : ℝ) + 1) ^ 2 * ∑ j ∈ I, (D j N ω / ((j : ℝ) + 1)) ^ 2 := by
          have h1 := Finset.sum_mul_sq_le_sq_mul_sq I
            (fun j ↦ |D j N ω / ((j : ℝ) + 1)|) (fun _ ↦ (1 : ℝ))
          simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, sq_abs] at h1
          exact h1.trans (by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (card_Ico_cube_le r)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        have h_int_bnd : Integrable (fun ω ↦ 7 * ((r : ℝ) + 1) ^ 2 *
            ∑ j ∈ I, (D j N ω / ((j : ℝ) + 1)) ^ 2) P :=
          (integrable_finsetSum _ fun j _ ↦
            (memLp_stoppedProcess_hittingAfter_sub_div h j N).integrable_sq).const_mul _
        have h_ind_int : Integrable (E_inf.indicator fun ω' ↦
            (∑ j ∈ I, |D j N ω' / ((j : ℝ) + 1)|) ^ 2) P :=
          h_int_bnd.mono'
            ((((Finset.measurable_sum _ fun j _ ↦ continuous_abs.measurable.comp
              ((((martingale_stoppedProcess_hittingAfter_sub h j).stronglyAdapted
                (N : ℝ≥0)).measurable.mono (ℱ.le _) le_rfl).div_const _)
              ).pow_const 2).indicator hE_inf_meas).aestronglyMeasurable)
            (.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
              exact (Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) ω).trans (hcs ω))
        dsimp only [gN]
        rw [← ofReal_integral_eq_lintegral_ofReal h_ind_int
          (.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ∫ ω, E_inf.indicator (fun ω' ↦ (∑ j ∈ I, |D j N ω' / ((j : ℝ) + 1)|) ^ 2) ω ∂P
            ≤ ∫ ω, 7 * ((r : ℝ) + 1) ^ 2 * ∑ j ∈ I, (D j N ω / ((j : ℝ) + 1)) ^ 2 ∂P :=
              integral_mono h_ind_int h_int_bnd fun ω ↦
                (Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) ω).trans (hcs ω)
          _ = 7 * ((r : ℝ) + 1) ^ 2 * ∑ j ∈ I, ∫ ω, (D j N ω / ((j : ℝ) + 1)) ^ 2 ∂P := by
              rw [integral_const_mul, integral_finsetSum _ fun j _ ↦
                (memLp_stoppedProcess_hittingAfter_sub_div h j N).integrable_sq]
          _ ≤ 7 * ((r : ℝ) + 1) ^ 2 * ∑ j ∈ I, 1 / ((j : ℝ) + 1) ^ 2 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
              have hterm : ∫ ω, (D j N ω / ((j : ℝ) + 1)) ^ 2 ∂P =
                  (1 / ((j : ℝ) + 1) ^ 2) * ∫ ω, D j N ω ^ 2 ∂P := by
                rw [← integral_const_mul]; congr 1; ext ω; field_simp
              rw [hterm]
              exact mul_le_of_le_one_right (by positivity)
                (integral_stoppedProcess_sub_sq_le_one h j N)
          _ ≤ (7 * ((r : ℝ) + 1) ^ 2) * (7 / ((r : ℝ) + 1) ^ 4) :=
              mul_le_mul_of_nonneg_left (sum_Ico_cube_inv_sq_le r) (by positivity)
          _ = 49 / ((r : ℝ) + 1) ^ 2 := by field_simp; ring

private lemma indicator_stoppedProcess_untopA_sub_measurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousBracketMartingale ℱ M A P)
    {E_inf : Set Ω} (hE_inf_meas : MeasurableSet E_inf)
    (hE_inf_sub : E_inf ⊆ {ω | Tendsto (fun t ↦ A t ω) atTop atTop}) (j : ℕ) :
    let τ (k : ℕ) : Ω → WithTop ℝ≥0 := hittingAfter A (Set.Ici (k : ℝ)) 0
    let Δ (k : ℕ) (ω : Ω) : ℝ := M (τ (k + 1) ω).untopA ω - M (τ k ω).untopA ω
    Measurable (fun ω ↦ E_inf.indicator (Δ j) ω) := by
  intro τ Δ
  refine measurable_of_tendsto_metrizable
    (f := fun N ω ↦ E_inf.indicator (fun ω' ↦
      stoppedProcess M (τ (j + 1)) (N : ℝ≥0) ω' - stoppedProcess M (τ j) (N : ℝ≥0) ω') ω)
    (fun N ↦ (((martingale_stoppedProcess_hittingAfter_sub h j).stronglyAdapted
      (N : ℝ≥0)).measurable.mono (ℱ.le _) le_rfl).indicator hE_inf_meas)
    (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  by_cases hω : ω ∈ E_inf
  · simp only [Set.indicator_of_mem hω]
    exact tendsto_nhds_of_eventually_eq
      (tendsto_stoppedProcess_sub_eventually_eq_untopA h (hE_inf_sub hω) j)
  · simp [Set.indicator_of_notMem hω]

private lemma block_diff_lintegral_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousBracketMartingale ℱ M A P)
    {E_inf : Set Ω} (hE_inf_meas : MeasurableSet E_inf)
    (hE_inf_sub : E_inf ⊆ {ω | Tendsto (fun t ↦ A t ω) atTop atTop}) (r : ℕ) :
    let τ (k : ℕ) : Ω → WithTop ℝ≥0 := hittingAfter A (Set.Ici (k : ℝ)) 0
    let Δ (j : ℕ) (ω : Ω) : ℝ := M (τ (j + 1) ω).untopA ω - M (τ j ω).untopA ω
    let T_sum (K : ℕ) (ω : Ω) : ℝ := ∑ j ∈ Finset.range K, Δ j ω / ((j : ℝ) + 1)
    Measurable (fun ω ↦ E_inf.indicator
        (fun ω' ↦ |T_sum ((r + 2) ^ 3) ω' - T_sum ((r + 1) ^ 3) ω'|) ω) ∧
      ∫⁻ ω, ENNReal.ofReal (E_inf.indicator
        (fun ω' ↦ |T_sum ((r + 2) ^ 3) ω' - T_sum ((r + 1) ^ 3) ω'|) ω) ∂P ≤
        ENNReal.ofReal (√7 / ((r : ℝ) + 1) ^ 2) := by
  intro τ Δ T_sum
  let I : Finset ℕ := Finset.Ico ((r + 1) ^ 3) ((r + 2) ^ 3)
  have ha_le : (r + 1) ^ 3 ≤ (r + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h1_meas : Measurable (fun ω ↦ E_inf.indicator
      (fun ω' ↦ |T_sum ((r + 2) ^ 3) ω' - T_sum ((r + 1) ^ 3) ω'|) ω) := by
    have heq : (fun ω ↦ E_inf.indicator
        (fun ω' ↦ |T_sum ((r + 2) ^ 3) ω' - T_sum ((r + 1) ^ 3) ω'|) ω) =
        fun ω ↦ |∑ j ∈ I, E_inf.indicator (Δ j) ω / ((j : ℝ) + 1)| := by
      ext ω
      by_cases hω : ω ∈ E_inf
      · simp [Set.indicator_of_mem hω, T_sum, I, ← Finset.sum_Ico_eq_sub _ ha_le]
      · simp [Set.indicator_of_notMem hω]
    rw [heq]
    exact continuous_abs.measurable.comp (Finset.measurable_sum _ fun j _ ↦
      (indicator_stoppedProcess_untopA_sub_measurable h hE_inf_meas hE_inf_sub j).div_const _)
  refine ⟨h1_meas, ?_⟩
  have hsq : ∀ ω, ENNReal.ofReal (E_inf.indicator
      (fun ω' ↦ |T_sum ((r + 2) ^ 3) ω' - T_sum ((r + 1) ^ 3) ω'|) ω) ^ 2 =
      ENNReal.ofReal (E_inf.indicator
        (fun ω' ↦ (∑ j ∈ I, Δ j ω' / ((j : ℝ) + 1)) ^ 2) ω) := fun ω ↦ by
    by_cases hω : ω ∈ E_inf
    · simp only [Set.indicator_of_mem hω, T_sum, I, ← Finset.sum_Ico_eq_sub _ ha_le,
        sq, ← ENNReal.ofReal_mul (abs_nonneg _), abs_mul_abs_self]
    · simp [Set.indicator_of_notMem hω]
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
    h1_meas.ennreal_ofReal.aemeasurable (g := fun _ ↦ (1 : ℝ≥0∞)) measurable_const.aemeasurable
  simp only [ENNReal.rpow_two, one_pow, lintegral_const, measure_univ, mul_one,
    ENNReal.one_rpow] at hcs
  have h2 := cube_step_lintegral_le h hE_inf_meas hE_inf_sub r
  have h3 : (∫⁻ ω, ENNReal.ofReal (E_inf.indicator
      (fun ω' ↦ |T_sum ((r + 2) ^ 3) ω' - T_sum ((r + 1) ^ 3) ω'|) ω) ^ 2 ∂P) ^
      (1 / 2 : ℝ) ≤ ENNReal.ofReal (√7 / ((r : ℝ) + 1) ^ 2) := by
    simp_rw [hsq]
    refine (ENNReal.rpow_le_rpow h2 (by positivity)).trans ?_
    have hnn : (0 : ℝ) ≤ 7 / ((r : ℝ) + 1) ^ 4 := by positivity
    rw [ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
      show ((r : ℝ) + 1) ^ 4 = (((r : ℝ) + 1) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  exact (by simpa using hcs : ∫⁻ ω, ENNReal.ofReal (E_inf.indicator
    (fun ω' ↦ |T_sum ((r + 2) ^ 3) ω' - T_sum ((r + 1) ^ 3) ω'|) ω) ∂P ≤ _).trans h3

private lemma tsum_block_lintegral_lt_top {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : ℕ → Ω → ℝ} (hf : ∀ r, Measurable (f r)) {C : ℝ} (hC : 0 ≤ C)
    (hbnd : ∀ r, ∫⁻ ω, ENNReal.ofReal (f r ω) ∂P ≤ ENNReal.ofReal (C / ((r : ℝ) + 1) ^ 2)) :
    ∫⁻ ω, ∑' r : ℕ, ENNReal.ofReal (f r ω) ∂P < ⊤ := by
  rw [lintegral_tsum fun r ↦ (hf r).ennreal_ofReal.aemeasurable]
  refine lt_of_le_of_lt (tsum_le_tsum hbnd) ?_
  have hser : Summable (fun r : ℕ ↦ C / ((r : ℝ) + 1) ^ 2) :=
    (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left C
      ).congr fun r ↦ by push_cast; ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hser]
  exact ENNReal.ofReal_lt_top

private lemma ae_summable_cube_and_tendsto_blockOsc
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousBracketMartingale ℱ M A P) :
    let τ (k : ℕ) : Ω → WithTop ℝ≥0 := hittingAfter A (Set.Ici (k : ℝ)) 0
    let Δ (j : ℕ) (ω : Ω) : ℝ := M (τ (j + 1) ω).untopA ω - M (τ j ω).untopA ω
    let T_sum (K : ℕ) (ω : Ω) : ℝ := ∑ j ∈ Finset.range K, Δ j ω / ((j : ℝ) + 1)
    let blockOsc (r : ℕ) (ω : Ω) : ℝ :=
      ∑ j ∈ Finset.Ico ((r + 1) ^ 3) ((r + 2) ^ 3), |Δ j ω / ((j : ℝ) + 1)|
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ A t ω) atTop atTop →
      Summable (fun r : ℕ ↦ |T_sum ((r + 2) ^ 3) ω - T_sum ((r + 1) ^ 3) ω|) ∧
        Tendsto (fun r : ℕ ↦ blockOsc r ω) atTop (𝓝 0) := by
  intro τ Δ T_sum blockOsc
  let E_inf : Set Ω := {ω | Tendsto (fun t ↦ A t ω) atTop atTop}
  have hE_inf_meas : MeasurableSet E_inf := by
    have heq : E_inf = ⋂ m : ℕ, ⋃ N : ℕ, {ω | (m : ℝ) ≤ A (N : ℝ≥0) ω} := by
      ext ω; simp only [E_inf, Set.mem_ofPred_eq, mem_iInter, mem_iUnion,
        Filter.tendsto_atTop, Filter.eventually_atTop]
      constructor
      · intro hA m
        obtain ⟨T, hT⟩ := hA (m : ℝ)
        obtain ⟨N, hN⟩ := exists_nat_ge (T : ℝ)
        exact ⟨N, hT (N : ℝ≥0) (by rwa [← NNReal.coe_le_coe, NNReal.coe_natCast])⟩
      · intro hA b
        obtain ⟨m, hm⟩ := exists_nat_ge b
        obtain ⟨N, hN⟩ := hA m
        exact ⟨(N : ℝ≥0), fun t ht ↦ hm.trans (hN.trans (h.monotone_right ω ht))⟩
    rw [heq]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦
      measurableSet_le measurable_const ((h.adapted_right (N : ℝ≥0)).mono (ℱ.le _) le_rfl)
  have h_block_meas (r : ℕ) :
      Measurable (fun ω ↦ E_inf.indicator (fun ω' ↦ blockOsc r ω' ^ 2) ω) := by
    have h_eq : (fun ω ↦ E_inf.indicator (fun ω' ↦ blockOsc r ω' ^ 2) ω) =
        fun ω ↦ (∑ j ∈ Finset.Ico ((r + 1) ^ 3) ((r + 2) ^ 3),
          |E_inf.indicator (Δ j) ω / ((j : ℝ) + 1)|) ^ 2 := by
      ext ω
      by_cases hω : ω ∈ E_inf
      · simp [Set.indicator_of_mem hω, blockOsc]
      · simp [Set.indicator_of_notMem hω]
    rw [h_eq]
    exact (Finset.measurable_sum _ fun j _ ↦ continuous_abs.measurable.comp
      ((indicator_stoppedProcess_untopA_sub_measurable h hE_inf_meas (fun _ hx ↦ hx) j).div_const _)
      ).pow_const 2
  have h1_meas (r : ℕ) : Measurable (fun ω ↦ E_inf.indicator
      (fun ω' ↦ |T_sum ((r + 2) ^ 3) ω' - T_sum ((r + 1) ^ 3) ω'|) ω) :=
    (block_diff_lintegral_le h hE_inf_meas (fun _ hx ↦ hx) r).1
  have h_tsum1 := tsum_block_lintegral_lt_top (P := P) h1_meas (Real.sqrt_nonneg 7)
    fun r ↦ (block_diff_lintegral_le h hE_inf_meas (fun _ hx ↦ hx) r).2
  have h_tsum2 := tsum_block_lintegral_lt_top (P := P) h_block_meas (by norm_num : (0 : ℝ) ≤ 49)
    fun r ↦ block_osc_lintegral_le h hE_inf_meas (fun _ hx ↦ hx) r
  filter_upwards [ae_lt_top (Measurable.tsum fun r ↦ (h1_meas r).ennreal_ofReal) h_tsum1.ne,
    ae_lt_top (Measurable.tsum fun r ↦ (h_block_meas r).ennreal_ofReal) h_tsum2.ne]
    with ω hlt1 hlt2 hA_ω
  have hω_inf : ω ∈ E_inf := hA_ω
  refine ⟨?_, ?_⟩
  · simpa only [Set.indicator_of_mem hω_inf] using
      (ENNReal.summable_toReal hlt1.ne).congr fun r ↦
        ENNReal.toReal_ofReal (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _)
  · have hsum2' : Summable (fun r : ℕ ↦ blockOsc r ω ^ 2) := by
      simpa only [Set.indicator_of_mem hω_inf] using
        (ENNReal.summable_toReal hlt2.ne).congr fun r ↦
          ENNReal.toReal_ofReal (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
    have hsq0 : Tendsto (fun r : ℕ ↦ blockOsc r ω ^ 2) atTop (𝓝 0) := hsum2'.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at hsq0 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hsq0 (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun r hr ↦ ?_⟩
    have h0 : 0 ≤ blockOsc r ω := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h1 := hN r hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    nlinarith

private lemma tendsto_of_cauchy_cube_subseq (a : ℕ → ℝ)
    (hsum : Summable (fun r : ℕ ↦ |∑ j ∈ Finset.range ((r + 2) ^ 3), a j -
      ∑ j ∈ Finset.range ((r + 1) ^ 3), a j|))
    (hblock : Tendsto (fun r : ℕ ↦
      ∑ j ∈ Finset.Ico ((r + 1) ^ 3) ((r + 2) ^ 3), |a j|) atTop (𝓝 0)) :
    ∃ L : ℝ, Tendsto (fun K : ℕ ↦ ∑ j ∈ Finset.range K, a j) atTop (𝓝 L) := by
  let S_sum (K : ℕ) : ℝ := ∑ j ∈ Finset.range K, a j
  obtain ⟨L, hL_sub⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_summable_dist (f := fun r ↦ S_sum ((r + 1) ^ 3))
      (hsum.congr fun r ↦ by rw [Real.dist_eq, abs_sub_comm]))
  refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hL_sub (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hblock (ε / 2) (half_pos hε)
  let N₀ : ℕ := max N₁ N₂
  refine ⟨(N₀ + 1) ^ 3, fun K hK ↦ ?_⟩
  let F := (Finset.range (K + 2)).filter fun r ↦ N₀ ≤ r ∧ (r + 1) ^ 3 ≤ K
  have hF_ne : F.Nonempty := ⟨N₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((Nat.le_add_right N₀ 1).trans
      ((Nat.le_self_pow three_ne_zero (N₀ + 1)).trans (hK.trans (Nat.le_succ K))))),
    le_rfl, hK⟩⟩
  let r := F.max' hF_ne
  obtain ⟨_, hrN₀, hr_lo⟩ := Finset.mem_filter.mp (Finset.max'_mem F hF_ne)
  have hr_hi : K < (r + 2) ^ 3 := by
    by_contra! hge
    have hr1_mem : r + 1 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have h1 : r + 2 ≤ K := (Nat.le_self_pow three_ne_zero (r + 2)).trans hge
      omega), Nat.le_succ_of_le hrN₀, hge⟩
    exact Nat.not_lt_of_ge (Finset.le_max' F (r + 1) hr1_mem) (Nat.lt_succ_self r)
  have h_osc_le : |S_sum K - S_sum ((r + 1) ^ 3)| ≤
      ∑ j ∈ Finset.Ico ((r + 1) ^ 3) ((r + 2) ^ 3), |a j| := by
    dsimp only [S_sum]; rw [← Finset.sum_Ico_eq_sub _ hr_lo]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hr_hi.le)
        fun _ _ _ ↦ abs_nonneg _)
  have h1 := hN₁ r (le_trans (le_max_left N₁ N₂) hrN₀)
  have h2 := hN₂ r (le_trans (le_max_right N₁ N₂) hrN₀)
  rw [Real.dist_eq] at h1 ⊢
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at h2
  linarith [abs_sub_le (S_sum K) (S_sum ((r + 1) ^ 3)) L]

private lemma tendsto_sum_stoppedProcess_sub_div_ae_of_tendsto_atTop
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousBracketMartingale ℱ M A P) :
    let τ (k : ℕ) : Ω → WithTop ℝ≥0 := hittingAfter A (Set.Ici (k : ℝ)) 0
    let Δ (j : ℕ) (ω : Ω) : ℝ := M (τ (j + 1) ω).untopA ω - M (τ j ω).untopA ω
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ A t ω) atTop atTop →
      ∃ L : ℝ, Tendsto (fun K : ℕ ↦ ∑ j ∈ Finset.range K, Δ j ω / ((j : ℝ) + 1)) atTop (𝓝 L) := by
  intro τ Δ
  filter_upwards [ae_summable_cube_and_tendsto_blockOsc h] with ω hω hA_ω
  exact tendsto_of_cauchy_cube_subseq (fun j ↦ Δ j ω / ((j : ℝ) + 1)) (hω hA_ω).1 (hω hA_ω).2

/-- **Liptser's Strong Law of Large Numbers (1980)** for continuous bracket martingales:
if `(M, A)` is a continuous bracket martingale on a probability space `(Ω, ℱ, P)`, then for
`P`-almost every `ω` such that `A t ω → ∞` as `t → ∞`, we have `M t ω / A t ω → 0` as `t → ∞`. -/
theorem tendsto_div_bracket_ae_zero_of_tendsto_atTop
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousBracketMartingale ℱ M A P) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ A t ω) atTop atTop →
      Tendsto (fun t ↦ M t ω / A t ω) atTop (𝓝 0) := by
  let τ (k : ℕ) : Ω → WithTop ℝ≥0 := hittingAfter A (Set.Ici (k : ℝ)) 0
  let D (k : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
    stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω
  let R (k : ℕ) (ω : Ω) : ℝ≥0∞ :=
    ⨆ N : ℕ, ENNReal.ofReal (sSup ((fun t ↦ |D k t ω|) '' Set.Icc 0 (N : ℝ≥0)))
  let Δ (j : ℕ) (ω : Ω) : ℝ := M (τ (j + 1) ω).untopA ω - M (τ j ω).untopA ω
  have hR_bound (k : ℕ) (t : ℝ≥0) (ω : Ω) : ENNReal.ofReal |D k t ω| ≤ R k ω := by
    obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
    refine le_trans ?_ (le_iSup _ N)
    exact ENNReal.ofReal_le_ofReal (le_csSup
      ((isCompact_Icc (a := (0 : ℝ≥0)) (b := (N : ℝ≥0))).bddAbove_image
        (continuous_stoppedProcess_hittingAfter_sub h k ω).abs.continuousOn)
      ⟨t, ⟨zero_le, by rwa [← NNReal.coe_le_coe, NNReal.coe_natCast]⟩, rfl⟩)
  filter_upwards [tendsto_sup_stoppedProcess_sub_div_ae_zero h,
    tendsto_sum_stoppedProcess_sub_div_ae_of_tendsto_atTop h] with ω hR_ω hT_sum
  intro hA_ω
  obtain ⟨L_sum, hL_sum⟩ := hT_sum hA_ω
  have h_kron :
      Tendsto (fun K : ℕ ↦ ((K : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range K, Δ j ω) atTop (𝓝 0) :=
    Real.tendsto_inv_mul_sum_range_zero_of_tendsto_sum_div
      (by norm_num) (fun _ _ hij ↦ by gcongr)
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop) hL_sum
  have hR_toReal_zero : Tendsto (fun K : ℕ ↦ (R K ω).toReal / ((K : ℝ) + 1)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hR_ω m)
    refine ⟨N, fun K hK ↦ ?_⟩
    have hlt := hN K hK
    have htoReal : (R K ω).toReal < (1 / ((m : ℝ) + 1)) * ((K : ℝ) + 1) := by
      have h1 := (ENNReal.toReal_lt_toReal (ne_top_of_lt hlt) ENNReal.ofReal_ne_top).mpr hlt
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg (by positivity))]
    have hdiv_lt : (R K ω).toReal / ((K : ℝ) + 1) < 1 / ((m : ℝ) + 1) :=
      (div_lt_iff₀ (by positivity)).mpr (by linarith)
    refine hdiv_lt.trans ((one_div_lt (by positivity : (0 : ℝ) < (m : ℝ) + 1) hε).mpr ?_)
    linarith [show (m : ℝ) < (m : ℝ) + 1 by linarith]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp h_kron (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hR_toReal_zero (ε / 4) (by positivity)
  obtain ⟨N_fin, hN_fin⟩ := eventually_atTop.mp (hR_ω 0)
  let K₀ : ℕ := max 1 (max N₁ (max N₂ N_fin))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (Filter.tendsto_atTop.mp hA_ω (K₀ : ℝ))
  refine ⟨T₀, fun t ht ↦ ?_⟩
  have hAt_ge : (K₀ : ℝ) ≤ A t ω := hT₀ t ht
  have hK₀_pos : 1 ≤ K₀ := le_max_left 1 _
  have hAt_pos : 0 < A t ω := lt_of_lt_of_le (by exact_mod_cast hK₀_pos) hAt_ge
  let K : ℕ := ⌊A t ω⌋₊
  have hK_ge : K₀ ≤ K := Nat.le_floor hAt_ge
  have hK_pos : 1 ≤ K := hK₀_pos.trans hK_ge
  have hK_pos_real : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hK_le_At : (K : ℝ) ≤ A t ω := Nat.floor_le hAt_pos.le
  have hAt_lt_K1 : A t ω < (K : ℝ) + 1 := Nat.lt_floor_add_one (A t ω)
  have hτ_le_t : ∀ j ≤ K, τ j ω ≤ (t : WithTop ℝ≥0) := fun j hj ↦ by
    dsimp only [τ]
    rw [isClosed_Ici.hittingAfter_le_iff (h.continuous_right ω)]
    exact ⟨t, ⟨zero_le, le_rfl⟩, (Nat.cast_le.mpr hj).trans hK_le_At⟩
  have ht_le_τK1 : (t : WithTop ℝ≥0) ≤ τ (K + 1) ω := by
    by_contra! hlt
    cases hτ : τ (K + 1) ω with
    | top => rw [hτ] at hlt; exact not_lt_of_ge le_top hlt
    | coe c =>
      have hc_le : τ (K + 1) ω ≤ (c : WithTop ℝ≥0) := hτ.le
      dsimp only [τ] at hc_le
      rw [isClosed_Ici.hittingAfter_le_iff (h.continuous_right ω)] at hc_le
      obtain ⟨u, huc, huk⟩ := hc_le
      have hct : c ≤ t := WithTop.coe_le_coe.mp ((hτ ▸ hlt).le)
      have hAt_ge_K1 : ((K + 1 : ℕ) : ℝ) ≤ A t ω :=
        huk.trans (h.monotone_right ω (huc.2.trans hct))
      push_cast at hAt_ge_K1
      linarith
  have h_tel : M t ω = (∑ j ∈ Finset.range K, Δ j ω) + D K t ω := by
    have hsum : ∑ j ∈ Finset.range K, Δ j ω = M (τ K ω).untopA ω := by
      have h0 : M (τ 0 ω).untopA ω = 0 := by
        have hτ0 : τ 0 ω ≤ ((0 : ℝ≥0) : WithTop ℝ≥0) := by
          change hittingAfter A (Set.Ici ((0 : ℕ) : ℝ)) 0 ω ≤ ((0 : ℝ≥0) : WithTop ℝ≥0)
          rw [isClosed_Ici.hittingAfter_le_iff (h.continuous_right ω)]
          exact ⟨0, ⟨le_rfl, le_rfl⟩, by simp [h.eval_zero_right]⟩
        cases h0' : τ 0 ω with
        | top => rw [h0'] at hτ0; exact absurd hτ0 (WithTop.not_top_le_coe _)
        | coe c =>
          rw [h0'] at hτ0
          have hc0 : c = 0 := le_bot_iff.mp (WithTop.coe_le_coe.mp hτ0)
          simp [hc0, h.eval_zero_left]
      dsimp only [Δ]
      rw [Finset.sum_range_sub (fun j ↦ M (τ j ω).untopA ω) K, h0, sub_zero]
    have hDK : D K t ω = M t ω - M (τ K ω).untopA ω := by
      dsimp only [D]
      rw [stoppedProcess_eq_of_le ht_le_τK1, stoppedProcess_eq_of_ge (hτ_le_t K le_rfl)]
    linarith
  have hD_abs_le : |D K t ω| ≤ (R K ω).toReal := by
    have h1 := hR_bound K t ω
    have hfin : R K ω ≠ ⊤ := ne_top_of_lt (hN_fin K
      ((le_max_right N₂ N_fin).trans ((le_max_right N₁ _).trans
        ((le_max_right 1 _).trans hK_ge))))
    have h2 := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).mpr h1
    rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at h2
  have h_scale {x : ℝ} (hx : 0 ≤ x) (hxK : x / ((K : ℝ) + 1) < ε / 4) : x / A t ω < ε / 2 := by
    have h1_le_K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
    calc x / A t ω ≤ x / (K : ℝ) := div_le_div_of_nonneg_left hx hK_pos_real hK_le_At
      _ = ((K : ℝ) + 1) / (K : ℝ) * (x / ((K : ℝ) + 1)) := by
          field_simp [hK_pos_real.ne', (show (K : ℝ) + 1 ≠ 0 by positivity)]
      _ ≤ 2 * (x / ((K : ℝ) + 1)) := mul_le_mul_of_nonneg_right
          ((div_le_iff₀ hK_pos_real).mpr (by linarith)) (div_nonneg hx (by positivity))
      _ < 2 * (ε / 4) := mul_lt_mul_of_pos_left hxK zero_lt_two
      _ = ε / 2 := by ring
  have hterm1 : |∑ j ∈ Finset.range K, Δ j ω| / A t ω < ε / 2 := by
    have hk1 := hN₁ K ((le_max_left N₁ _).trans ((le_max_right 1 _).trans hK_ge))
    rw [Real.dist_eq, sub_zero, abs_mul,
      abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < (K : ℝ) + 1)), inv_mul_eq_div] at hk1
    exact h_scale (abs_nonneg _) hk1
  have hterm2 : |D K t ω| / A t ω < ε / 2 := by
    have hk2 := hN₂ K ((le_max_left N₂ N_fin).trans ((le_max_right N₁ _).trans
      ((le_max_right 1 _).trans hK_ge)))
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg (by positivity))] at hk2
    exact h_scale (abs_nonneg _)
      ((div_le_div_of_nonneg_right hD_abs_le (by positivity)).trans_lt hk2)
  rw [Real.dist_eq, sub_zero, h_tel, add_div]
  have habs := abs_add_le ((∑ j ∈ Finset.range K, Δ j ω) / A t ω) (D K t ω / A t ω)
  rw [abs_div, abs_div, abs_of_pos hAt_pos] at habs
  linarith

/-- **Non-vacuity witness**: on a nontrivial Wiener probability space `(Ω, mΩ, P)` equipped with a
filtration `ℱ`, there exist a continuous bracket martingale `(M, A)` whose bracket diverges
`A t ω → ∞` as `t → ∞` for every `ω : Ω`. -/
theorem exists_isContinuousBracketMartingale_nontrivial :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (M A : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsContinuousBracketMartingale ℱ M A P ∧
        ∀ ω, Tendsto (fun t ↦ A t ω) atTop atTop := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hnt, _, hc, h0, hW, _, _, _, _, _⟩ :=
    exists_nontrivial_levy_characterization
  exact ⟨Ω, mΩ, P, hP, ℱ, W, fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ), hnt,
    hW.isContinuousBracketMartingale hc (fun ω ↦ congrFun h0 ω),
    fun _ ↦ NNReal.tendsto_coe_atTop.mpr tendsto_id⟩

end BracketLawsOfLargeNumbers

end ProbabilityTheory
