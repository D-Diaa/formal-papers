module

public import PaperLib.Probability.MarkovProcess.PathLawFamily

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Classical Linear Multiplicative Feynman–Kac Formula for Continuous-Path Markov Families

This module proves the classical linear multiplicative Feynman–Kac path-integral representation
and comparison/uniqueness corollaries for forward-time linear evolution PDEs
`∂_t u(t, x) = (L u)(t, x) + q(t, x) u(t, x)` with `u(0, x) = u₀(x)` driven by a continuous-path
Markov law family `P : S → Measure C(ℝ≥0, S)` on a topological Borel space `S` over `D ⊆ S`.

## Main declarations

* `ProbabilityTheory.linearFeynmanKacPayoff`, `ProbabilityTheory.linearFeynmanKacExpectation`,
  `ProbabilityTheory.measurable_linearFeynmanKacPayoff`,
  `ProbabilityTheory.abs_linearFeynmanKacPayoff_le`,
  `ProbabilityTheory.abs_linearFeynmanKacPayoff_le_of_le`,
  `ProbabilityTheory.integrable_linearFeynmanKacPayoff`.
* `ProbabilityTheory.classical_linear_feynman_kac`,
  `ProbabilityTheory.classical_linear_feynman_kac_univ`,
  `ProbabilityTheory.nonneg_of_classical_linear_feynman_kac`,
  `ProbabilityTheory.abs_le_of_classical_linear_feynman_kac`,
  `ProbabilityTheory.eq_zero_of_classical_linear_feynman_kac`.
* `ProbabilityTheory.integral_cos_eval_wienerPathLaw`,
  `ProbabilityTheory.wienerPathLaw_cos_feynman_kac`,
  `ProbabilityTheory.constPathLaw_spacetime_feynman_kac_Icc`,
  `ProbabilityTheory.exists_discontinuous_at_zero_ne_linearFeynmanKacExpectation`,
  `ProbabilityTheory.exists_noninvariant_domain_ne_linearFeynmanKacExpectation`.
-/

public section
open MeasureTheory Filter Set
open scoped NNReal Topology

namespace ProbabilityTheory
/-! ### Pathwise linear Feynman–Kac payoff and expectation -/

section LinearFeynmanKacPayoffAndExpectation
variable {S : Type*} [TopologicalSpace S]

/-- Pathwise multiplicative Feynman–Kac payoff `u₀ (ω t) * exp (∫ s in 0..t, q (t - s) (ω s))`. -/
@[expose]
noncomputable def linearFeynmanKacPayoff (u₀ : S → ℝ) (q : ℝ → S → ℝ) (t : ℝ≥0) (ω : C(ℝ≥0, S)) :
    ℝ := u₀ (ω t) * Real.exp (∫ s in (0 : ℝ)..(t : ℝ), q ((t : ℝ) - s) (ω (Real.toNNReal s)))

/-- Definitional expansion of `linearFeynmanKacPayoff`. -/
theorem linearFeynmanKacPayoff_def (u₀ : S → ℝ) (q : ℝ → S → ℝ) :
    linearFeynmanKacPayoff u₀ q = fun (t : ℝ≥0) (ω : C(ℝ≥0, S)) ↦
      u₀ (ω t) * Real.exp (∫ s in (0 : ℝ)..(t : ℝ), q ((t : ℝ) - s) (ω (Real.toNNReal s))) := rfl

/-- Pointwise evaluation of `linearFeynmanKacPayoff`. -/
@[simp, grind =]
theorem linearFeynmanKacPayoff_apply (u₀ : S → ℝ) (q : ℝ → S → ℝ) (t : ℝ≥0) (ω : C(ℝ≥0, S)) :
    linearFeynmanKacPayoff u₀ q t ω =
      u₀ (ω t) * Real.exp (∫ s in (0 : ℝ)..(t : ℝ), q ((t : ℝ) - s) (ω (Real.toNNReal s))) := rfl

/-- At horizon `t = 0`, `linearFeynmanKacPayoff` evaluates to `u₀ (ω 0)`. -/
@[grind =]
theorem linearFeynmanKacPayoff_zero (u₀ : S → ℝ) (q : ℝ → S → ℝ) (ω : C(ℝ≥0, S)) :
    linearFeynmanKacPayoff u₀ q 0 ω = u₀ (ω 0) := by simp [linearFeynmanKacPayoff]

/-- Expected linear multiplicative Feynman–Kac value `∫ ω, linearFeynmanKacPayoff u₀ q t ω ∂P x`. -/
@[expose]
noncomputable def linearFeynmanKacExpectation (P : S → Measure C(ℝ≥0, S))
    (u₀ : S → ℝ) (q : ℝ → S → ℝ) (t : ℝ≥0) (x : S) : ℝ := ∫ ω, linearFeynmanKacPayoff u₀ q t ω ∂P x

/-- Definitional expansion of `linearFeynmanKacExpectation`. -/
theorem linearFeynmanKacExpectation_def (P : S → Measure C(ℝ≥0, S))
    (u₀ : S → ℝ) (q : ℝ → S → ℝ) :
    linearFeynmanKacExpectation P u₀ q = fun t x ↦ ∫ ω, linearFeynmanKacPayoff u₀ q t ω ∂P x := rfl

/-- Pointwise evaluation of `linearFeynmanKacExpectation`. -/
@[simp, grind =]
theorem linearFeynmanKacExpectation_apply (P : S → Measure C(ℝ≥0, S))
    (u₀ : S → ℝ) (q : ℝ → S → ℝ) (t : ℝ≥0) (x : S) :
    linearFeynmanKacExpectation P u₀ q t x = ∫ ω, linearFeynmanKacPayoff u₀ q t ω ∂P x := rfl

/-- At `t = 0`, `linearFeynmanKacExpectation P u₀ q 0 x = u₀ x` when `ω 0 = x` `P x`-a.e. -/
theorem linearFeynmanKacExpectation_zero {P : S → Measure C(ℝ≥0, S)} {x : S}
    [IsProbabilityMeasure (P x)] (h0 : ∀ᵐ ω ∂P x, ω 0 = x) (u₀ : S → ℝ) (q : ℝ → S → ℝ) :
    linearFeynmanKacExpectation P u₀ q 0 x = u₀ x := by
  rw [linearFeynmanKacExpectation_apply]
  have hae : (fun ω ↦ linearFeynmanKacPayoff u₀ q 0 ω) =ᵐ[P x] fun _ ↦ u₀ x := by
    filter_upwards [h0] with ω hω using by simp [hω]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Nonnegativity of `linearFeynmanKacExpectation` when `u₀ ≥ 0` on a path-invariant set `D`. -/
theorem linearFeynmanKacExpectation_nonneg {P : S → Measure C(ℝ≥0, S)} {x : S}
    {D : Set S} (hsupp : ∀ᵐ ω ∂P x, ∀ s : ℝ≥0, ω s ∈ D) {u₀ : S → ℝ} (hu₀ : ∀ y ∈ D, 0 ≤ u₀ y)
    (q : ℝ → S → ℝ) (t : ℝ≥0) : 0 ≤ linearFeynmanKacExpectation P u₀ q t x := by
  rw [linearFeynmanKacExpectation_apply]; refine integral_nonneg_of_ae ?_
  filter_upwards [hsupp] with ω hω using mul_nonneg (hu₀ (ω t) (hω t)) (Real.exp_nonneg _)

/-- Pathwise absolute-value bound on `linearFeynmanKacPayoff` along any trajectory in `D`. -/
theorem abs_linearFeynmanKacPayoff_le {D : Set S} {u₀ : S → ℝ} {M₀ : ℝ}
    (hu₀ : ∀ y ∈ D, |u₀ y| ≤ M₀) {q : ℝ → S → ℝ} {t : ℝ≥0} {Mq : ℝ}
    (hq : ∀ r ∈ Icc (0 : ℝ) (t : ℝ), ∀ y ∈ D, |q r y| ≤ Mq) {ω : C(ℝ≥0, S)} (hω : ∀ s, ω s ∈ D) :
    |linearFeynmanKacPayoff u₀ q t ω| ≤ max M₀ 0 * Real.exp (max Mq 0 * (t : ℝ)) := by
  rw [linearFeynmanKacPayoff_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul ((hu₀ (ω t) (hω t)).trans (le_max_left _ _))
    (Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)) (Real.exp_nonneg _) (le_max_right _ _)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := max Mq 0) (a := (0 : ℝ))
    (b := (t : ℝ)) (f := fun s ↦ q ((t : ℝ) - s) (ω (Real.toNNReal s))) fun s hs ↦ by
      rw [uIoc_of_le (NNReal.coe_nonneg t), mem_Ioc] at hs
      exact (Real.norm_eq_abs _).trans_le ((hq ((t : ℝ) - s) ⟨by linarith [hs.2],
        by linarith [hs.1]⟩ _ (hω _)).trans (le_max_left _ _))
  simpa [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg t), mul_comm] using hle

end LinearFeynmanKacPayoffAndExpectation

section LinearFeynmanKacMarkovZero
variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- Under `IsMarkovPathLawFamily P`, `linearFeynmanKacExpectation P u₀ q 0 x` recovers `u₀ x`. -/
theorem IsMarkovPathLawFamily.linearFeynmanKacExpectation_zero {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (u₀ : S → ℝ) (q : ℝ → S → ℝ) (x : S) :
    linearFeynmanKacExpectation P u₀ q 0 x = u₀ x := by
  have := hP.isProbabilityMeasure x
  exact ProbabilityTheory.linearFeynmanKacExpectation_zero (hP.ae_eval_zero_eq x) u₀ q
end LinearFeynmanKacMarkovZero

section LinearFeynmanKacMeasurabilityAndBounds
variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]

private lemma integrable_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (C : ℝ) {f : α → ℝ} (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hC x))

private lemma intervalIntegrable_of_bdd (C : ℝ) {f : ℝ → ℝ} {a b : ℝ} (hf : Measurable f)
    (hC : ∀ x ∈ uIcc a b, |f x| ≤ C) : IntervalIntegrable f volume a b :=
  MeasureTheory.IntegrableOn.intervalIntegrable
    (Integrable.mono' (integrableOn_const (C := C) (hs := by simp)) hf.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_uIcc).mpr
        (Eventually.of_forall fun x hx ↦ (Real.norm_eq_abs _).trans_le (hC x hx))))

/-- Joint measurability of `(t, ω) ↦ linearFeynmanKacPayoff u₀ q t ω` when `u₀` is measurable and
`q` is jointly measurable on `ℝ × S`. -/
theorem measurable_linearFeynmanKacPayoff {u₀ : S → ℝ} (hu₀ : Measurable u₀)
    {q : ℝ → S → ℝ} (hq : Measurable (Function.uncurry q)) :
    Measurable (fun p : ℝ≥0 × C(ℝ≥0, S) ↦ linearFeynmanKacPayoff u₀ q p.1 p.2) := by
  have hInt : Measurable (fun p : ℝ≥0 × C(ℝ≥0, S) ↦
      ∫ s in (0 : ℝ)..(p.1 : ℝ), q ((p.1 : ℝ) - s) (p.2 (Real.toNNReal s))) :=
    measurable_intervalIntegral_zero (g := fun p : ℝ≥0 × C(ℝ≥0, S) ↦ (p.1 : ℝ))
      (NNReal.continuous_coe.measurable.comp measurable_fst) (fun p ↦ NNReal.coe_nonneg p.1)
      (hq.comp (((NNReal.continuous_coe.measurable.comp measurable_fst.fst).sub
        measurable_snd).prodMk ((continuous_eval.comp continuous_swap).measurable.comp
          ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst.snd))))
  exact (hu₀.comp (continuous_eval.comp continuous_swap).measurable).mul
    (Real.continuous_exp.measurable.comp hInt)

/-- Signed pathwise bound `|linearFeynmanKacPayoff u₀ q t ω| ≤ M₀ * exp (K * t)` when `q ≤ K`. -/
theorem abs_linearFeynmanKacPayoff_le_of_le {D : Set S} {u₀ : S → ℝ} {M₀ : ℝ}
    (hu₀ : ∀ y ∈ D, |u₀ y| ≤ M₀) {q : ℝ → S → ℝ} (hq_meas : Measurable (Function.uncurry q))
    {t : ℝ≥0} (hq_bdd : ∃ Mq, ∀ r ∈ Icc (0 : ℝ) (t : ℝ), ∀ y ∈ D, |q r y| ≤ Mq)
    {K : ℝ} (hq_le : ∀ r ∈ Icc (0 : ℝ) (t : ℝ), ∀ y ∈ D, q r y ≤ K)
    {ω : C(ℝ≥0, S)} (hω : ∀ s : ℝ≥0, ω s ∈ D) :
    |linearFeynmanKacPayoff u₀ q t ω| ≤ M₀ * Real.exp (K * (t : ℝ)) := by
  rcases hq_bdd with ⟨Mq, hMq⟩
  rw [linearFeynmanKacPayoff_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul (hu₀ (ω t) (hω t)) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
    ((abs_nonneg _).trans (hu₀ (ω t) (hω t)))
  have hint := intervalIntegrable_of_bdd Mq
    (hq_meas.comp ((measurable_const.sub measurable_id).prodMk
      (ω.continuous.measurable.comp measurable_real_toNNReal))) fun s hs ↦ by
      rw [uIcc_of_le (NNReal.coe_nonneg t), mem_Icc] at hs
      exact hMq ((t : ℝ) - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ _ (hω (Real.toNNReal s))
  exact (intervalIntegral.integral_mono_on (NNReal.coe_nonneg t) hint intervalIntegrable_const
    fun s hs ↦ hq_le ((t : ℝ) - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ _
      (hω (Real.toNNReal s))).trans_eq (by simp [mul_comm])

/-- Bochner integrability of `linearFeynmanKacPayoff u₀ q t` under a finite measure supported on
trajectories staying in a measurable set `D ⊆ S`. -/
theorem integrable_linearFeynmanKacPayoff {μ : Measure C(ℝ≥0, S)} [IsFiniteMeasure μ]
    {D : Set S} (hD_meas : MeasurableSet D) (hsupp : ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, ω s ∈ D)
    {u₀ : S → ℝ} (hu₀_meas : Measurable (D.indicator u₀)) {M₀ : ℝ} (hu₀_bdd : ∀ y ∈ D, |u₀ y| ≤ M₀)
    {q : ℝ → S → ℝ} (hq_meas : Measurable (Function.uncurry q)) {t : ℝ≥0} {Mq : ℝ}
    (hq_bdd : ∀ r ∈ Icc (0 : ℝ) (t : ℝ), ∀ y ∈ D, |q r y| ≤ Mq) :
    Integrable (linearFeynmanKacPayoff u₀ q t) μ := by
  let qT : ℝ → S → ℝ := fun r y ↦ (Icc (0 : ℝ) (t : ℝ) ×ˢ D).indicator (Function.uncurry q) (r, y)
  have hqT_meas : Measurable (Function.uncurry qT) :=
    hq_meas.indicator (measurableSet_Icc.prod hD_meas)
  have hInt : Integrable (linearFeynmanKacPayoff (D.indicator u₀) qT t) μ :=
    integrable_of_bdd (max (max M₀ 0) 0 * Real.exp (max (max Mq 0) 0 * (t : ℝ)))
      ((measurable_linearFeynmanKacPayoff hu₀_meas hqT_meas).comp
        (measurable_const.prodMk measurable_id)) fun ω ↦
        abs_linearFeynmanKacPayoff_le (D := univ) (M₀ := max M₀ 0) (Mq := max Mq 0)
          (fun y _ ↦ by
            by_cases hy : y ∈ D
            · simp only [indicator_of_mem hy]; exact (hu₀_bdd y hy).trans (le_max_left _ _)
            · simp [hy])
          (fun r _ y _ ↦ by
            by_cases hry : (r, y) ∈ Icc (0 : ℝ) (t : ℝ) ×ˢ D
            · simp only [qT, indicator_of_mem hry, Function.uncurry_apply_pair]
              exact (hq_bdd r hry.1 y hry.2).trans (le_max_left _ _)
            · simp [qT, hry]) (fun _ ↦ trivial)
  refine hInt.congr ?_; filter_upwards [hsupp] with ω hω
  simp only [linearFeynmanKacPayoff_apply, indicator_of_mem (hω t)]; congr 2
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
  rw [uIoc_of_le (NNReal.coe_nonneg t), mem_Ioc] at hs
  have hmem : ((t : ℝ) - s, ω (Real.toNNReal s)) ∈ Icc (0 : ℝ) (t : ℝ) ×ˢ D :=
    ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, hω (Real.toNNReal s)⟩
  simp [qT, hmem]
end LinearFeynmanKacMeasurabilityAndBounds

/-! ### Classical linear Feynman–Kac representation theorem and comparison corollaries -/
section ClassicalLinearFeynmanKacHelpers

private lemma exp_intervalIntegral_sub_eq {a : ℝ → ℝ} {T : ℝ}
    (ha : IntervalIntegrable a volume 0 T) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂)
    (hs₂ : s₂ ≤ T) :
    Real.exp (∫ τ in (0 : ℝ)..s₂, a τ) - Real.exp (∫ τ in (0 : ℝ)..s₁, a τ) =
      ∫ σ in s₁..s₂, a σ * Real.exp (∫ τ in (0 : ℝ)..σ, a τ) := by
  let F : ℝ → ℝ := fun σ ↦ ∫ τ in (0 : ℝ)..σ, a τ
  have hsub : uIcc s₁ s₂ ⊆ uIcc 0 T := by
    rw [uIcc_of_le hs₁₂, uIcc_of_le (hs₁.trans (hs₁₂.trans hs₂))]; exact Icc_subset_Icc hs₁ hs₂
  have hF_ac : AbsolutelyContinuousOnInterval F s₁ s₂ :=
    (ha.absolutelyContinuousOnInterval_intervalIntegral (by simp)).mono hsub
  have hV : ∀ᵐ σ, σ ∈ uIoc s₁ s₂ → HasDerivAt F (a σ) σ := by
    filter_upwards [ha.ae_hasDerivAt_integral] with σ hσ hmem
    exact hσ (hsub (uIoc_subset_uIcc hmem)) 0 (by simp)
  have hftc := hF_ac.integral_fderiv_apply_eq_sub hV (Real.contDiff_exp.of_le le_top)
  have hae : ∀ᵐ σ, σ ∈ uIoc s₁ s₂ → fderiv ℝ Real.exp (F σ) (a σ) = a σ * Real.exp (F σ) :=
    Eventually.of_forall fun σ _ ↦ by
      rw [(Real.hasDerivAt_exp (F σ)).hasFDerivAt.fderiv,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  rw [intervalIntegral.integral_congr_ae hae] at hftc; exact hftc.symm

private lemma ftc_time_reversal_sub {S : Type*} [TopologicalSpace S]
    {u dt_u : ℝ → S → ℝ} {D : Set S} {t η : ℝ} (hη0 : 0 < η)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 t ×ˢ D))
    (hdt_cont : ContinuousOn (Function.uncurry dt_u) (Icc η t ×ˢ D))
    (hderiv_t : ∀ y ∈ D, ∀ r ∈ Icc η t, HasDerivWithinAt (fun τ ↦ u τ y) (dt_u r y) (Icc η t) r)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ t - η) {y : S} (hy : y ∈ D) :
    u (t - s₂) y - u (t - s₁) y = -∫ σ in s₁..s₂, dt_u (t - σ) y := by
  let a := t - s₂; let b := t - s₁
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have haη : η ≤ a := by dsimp [a]; linarith
  have hbt : b ≤ t := by dsimp [b]; linarith
  have hcont_u : ContinuousOn (fun τ ↦ u τ y) (Icc a b) :=
    hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun τ hτ ↦
      ⟨⟨by dsimp only [id]; linarith [hτ.1], hτ.2.trans hbt⟩, hy⟩
  have hcont_dt : ContinuousOn (fun τ ↦ dt_u τ y) (Icc a b) :=
    hdt_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun τ hτ ↦
      ⟨⟨haη.trans hτ.1, hτ.2.trans hbt⟩, hy⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont_u
    (fun τ hτ ↦ (hderiv_t y hy τ ⟨haη.trans hτ.1.le, hτ.2.le.trans hbt⟩).hasDerivAt
      (Icc_mem_nhds (haη.trans_lt hτ.1) (hτ.2.trans_le hbt)))
    (hcont_dt.intervalIntegrable_of_Icc hab)
  have hrev := intervalIntegral.integral_comp_sub_left (fun ρ ↦ dt_u ρ y) t (a := s₁) (b := s₂)
  dsimp only [a, b] at hftc; linarith

end ClassicalLinearFeynmanKacHelpers

section ClassicalLinearFeynmanKacMain
variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]

private lemma ae_shifted_mem_D {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    {D : Set S} (hD_meas : MeasurableSet D) {x₀ : S}
    (hsupp : ∀ᵐ ω ∂P x₀, ∀ s : ℝ≥0, ω s ∈ D) (s_nn Δ_nn : ℝ≥0) :
    ∀ᵐ ω ∂P x₀, ∀ᵐ ω' ∂P (ω s_nn), ω' Δ_nn ∈ D ∧
      (∀ᵐ τ ∂volume, τ ∈ uIoc (0 : ℝ) (Δ_nn : ℝ) → ω' (Real.toNNReal τ) ∈ D) := by
  have := hP.isProbabilityMeasure x₀
  let Hbad : C(ℝ≥0, S) → ℝ := fun ω' ↦
    Dᶜ.indicator 1 (ω' Δ_nn) + ∫ τ in (0 : ℝ)..(Δ_nn : ℝ), Dᶜ.indicator 1 (ω' (Real.toNNReal τ))
  have hHbad_meas : Measurable Hbad :=
    ((measurable_const.indicator hD_meas.compl).comp (ContinuousMap.measurable_eval Δ_nn)).add
      (measurable_intervalIntegral_zero measurable_const (fun _ ↦ NNReal.coe_nonneg Δ_nn)
        ((measurable_const.indicator hD_meas.compl).comp
          ((continuous_eval.comp continuous_swap).measurable.comp
            ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst))))
  have h1_nonneg : ∀ ω' : C(ℝ≥0, S), 0 ≤ Dᶜ.indicator (1 : S → ℝ) (ω' Δ_nn) := fun ω' ↦ by
    by_cases h : ω' Δ_nn ∈ Dᶜ <;> simp [h]
  have h2_nonneg : ∀ ω' : C(ℝ≥0, S), 0 ≤ ∫ τ in (0 : ℝ)..(Δ_nn : ℝ),
      Dᶜ.indicator (1 : S → ℝ) (ω' (Real.toNNReal τ)) := fun ω' ↦
    intervalIntegral.integral_nonneg (NNReal.coe_nonneg Δ_nn) fun τ _ ↦ by
      by_cases h : ω' (Real.toNNReal τ) ∈ Dᶜ <;> simp [h]
  have hHbad_nonneg : ∀ ω', 0 ≤ Hbad ω' := fun ω' ↦ add_nonneg (h1_nonneg ω') (h2_nonneg ω')
  have hHbad_bdd : ∀ ω', |Hbad ω'| ≤ 1 + (Δ_nn : ℝ) := fun ω' ↦ by
    rw [abs_of_nonneg (hHbad_nonneg ω')]
    have hb1 : Dᶜ.indicator (1 : S → ℝ) (ω' Δ_nn) ≤ 1 := by by_cases h : ω' Δ_nn ∈ Dᶜ <;> simp [h]
    have hb2 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
      (a := (0 : ℝ)) (b := (Δ_nn : ℝ))
      (f := fun τ ↦ Dᶜ.indicator (1 : S → ℝ) (ω' (Real.toNNReal τ))) fun τ _ ↦ by
        rw [Real.norm_eq_abs]; by_cases h : ω' (Real.toNNReal τ) ∈ Dᶜ <;> simp [h]
    rw [Real.norm_eq_abs, abs_of_nonneg (h2_nonneg ω'), sub_zero,
      abs_of_nonneg (NNReal.coe_nonneg Δ_nn), one_mul] at hb2
    exact add_le_add hb1 hb2
  have hmarkov := hP.markov_integral s_nn x₀ (G := fun _ ↦ 1) (H := Hbad)
    (M₁ := 1) (M₂ := 1 + (Δ_nn : ℝ)) measurable_const hHbad_meas (fun _ ↦ by simp) hHbad_bdd
  simp only [one_mul] at hmarkov
  have hshift_zero : (fun ω ↦ Hbad (pathShift s_nn ω)) =ᵐ[P x₀] 0 := by
    filter_upwards [hsupp] with ω hω
    have hA : Dᶜ.indicator (1 : S → ℝ) (pathShift s_nn ω Δ_nn) = 0 :=
      indicator_of_notMem (not_not.mpr (hω (Δ_nn + s_nn))) _
    have heq : (fun τ : ℝ ↦ Dᶜ.indicator (1 : S → ℝ) (pathShift s_nn ω (Real.toNNReal τ))) =
        fun _ ↦ 0 := funext fun τ ↦
      indicator_of_notMem (not_not.mpr (hω (Real.toNNReal τ + s_nn))) _
    dsimp only [Hbad]; rw [hA, heq]; simp
  have hint_outer : Integrable (fun ω ↦ ∫ ω', Hbad ω' ∂P (ω s_nn)) (P x₀) := by
    let κ : Kernel S C(ℝ≥0, S) := ⟨P, hP.measurable⟩
    refine Integrable.mono' (integrable_const (1 + (Δ_nn : ℝ)))
      (((hHbad_meas.stronglyMeasurable.integral_kernel (κ := κ)).comp_measurable
        (ContinuousMap.measurable_eval s_nn)).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    have := hP.isProbabilityMeasure (ω s_nn)
    exact (norm_integral_le_of_norm_le_const (C := 1 + (Δ_nn : ℝ))
      (Eventually.of_forall fun ω' ↦ (Real.norm_eq_abs _).trans_le (hHbad_bdd ω'))).trans_eq
      (by simp)
  have houter_zero : ∫ ω, (∫ ω', Hbad ω' ∂P (ω s_nn)) ∂P x₀ = 0 := by
    rw [← hmarkov, integral_congr_ae hshift_zero, Pi.zero_def, integral_zero]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun ω ↦ integral_nonneg hHbad_nonneg) hint_outer).mp houter_zero]
    with ω hω0
  have := hP.isProbabilityMeasure (ω s_nn)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hHbad_nonneg)
    (integrable_of_bdd (1 + (Δ_nn : ℝ)) hHbad_meas hHbad_bdd)).mp hω0] with ω' hω'0
  simp only [Pi.zero_apply, Hbad] at hω'0
  have h10 : Dᶜ.indicator (1 : S → ℝ) (ω' Δ_nn) = 0 :=
    le_antisymm (by linarith [h2_nonneg ω']) (h1_nonneg ω')
  have h20 : (∫ τ in (0 : ℝ)..(Δ_nn : ℝ), Dᶜ.indicator (1 : S → ℝ) (ω' (Real.toNNReal τ))) = 0 :=
    le_antisymm (by linarith [h1_nonneg ω']) (h2_nonneg ω')
  refine ⟨by_contradiction fun hnot ↦ by simp [hnot] at h10, ?_⟩
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg Δ_nn)] at h20
  have hint_τ : IntegrableOn (fun τ : ℝ ↦ Dᶜ.indicator (1 : S → ℝ) (ω' (Real.toNNReal τ)))
      (Ioc (0 : ℝ) (Δ_nn : ℝ)) volume :=
    Integrable.mono' (integrableOn_const (C := 1) (hs := by simp))
      (((measurable_const.indicator hD_meas.compl).comp
        (ω'.continuous.measurable.comp measurable_real_toNNReal)).aestronglyMeasurable)
      (Eventually.of_forall fun τ ↦ by
        rw [Real.norm_eq_abs]; by_cases h : ω' (Real.toNNReal τ) ∈ Dᶜ <;> simp [h])
  have hae_τ := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun τ ↦ by
    by_cases h : ω' (Real.toNNReal τ) ∈ Dᶜ <;> simp [h]) hint_τ).mp h20
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae_τ
  filter_upwards [hae_τ] with τ hτ hmem
  rw [uIoc_of_le (NNReal.coe_nonneg Δ_nn)] at hmem
  have h0 := hτ hmem; exact by_contradiction fun hnot ↦ by simp [hnot] at h0

private lemma dynkin_step_integral_eq {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    {D : Set S} (hD_meas : MeasurableSet D) {x₀ : S} (hsupp : ∀ᵐ ω ∂P x₀, ∀ s : ℝ≥0, ω s ∈ D)
    {t : ℝ≥0} {u Lu : ℝ → S → ℝ} {Mu ML η : ℝ} (hη0 : 0 < η)
    (hdynkin : ∀ r ∈ Ioc (0 : ℝ) (t : ℝ), ∀ y ∈ D, ∀ δ : ℝ≥0, (δ : ℝ) ≤ r →
      ∫ ω, (u r (ω δ) - u r y - ∫ τ in (0 : ℝ)..(δ : ℝ), Lu r (ω (Real.toNNReal τ))) ∂P y = 0)
    {s_nn Δ_nn : ℝ≥0} {r_k : ℝ} (hr_k : r_k ∈ Icc η (t : ℝ)) (hΔr : (Δ_nn : ℝ) ≤ r_k)
    {G : C(ℝ≥0, S) → ℝ} (hG_meas : Measurable G) {MG : ℝ} (hG_bdd : ∀ ω, |G ω| ≤ MG)
    (hG_stop : ∀ ω, G (pathStop s_nn ω) = G ω) {uT LuT : S → ℝ} (huT_meas : Measurable uT)
    (hLuT_meas : Measurable LuT) (huT_bdd : ∀ y, |uT y| ≤ max Mu 0)
    (hLuT_bdd : ∀ y, |LuT y| ≤ max ML 0) (huT_eq : ∀ y ∈ D, uT y = u r_k y)
    (hLuT_eq : ∀ y ∈ D, LuT y = Lu r_k y) :
    ∫ ω, G ω * (uT (ω (Δ_nn + s_nn)) - uT (ω s_nn)) ∂P x₀ =
      ∫ ω, G ω * (∫ σ in (s_nn : ℝ)..((s_nn : ℝ) + (Δ_nn : ℝ)),
        LuT (ω (Real.toNNReal σ))) ∂P x₀ := by
  have := hP.isProbabilityMeasure x₀
  let H₁ : C(ℝ≥0, S) → ℝ := fun ω' ↦ uT (ω' Δ_nn) - uT (ω' 0)
  let H₂ : C(ℝ≥0, S) → ℝ := fun ω' ↦ ∫ τ in (0 : ℝ)..(Δ_nn : ℝ), LuT (ω' (Real.toNNReal τ))
  have hH₁_meas : Measurable H₁ := (huT_meas.comp (ContinuousMap.measurable_eval Δ_nn)).sub
    (huT_meas.comp (ContinuousMap.measurable_eval 0))
  have hH₂_meas : Measurable H₂ := measurable_intervalIntegral_zero measurable_const
    (fun _ ↦ NNReal.coe_nonneg Δ_nn) (hLuT_meas.comp
      ((continuous_eval.comp continuous_swap).measurable.comp
        ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)))
  have hH₁_bdd : ∀ ω', |H₁ ω'| ≤ 2 * max Mu 0 := fun ω' ↦ by
    dsimp only [H₁]
    linarith [abs_sub (uT (ω' Δ_nn)) (uT (ω' 0)), huT_bdd (ω' Δ_nn), huT_bdd (ω' 0)]
  have hH₂_bdd : ∀ ω', |H₂ ω'| ≤ (Δ_nn : ℝ) * max ML 0 := fun ω' ↦ by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := max ML 0)
      (a := (0 : ℝ)) (b := (Δ_nn : ℝ)) (f := fun τ ↦ LuT (ω' (Real.toNNReal τ)))
      fun τ _ ↦ (Real.norm_eq_abs _).trans_le (hLuT_bdd _)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (NNReal.coe_nonneg Δ_nn), mul_comm] at hle
    exact hle
  have hmarkov := hP.markov_integral s_nn x₀ (G := G) (H := fun ω' ↦ H₁ ω' - H₂ ω')
    hG_meas (hH₁_meas.sub hH₂_meas) hG_bdd
    (fun ω' ↦ (abs_sub _ _).trans (add_le_add (hH₁_bdd ω') (hH₂_bdd ω')))
  simp_rw [hG_stop] at hmarkov
  have hrhs_zero : (fun ω ↦ G ω * ∫ ω', (H₁ ω' - H₂ ω') ∂P (ω s_nn)) =ᵐ[P x₀] 0 := by
    filter_upwards [hsupp, ae_shifted_mem_D hP hD_meas hsupp s_nn Δ_nn] with ω hω hω'D
    have hy : ω s_nn ∈ D := hω s_nn
    have hae_eq : (fun ω' ↦ H₁ ω' - H₂ ω') =ᵐ[P (ω s_nn)] fun ω' ↦
        u r_k (ω' Δ_nn) - u r_k (ω s_nn) -
          ∫ τ in (0 : ℝ)..(Δ_nn : ℝ), Lu r_k (ω' (Real.toNNReal τ)) := by
      filter_upwards [hP.ae_eval_zero_eq (ω s_nn), hω'D] with ω' hω'0 ⟨hΔD, hτD⟩
      dsimp only [H₁, H₂]; rw [hω'0, huT_eq _ hΔD, huT_eq _ hy]; congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hτD] with τ hτ hmem using hLuT_eq _ (hτ hmem)
    change G ω * ∫ ω', (H₁ ω' - H₂ ω') ∂P (ω s_nn) = 0
    rw [integral_congr_ae hae_eq, hdynkin r_k ⟨hη0.trans_le hr_k.1, hr_k.2⟩ (ω s_nn) hy Δ_nn hΔr,
      mul_zero]
  rw [integral_congr_ae hrhs_zero, Pi.zero_def, integral_zero] at hmarkov
  have hMG : 0 ≤ MG := (abs_nonneg _).trans (hG_bdd (ContinuousMap.const ℝ≥0 x₀))
  have hint1 : Integrable (fun ω ↦ G ω * H₁ (pathShift s_nn ω)) (P x₀) :=
    integrable_of_bdd (MG * (2 * max Mu 0))
      (hG_meas.mul (hH₁_meas.comp (measurable_pathShift s_nn))) fun ω ↦ by
        rw [abs_mul]; exact mul_le_mul (hG_bdd ω) (hH₁_bdd _) (abs_nonneg _) hMG
  have hint2 : Integrable (fun ω ↦ G ω * H₂ (pathShift s_nn ω)) (P x₀) :=
    integrable_of_bdd (MG * ((Δ_nn : ℝ) * max ML 0))
      (hG_meas.mul (hH₂_meas.comp (measurable_pathShift s_nn))) fun ω ↦ by
        rw [abs_mul]; exact mul_le_mul (hG_bdd ω) (hH₂_bdd _) (abs_nonneg _) hMG
  have hsub_eq : (fun ω ↦ G ω * (H₁ (pathShift s_nn ω) - H₂ (pathShift s_nn ω))) =
      fun ω ↦ G ω * H₁ (pathShift s_nn ω) - G ω * H₂ (pathShift s_nn ω) := funext fun _ ↦ by ring
  rw [hsub_eq, integral_sub hint1 hint2, sub_eq_zero] at hmarkov
  have hlhs : (fun ω ↦ G ω * H₁ (pathShift s_nn ω)) =
      fun ω ↦ G ω * (uT (ω (Δ_nn + s_nn)) - uT (ω s_nn)) := funext fun ω ↦ by simp [H₁]
  have hrhs : (fun ω ↦ G ω * H₂ (pathShift s_nn ω)) =
      fun ω ↦ G ω * ∫ σ in (s_nn : ℝ)..((s_nn : ℝ) + (Δ_nn : ℝ)), LuT (ω (Real.toNNReal σ)) := by
    ext ω; congr 1; dsimp only [H₂]
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun σ ↦ LuT (ω (Real.toNNReal σ))) (s_nn : ℝ) (a := (0 : ℝ)) (b := (Δ_nn : ℝ))
    rw [zero_add, add_comm (Δ_nn : ℝ) (s_nn : ℝ)] at hcomp; rw [← hcomp]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
    rw [uIoc_of_le (NNReal.coe_nonneg Δ_nn), mem_Ioc] at hτ
    rw [pathShift_apply, Real.toNNReal_add hτ.1.le (NNReal.coe_nonneg s_nn), Real.toNNReal_coe]
  rw [← hlhs, ← hrhs, hmarkov]

private lemma intervalIntegrable_qT (t : ℝ≥0) {qT : ℝ → S → ℝ}
    (hqT_meas : Measurable (Function.uncurry qT)) {Mq : ℝ}
    (hqT_bdd : ∀ r y, |qT r y| ≤ max Mq 0) (ω : C(ℝ≥0, S)) (b : ℝ) :
    IntervalIntegrable (fun τ ↦ qT ((t : ℝ) - τ) (ω (Real.toNNReal τ))) volume 0 b :=
  intervalIntegrable_of_bdd (max Mq 0) (hqT_meas.comp ((measurable_const.sub measurable_id).prodMk
    (ω.continuous.measurable.comp measurable_real_toNNReal))) fun _ _ ↦ hqT_bdd _ _

private lemma continuousOn_exp_qT (t : ℝ≥0) {qT : ℝ → S → ℝ}
    (hqT_meas : Measurable (Function.uncurry qT)) {Mq : ℝ}
    (hqT_bdd : ∀ r y, |qT r y| ≤ max Mq 0) (ω : C(ℝ≥0, S)) (b : ℝ) :
    ContinuousOn (fun s ↦ Real.exp (∫ τ in (0 : ℝ)..s, qT ((t : ℝ) - τ) (ω (Real.toNNReal τ))))
      (uIcc 0 b) :=
  Real.continuous_exp.comp_continuousOn
    ((intervalIntegrable_qT t hqT_meas hqT_bdd ω b).absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) (by simp)).continuousOn

private lemma measurable_exp_qT {t : ℝ≥0} {qT : ℝ → S → ℝ}
    (hqT_meas : Measurable (Function.uncurry qT)) {b : ℝ} (hb : 0 ≤ b) :
    Measurable (fun ω : C(ℝ≥0, S) ↦
      Real.exp (∫ τ in (0 : ℝ)..b, qT ((t : ℝ) - τ) (ω (Real.toNNReal τ)))) :=
  Real.continuous_exp.measurable.comp
    (measurable_intervalIntegral_zero measurable_const (fun _ ↦ hb)
      (hqT_meas.comp ((measurable_const.sub measurable_snd).prodMk
        ((continuous_eval.comp continuous_swap).measurable.comp
          ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)))))

omit [MeasurableSpace S] [BorelSpace S] in
private lemma abs_exp_qT_le {t : ℝ≥0} {qT : ℝ → S → ℝ} {Mq : ℝ}
    (hqT_bdd : ∀ r y, |qT r y| ≤ max Mq 0) {s : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ (t : ℝ))
    (ω : C(ℝ≥0, S)) : |Real.exp (∫ τ in (0 : ℝ)..s, qT ((t : ℝ) - τ) (ω (Real.toNNReal τ)))| ≤
      Real.exp (max Mq 0 * (t : ℝ)) := by
  rw [abs_of_pos (Real.exp_pos _)]; refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := max Mq 0) (a := (0 : ℝ))
    (b := s) (f := fun τ ↦ qT ((t : ℝ) - τ) (ω (Real.toNNReal τ)))
    fun τ _ ↦ (Real.norm_eq_abs _).trans_le (hqT_bdd _ _)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs0] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left hst (le_max_right _ _))

private lemma step_telescoping_integral_eq {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {D : Set S} (hD_meas : MeasurableSet D) {x₀ : S}
    (hsupp : ∀ᵐ ω ∂P x₀, ∀ s : ℝ≥0, ω s ∈ D) {t : ℝ≥0} {u dt_u Lu : ℝ → S → ℝ} {Mu Mt ML η : ℝ}
    (hη0 : 0 < η) (hu_cont : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) (t : ℝ) ×ˢ D))
    (hdt_cont : ContinuousOn (Function.uncurry dt_u) (Icc η (t : ℝ) ×ˢ D))
    (hderiv_t : ∀ y ∈ D, ∀ r ∈ Icc η (t : ℝ),
      HasDerivWithinAt (fun τ ↦ u τ y) (dt_u r y) (Icc η (t : ℝ)) r)
    (hdynkin : ∀ r ∈ Ioc (0 : ℝ) (t : ℝ), ∀ y ∈ D, ∀ δ : ℝ≥0, (δ : ℝ) ≤ r →
      ∫ ω, (u r (ω δ) - u r y - ∫ τ in (0 : ℝ)..(δ : ℝ), Lu r (ω (Real.toNNReal τ))) ∂P y = 0)
    {uT dtT LuT qT : ℝ → S → ℝ} (huT_meas : Measurable (Function.uncurry uT))
    (hdtT_meas : Measurable (Function.uncurry dtT)) (hLuT_meas : Measurable (Function.uncurry LuT))
    (hqT_meas : Measurable (Function.uncurry qT)) (huT_bdd : ∀ r y, |uT r y| ≤ max Mu 0)
    (hdtT_bdd : ∀ r y, |dtT r y| ≤ max Mt 0) (hLuT_bdd : ∀ r y, |LuT r y| ≤ max ML 0) {Mq : ℝ}
    (hqT_bdd : ∀ r y, |qT r y| ≤ max Mq 0)
    (huT_eq : ∀ r ∈ Icc (0 : ℝ) (t : ℝ), ∀ y ∈ D, uT r y = u r y)
    (hdtT_eq : ∀ r ∈ Icc η (t : ℝ), ∀ y ∈ D, dtT r y = dt_u r y)
    (hLuT_eq : ∀ r ∈ Icc η (t : ℝ), ∀ y ∈ D, LuT r y = Lu r y) {s₁ s₂ d : ℝ} (hs₁ : 0 ≤ s₁)
    (hd_pos : 0 < d) (hs_add : s₂ = s₁ + d) (hs₂_le : s₂ ≤ (t : ℝ) - η) (hd_η : d ≤ η) :
    let ET (s : ℝ) (ω : C(ℝ≥0, S)) : ℝ :=
      Real.exp (∫ τ in (0 : ℝ)..s, qT ((t : ℝ) - τ) (ω (Real.toNNReal τ)))
    ∫ ω, (uT ((t : ℝ) - s₂) (ω (Real.toNNReal s₂)) * ET s₂ ω -
        uT ((t : ℝ) - s₁) (ω (Real.toNNReal s₁)) * ET s₁ ω) ∂P x₀ =
      ∫ ω, (∫ σ in s₁..s₂, (ET s₁ ω * LuT ((t : ℝ) - s₂) (ω (Real.toNNReal σ)) -
        ET s₁ ω * dtT ((t : ℝ) - σ) (ω (Real.toNNReal s₁)) + uT ((t : ℝ) - s₂)
          (ω (Real.toNNReal s₂)) * (qT ((t : ℝ) - σ) (ω (Real.toNNReal σ)) * ET σ ω))) ∂P x₀ := by
  intro ET; have := hP.isProbabilityMeasure x₀
  have hs₁₂ : s₁ ≤ s₂ := by linarith
  have hs₂_t : s₂ ≤ (t : ℝ) := by linarith
  have hr_mem : (t : ℝ) - s₂ ∈ Icc η (t : ℝ) := ⟨by linarith, by linarith⟩
  let ME : ℝ := Real.exp (max Mq 0 * (t : ℝ))
  let A1 (ω : C(ℝ≥0, S)) : ℝ :=
    ET s₁ ω * (uT ((t : ℝ) - s₂) (ω (Real.toNNReal s₂)) - uT ((t : ℝ) - s₂) (ω (Real.toNNReal s₁)))
  let A2 (ω : C(ℝ≥0, S)) : ℝ :=
    ET s₁ ω * (uT ((t : ℝ) - s₂) (ω (Real.toNNReal s₁)) - uT ((t : ℝ) - s₁) (ω (Real.toNNReal s₁)))
  let A3 (ω : C(ℝ≥0, S)) : ℝ := uT ((t : ℝ) - s₂) (ω (Real.toNNReal s₂)) * (ET s₂ ω - ET s₁ ω)
  have halg : ∀ ω, uT ((t : ℝ) - s₂) (ω (Real.toNNReal s₂)) * ET s₂ ω -
      uT ((t : ℝ) - s₁) (ω (Real.toNNReal s₁)) * ET s₁ ω = A1 ω + A2 ω + A3 ω := fun _ ↦ by ring
  have hu_eval_meas : ∀ (r b : ℝ), Measurable (fun ω : C(ℝ≥0, S) ↦ uT r (ω (Real.toNNReal b))) :=
    fun r b ↦ huT_meas.comp (measurable_const.prodMk (ContinuousMap.measurable_eval _))
  have hu_diff_int : ∀ (r₁ r₂ b₁ b₂ : ℝ), Integrable (fun ω : C(ℝ≥0, S) ↦
      ET s₁ ω * (uT r₁ (ω (Real.toNNReal b₁)) - uT r₂ (ω (Real.toNNReal b₂)))) (P x₀) :=
    fun r₁ r₂ b₁ b₂ ↦ integrable_of_bdd (ME * (2 * max Mu 0)) ((measurable_exp_qT hqT_meas hs₁).mul
      ((hu_eval_meas _ _).sub (hu_eval_meas _ _))) fun ω ↦ by
        rw [abs_mul]
        have hsub : |uT r₁ (ω (Real.toNNReal b₁)) - uT r₂ (ω (Real.toNNReal b₂))| ≤
            2 * max Mu 0 := by
          linarith [huT_bdd r₁ (ω (Real.toNNReal b₁)), huT_bdd r₂ (ω (Real.toNNReal b₂)),
            abs_sub (uT r₁ (ω (Real.toNNReal b₁))) (uT r₂ (ω (Real.toNNReal b₂)))]
        exact mul_le_mul (abs_exp_qT_le hqT_bdd hs₁ (hs₁₂.trans hs₂_t) ω) hsub
          (abs_nonneg _) (by positivity)
  have hA1_int : Integrable A1 (P x₀) := hu_diff_int _ _ _ _
  have hA2_int : Integrable A2 (P x₀) := hu_diff_int _ _ _ _
  have hA3_int : Integrable A3 (P x₀) :=
    integrable_of_bdd (max Mu 0 * (2 * ME)) ((hu_eval_meas _ _).mul
      ((measurable_exp_qT hqT_meas (hs₁.trans hs₁₂)).sub (measurable_exp_qT hqT_meas hs₁)))
      fun ω ↦ by
        rw [abs_mul]
        have hsub : |ET s₂ ω - ET s₁ ω| ≤ 2 * ME := by
          linarith [abs_exp_qT_le hqT_bdd (hs₁.trans hs₁₂) hs₂_t ω,
            abs_exp_qT_le hqT_bdd hs₁ (hs₁₂.trans hs₂_t) ω, abs_sub (ET s₂ ω) (ET s₁ ω)]
        exact mul_le_mul (huT_bdd _ _) hsub (abs_nonneg _) (le_max_right _ _)
  let s_nn := Real.toNNReal s₁; let Δ_nn := Real.toNNReal d
  have hs_coe : (s_nn : ℝ) = s₁ := Real.coe_toNNReal s₁ hs₁
  have hΔ_coe : (Δ_nn : ℝ) = d := Real.coe_toNNReal d hd_pos.le
  have hs₂_nn : Real.toNNReal s₂ = Δ_nn + s_nn := by
    rw [hs_add, Real.toNNReal_add hs₁ hd_pos.le, add_comm]
  have hIntA1 : ∫ ω, A1 ω ∂P x₀ = ∫ ω, ET s₁ ω *
      (∫ σ in s₁..s₂, LuT ((t : ℝ) - s₂) (ω (Real.toNNReal σ))) ∂P x₀ := by
    have hd := dynkin_step_integral_eq hP hD_meas hsupp hη0 hdynkin hr_mem
      (hΔ_coe.trans_le (hd_η.trans hr_mem.1)) (G := fun ω ↦ ET (s_nn : ℝ) ω)
      (measurable_exp_qT hqT_meas (NNReal.coe_nonneg _))
      (fun ω ↦ abs_exp_qT_le hqT_bdd (NNReal.coe_nonneg _) (hs_coe.trans_le (hs₁₂.trans hs₂_t)) ω)
      (fun ω ↦ by
        dsimp only [ET]; congr 1
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
        rw [uIoc_of_le (NNReal.coe_nonneg s_nn), mem_Ioc] at hτ
        rw [pathStop_apply, min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hτ.2)])
      (uT := fun y ↦ uT ((t : ℝ) - s₂) y) (LuT := fun y ↦ LuT ((t : ℝ) - s₂) y)
      (huT_meas.comp (measurable_const.prodMk measurable_id))
      (hLuT_meas.comp (measurable_const.prodMk measurable_id)) (huT_bdd _) (hLuT_bdd _)
      (huT_eq _ ⟨hη0.le.trans hr_mem.1, hr_mem.2⟩) (hLuT_eq _ hr_mem)
    simpa only [A1, hs_coe, hΔ_coe, ← hs_add, hs₂_nn] using hd
  have hA2_ae : A2 =ᵐ[P x₀] fun ω ↦ -ET s₁ ω *
      ∫ σ in s₁..s₂, dtT ((t : ℝ) - σ) (ω (Real.toNNReal s₁)) := by
    filter_upwards [hsupp] with ω hω
    have hy : ω (Real.toNNReal s₁) ∈ D := hω _
    have hftc := ftc_time_reversal_sub hη0 hu_cont hdt_cont hderiv_t hs₁ hs₁₂ hs₂_le hy
    have hc : (∫ σ in s₁..s₂, dt_u ((t : ℝ) - σ) (ω (Real.toNNReal s₁))) =
        ∫ σ in s₁..s₂, dtT ((t : ℝ) - σ) (ω (Real.toNNReal s₁)) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun σ hσ ↦ ?_)
      rw [uIoc_of_le hs₁₂, mem_Ioc] at hσ
      exact (hdtT_eq _ ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ _ hy).symm
    dsimp only [A2]; rw [huT_eq _ ⟨by linarith, by linarith⟩ _ hy,
      huT_eq _ ⟨by linarith, by linarith⟩ _ hy, hftc, hc]; ring
  have hA3_eq : ∀ ω, A3 ω = uT ((t : ℝ) - s₂) (ω (Real.toNNReal s₂)) *
      ∫ σ in s₁..s₂, qT ((t : ℝ) - σ) (ω (Real.toNNReal σ)) * ET σ ω := fun ω ↦ by
    dsimp only [A3, ET]; rw [exp_intervalIntegral_sub_eq
      (intervalIntegrable_qT t hqT_meas hqT_bdd ω ((t : ℝ) - η)) hs₁ hs₁₂ hs₂_le]
  let B1 (ω : C(ℝ≥0, S)) : ℝ := ET s₁ ω * ∫ σ in s₁..s₂, LuT ((t : ℝ) - s₂) (ω (Real.toNNReal σ))
  let B2 (ω : C(ℝ≥0, S)) : ℝ := -ET s₁ ω * ∫ σ in s₁..s₂, dtT ((t : ℝ) - σ) (ω (Real.toNNReal s₁))
  let B3 (ω : C(ℝ≥0, S)) : ℝ := uT ((t : ℝ) - s₂) (ω (Real.toNNReal s₂)) *
    ∫ σ in s₁..s₂, qT ((t : ℝ) - σ) (ω (Real.toNNReal σ)) * ET σ ω
  have hB1_int : Integrable B1 (P x₀) := by
    have hc : ∀ ω : C(ℝ≥0, S), (∫ σ in s₁..s₂, LuT ((t : ℝ) - s₂) (ω (Real.toNNReal σ))) =
        ∫ τ in (0 : ℝ)..d, LuT ((t : ℝ) - s₂) (ω (Real.toNNReal (τ + s₁))) := fun ω ↦ by
      have h := intervalIntegral.integral_comp_add_right
        (fun σ ↦ LuT ((t : ℝ) - s₂) (ω (Real.toNNReal σ))) s₁ (a := 0) (b := d)
      rw [zero_add, add_comm d s₁, ← hs_add] at h; exact h.symm
    have hm : Measurable B1 := (measurable_exp_qT hqT_meas hs₁).mul (by
      simp_rw [hc]; exact measurable_intervalIntegral_zero measurable_const (fun _ ↦ hd_pos.le)
        (hLuT_meas.comp (measurable_const.prodMk
          ((continuous_eval.comp continuous_swap).measurable.comp
            ((measurable_real_toNNReal.comp (measurable_snd.add_const s₁)).prodMk
              measurable_fst)))))
    refine integrable_of_bdd (ME * (d * max ML 0)) hm fun ω ↦ ?_; rw [abs_mul]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := max ML 0)
      (a := s₁) (b := s₂) (f := fun σ ↦ LuT ((t : ℝ) - s₂) (ω (Real.toNNReal σ)))
      fun σ _ ↦ (Real.norm_eq_abs _).trans_le (hLuT_bdd _ _)
    have hsub : s₂ - s₁ = d := by linarith [hs_add]
    rw [Real.norm_eq_abs, hsub, abs_of_nonneg hd_pos.le, mul_comm] at hle
    exact mul_le_mul (abs_exp_qT_le hqT_bdd hs₁ (hs₁₂.trans hs₂_t) ω) hle
      (abs_nonneg _) (by positivity)
  have hB2_int := hA2_int.congr hA2_ae
  have hB3_int := hA3_int.congr (Eventually.of_forall hA3_eq)
  simp_rw [halg]
  rw [integral_add (f := fun ω ↦ A1 ω + A2 ω) (g := A3) (hA1_int.add hA2_int) hA3_int,
    integral_add hA1_int hA2_int, hIntA1, integral_congr_ae hA2_ae,
    integral_congr_ae (Eventually.of_forall hA3_eq), ← integral_add hB1_int hB2_int,
    ← integral_add (f := fun ω ↦ B1 ω + B2 ω) (g := B3) (hB1_int.add hB2_int) hB3_int]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  have hi1 : IntervalIntegrable (fun σ ↦ ET s₁ ω * LuT ((t : ℝ) - s₂) (ω (Real.toNNReal σ)))
      volume s₁ s₂ :=
    (intervalIntegrable_of_bdd (max ML 0)
      (hLuT_meas.comp (measurable_const.prodMk
        (ω.continuous.measurable.comp measurable_real_toNNReal)))
      fun _ _ ↦ hLuT_bdd _ _).const_mul _
  have hi2 : IntervalIntegrable (fun σ ↦ ET s₁ ω * dtT ((t : ℝ) - σ) (ω (Real.toNNReal s₁)))
      volume s₁ s₂ :=
    (intervalIntegrable_of_bdd (max Mt 0)
      (hdtT_meas.comp ((measurable_const.sub measurable_id).prodMk measurable_const))
      fun _ _ ↦ hdtT_bdd _ _).const_mul _
  have hi3 : IntervalIntegrable (fun σ ↦ uT ((t : ℝ) - s₂) (ω (Real.toNNReal s₂)) *
      (qT ((t : ℝ) - σ) (ω (Real.toNNReal σ)) * ET σ ω)) volume s₁ s₂ := by
    have hET_cont : ContinuousOn (fun σ ↦ ET σ ω) (uIcc s₁ s₂) :=
      (continuousOn_exp_qT t hqT_meas hqT_bdd ω s₂).mono (by
        rw [uIcc_of_le hs₁₂, uIcc_of_le (hs₁.trans hs₁₂)]; exact Icc_subset_Icc hs₁ le_rfl)
    refine MeasureTheory.IntegrableOn.intervalIntegrable (Integrable.mono'
      (f := fun σ ↦ qT ((t : ℝ) - σ) (ω (Real.toNNReal σ)) * ET σ ω)
      (integrableOn_const (C := max Mq 0 * ME) (hs := by simp))
      (((hqT_meas.comp ((measurable_const.sub measurable_id).prodMk
        (ω.continuous.measurable.comp measurable_real_toNNReal))).aestronglyMeasurable).mul
        (hET_cont.aestronglyMeasurable measurableSet_uIcc))
      ((ae_restrict_iff' measurableSet_uIcc).mpr
        (Eventually.of_forall fun σ hσ ↦ ?_))) |>.const_mul _
    rw [uIcc_of_le hs₁₂, mem_Icc] at hσ; rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hqT_bdd _ _) (abs_exp_qT_le hqT_bdd (hs₁.trans hσ.1) (hσ.2.trans hs₂_t) ω)
      (abs_nonneg _) (le_max_right _ _)
  dsimp only [B1, B2, B3]
  rw [neg_mul, ← sub_eq_add_neg (ET s₁ ω * _), ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_add (hi1.sub hi2) hi3]

private lemma measurable_indicator_of_continuousOn {A : Set (ℝ × S)} (hA : MeasurableSet A)
    {f : ℝ → S → ℝ} (hf : ContinuousOn (Function.uncurry f) A) :
    Measurable (Function.uncurry fun r y ↦ A.indicator (Function.uncurry f) (r, y)) := by
  classical
  have heq : (Function.uncurry fun r y ↦ A.indicator (Function.uncurry f) (r, y)) =
      A.piecewise (Function.uncurry f) 0 := by
    ext ⟨r, y⟩; by_cases hp : (r, y) ∈ A <;> simp [Set.piecewise, hp]
  rw [heq]; exact hf.measurable_piecewise continuous_zero.continuousOn hA

omit [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] in
private lemma indicator_prod_bdd {I : Set ℝ} {D : Set S} {f : ℝ → S → ℝ} {M : ℝ}
    (hf : ∀ r ∈ I, ∀ y ∈ D, |f r y| ≤ M) (r : ℝ) (y : S) :
    |(I ×ˢ D).indicator (Function.uncurry f) (r, y)| ≤ max M 0 := by
  by_cases h : (r, y) ∈ I ×ˢ D
  · simp only [indicator_of_mem h, Function.uncurry_apply_pair]
    exact (hf r h.1 y h.2).trans (le_max_left _ _)
  · simp [h]

private noncomputable def riemannCellTerm (t : ℝ≥0) (η : ℝ) (uT dtT LuT qT : ℝ → S → ℝ)
    (N k : ℕ) (σ : ℝ) (ω : C(ℝ≥0, S)) : ℝ :=
  let Δ := ((t : ℝ) - η) / ((N : ℝ) + 1)
  let sk := (k : ℝ) * Δ; let sk1 := ((k + 1 : ℕ) : ℝ) * Δ; let rk := (t : ℝ) - sk1
  let E_sk := Real.exp (∫ τ in (0 : ℝ)..(Real.toNNReal sk : ℝ),
    qT ((t : ℝ) - τ) (ω (Real.toNNReal τ)))
  let E_σ := Real.exp (∫ τ in (0 : ℝ)..(Real.toNNReal σ : ℝ),
    qT ((t : ℝ) - τ) (ω (Real.toNNReal τ)))
  E_sk * LuT rk (ω (Real.toNNReal σ)) - E_sk * dtT ((t : ℝ) - σ) (ω (Real.toNNReal sk)) +
    uT rk (ω (Real.toNNReal sk1)) * (qT ((t : ℝ) - σ) (ω (Real.toNNReal σ)) * E_σ)

private noncomputable def riemannIntegrand (t : ℝ≥0) (η : ℝ) (uT dtT LuT qT : ℝ → S → ℝ)
    (N : ℕ) (ω : C(ℝ≥0, S)) (σ : ℝ) : ℝ :=
  riemannCellTerm t η uT dtT LuT qT N (min N ⌊σ / (((t : ℝ) - η) / ((N : ℝ) + 1))⌋₊) σ ω

private lemma measurable_riemannIntegrand {t : ℝ≥0} {η : ℝ} {uT dtT LuT qT : ℝ → S → ℝ}
    (huT_meas : Measurable (Function.uncurry uT)) (hdtT_meas : Measurable (Function.uncurry dtT))
    (hLuT_meas : Measurable (Function.uncurry LuT)) (hqT_meas : Measurable (Function.uncurry qT))
    (N : ℕ) : Measurable (Function.uncurry (riemannIntegrand t η uT dtT LuT qT N)) := by
  let Δ : ℝ := ((t : ℝ) - η) / ((N : ℝ) + 1)
  have hET : Measurable (fun p : ℝ≥0 × C(ℝ≥0, S) ↦
      Real.exp (∫ τ in (0 : ℝ)..(p.1 : ℝ), qT ((t : ℝ) - τ) (p.2 (Real.toNNReal τ)))) :=
    Real.continuous_exp.measurable.comp
      (measurable_intervalIntegral_zero (g := fun p : ℝ≥0 × C(ℝ≥0, S) ↦ (p.1 : ℝ))
        (NNReal.continuous_coe.measurable.comp measurable_fst) (fun p ↦ NNReal.coe_nonneg p.1)
        (hqT_meas.comp ((measurable_const.sub measurable_snd).prodMk
          ((continuous_eval.comp continuous_swap).measurable.comp
            ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst.snd)))))
  have hnat : Measurable (Nat.cast : ℕ → ℝ) := measurable_of_countable _
  have hidx : Measurable (fun q : C(ℝ≥0, S) × ℝ ↦ min N ⌊q.2 / Δ⌋₊) :=
    measurable_const.min (measurable_snd.div_const Δ).nat_floor
  have hsk := measurable_real_toNNReal.comp ((hnat.comp hidx).mul_const Δ)
  have hsk1_real := (hnat.comp (hidx.add_const 1)).mul_const Δ
  have hsk1 := measurable_real_toNNReal.comp hsk1_real
  have hrk := (measurable_const (a := (t : ℝ))).sub hsk1_real
  have hσ_nn : Measurable (fun q : C(ℝ≥0, S) × ℝ ↦ Real.toNNReal q.2) :=
    measurable_real_toNNReal.comp measurable_snd
  have hev : ∀ {f : C(ℝ≥0, S) × ℝ → ℝ≥0}, Measurable f →
      Measurable (fun q : C(ℝ≥0, S) × ℝ ↦ q.1 (f q)) := fun hf ↦
    (continuous_eval.comp continuous_swap).measurable.comp (hf.prodMk measurable_fst)
  have hE_sk := hET.comp (hsk.prodMk measurable_fst)
  have htsub : Measurable (fun q : C(ℝ≥0, S) × ℝ ↦ (t : ℝ) - q.2) :=
    measurable_const.sub measurable_snd
  convert ((hE_sk.mul (hLuT_meas.comp (hrk.prodMk (hev hσ_nn)))).sub
      (hE_sk.mul (hdtT_meas.comp (htsub.prodMk (hev hsk))))).add
    ((huT_meas.comp (hrk.prodMk (hev hsk1))).mul ((hqT_meas.comp (htsub.prodMk (hev hσ_nn))).mul
      (hET.comp (hσ_nn.prodMk measurable_fst)))) using 1; ext ⟨ω, σ⟩; rfl

omit [MeasurableSpace S] [BorelSpace S] in
private lemma abs_riemannCellTerm_le {t : ℝ≥0} {η : ℝ} (hη0 : 0 < η) (hηt : η < (t : ℝ))
    {uT dtT LuT qT : ℝ → S → ℝ} {Mu Mt ML Mq : ℝ} (huT_bdd : ∀ r y, |uT r y| ≤ max Mu 0)
    (hdtT_bdd : ∀ r y, |dtT r y| ≤ max Mt 0) (hLuT_bdd : ∀ r y, |LuT r y| ≤ max ML 0)
    (hqT_bdd : ∀ r y, |qT r y| ≤ max Mq 0) {N k : ℕ} (hk : k ≤ N) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσST : σ ≤ (t : ℝ) - η) (ω : C(ℝ≥0, S)) : |riemannCellTerm t η uT dtT LuT qT N k σ ω| ≤
      Real.exp (max Mq 0 * (t : ℝ)) * (max ML 0 + max Mt 0 + max Mu 0 * max Mq 0) := by
  let Δ := ((t : ℝ) - η) / ((N : ℝ) + 1); let ME := Real.exp (max Mq 0 * (t : ℝ))
  have hΔ_pos : 0 < Δ := div_pos (sub_pos.mpr hηt) (by positivity)
  have hsk_t : (Real.toNNReal ((k : ℝ) * Δ) : ℝ) ≤ (t : ℝ) := by
    rw [Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg k) hΔ_pos.le)]
    have hle : (k : ℝ) * Δ ≤ (t : ℝ) - η := by
      dsimp only [Δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      have hk1 : (k : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hk
      nlinarith
    linarith
  have hσ_t : (Real.toNNReal σ : ℝ) ≤ (t : ℝ) := by rw [Real.coe_toNNReal _ hσ0]; linarith
  have hE1 := abs_exp_qT_le hqT_bdd (NNReal.coe_nonneg _) hsk_t ω
  have hE2 := abs_exp_qT_le hqT_bdd (NNReal.coe_nonneg _) hσ_t ω
  dsimp only [riemannCellTerm]
  set E1 := Real.exp (∫ τ in (0 : ℝ)..(Real.toNNReal ((k : ℝ) * Δ) : ℝ),
    qT ((t : ℝ) - τ) (ω (Real.toNNReal τ)))
  set E2 := Real.exp (∫ τ in (0 : ℝ)..(Real.toNNReal σ : ℝ),
    qT ((t : ℝ) - τ) (ω (Real.toNNReal τ)))
  set L1 := LuT ((t : ℝ) - ((k + 1 : ℕ) : ℝ) * Δ) (ω (Real.toNNReal σ))
  set D1 := dtT ((t : ℝ) - σ) (ω (Real.toNNReal ((k : ℝ) * Δ)))
  set U1 := uT ((t : ℝ) - ((k + 1 : ℕ) : ℝ) * Δ) (ω (Real.toNNReal (((k + 1 : ℕ) : ℝ) * Δ)))
  set Q1 := qT ((t : ℝ) - σ) (ω (Real.toNNReal σ))
  have hp1 : |E1 * L1| ≤ ME * max ML 0 := by
    rw [abs_mul]; exact mul_le_mul hE1 (hLuT_bdd _ _) (abs_nonneg _) (by positivity)
  have hp2 : |E1 * D1| ≤ ME * max Mt 0 := by
    rw [abs_mul]; exact mul_le_mul hE1 (hdtT_bdd _ _) (abs_nonneg _) (by positivity)
  have hp3 : |U1 * (Q1 * E2)| ≤ max Mu 0 * (max Mq 0 * ME) := by
    rw [abs_mul, abs_mul]; exact mul_le_mul (huT_bdd _ _)
      (mul_le_mul (hqT_bdd _ _) hE2 (abs_nonneg _) (le_max_right _ _))
      (by positivity) (le_max_right _ _)
  linarith [abs_add_le (E1 * L1 - E1 * D1) (U1 * (Q1 * E2)), abs_sub (E1 * L1) (E1 * D1)]

omit [MeasurableSpace S] [BorelSpace S] in
private lemma tendsto_uncurry_of_continuousOn {I : Set ℝ} {D : Set S} {f fT : ℝ → S → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (I ×ˢ D))
    (hfT : ∀ r ∈ I, ∀ y ∈ D, fT r y = f r y) {r₀ : ℝ} {y₀ : S} (hr₀ : r₀ ∈ I) (hy₀ : y₀ ∈ D)
    {rSeq : ℕ → ℝ} {ySeq : ℕ → S} (hr_lim : Tendsto rSeq atTop (𝓝 r₀))
    (hy_lim : Tendsto ySeq atTop (𝓝 y₀)) (hr_mem : ∀ n, rSeq n ∈ I) (hy_mem : ∀ n, ySeq n ∈ D) :
    Tendsto (fun n ↦ fT (rSeq n) (ySeq n)) atTop (𝓝 (f r₀ y₀)) :=
  ((hf.continuousWithinAt ⟨hr₀, hy₀⟩).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hr_lim.prodMk_nhds hy_lim)
      (Eventually.of_forall fun n ↦ ⟨hr_mem n, hy_mem n⟩))).congr
    fun n ↦ (hfT _ (hr_mem n) _ (hy_mem n)).symm

private lemma tendsto_riemann_defect_zero {D : Set S} {t : ℝ≥0} {u dt_u Lu q : ℝ → S → ℝ}
    {η : ℝ} (hη0 : 0 < η) (hηt : η < (t : ℝ))
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) (t : ℝ) ×ˢ D))
    (hdt_cont : ContinuousOn (Function.uncurry dt_u) (Icc η (t : ℝ) ×ˢ D))
    (hLu_cont : ContinuousOn (Function.uncurry Lu) (Icc η (t : ℝ) ×ˢ D))
    (hpde : ∀ r ∈ Ioc (0 : ℝ) (t : ℝ), ∀ y ∈ D, dt_u r y = Lu r y + q r y * u r y)
    {uT dtT LuT qT : ℝ → S → ℝ} (huT_meas : Measurable (Function.uncurry uT))
    (hdtT_meas : Measurable (Function.uncurry dtT)) (hLuT_meas : Measurable (Function.uncurry LuT))
    (hqT_meas : Measurable (Function.uncurry qT)) {Mu Mt ML Mq : ℝ}
    (huT_bdd : ∀ r y, |uT r y| ≤ max Mu 0) (hdtT_bdd : ∀ r y, |dtT r y| ≤ max Mt 0)
    (hLuT_bdd : ∀ r y, |LuT r y| ≤ max ML 0) (hqT_bdd : ∀ r y, |qT r y| ≤ max Mq 0)
    (huT_eq : ∀ r ∈ Icc (0 : ℝ) (t : ℝ), ∀ y ∈ D, uT r y = u r y)
    (hdtT_eq : ∀ r ∈ Icc η (t : ℝ), ∀ y ∈ D, dtT r y = dt_u r y)
    (hLuT_eq : ∀ r ∈ Icc η (t : ℝ), ∀ y ∈ D, LuT r y = Lu r y)
    (hqT_eq : ∀ r ∈ Icc (0 : ℝ) (t : ℝ), ∀ y ∈ D, qT r y = q r y)
    {ω : C(ℝ≥0, S)} (hω : ∀ s : ℝ≥0, ω s ∈ D) :
    Tendsto (fun N ↦ ∫ σ in (0 : ℝ)..((t : ℝ) - η),
      riemannIntegrand t η uT dtT LuT qT N ω σ) atTop (𝓝 0) := by
  let S_T : ℝ := (t : ℝ) - η; have hST_pos : 0 < S_T := sub_pos.mpr hηt
  let C_dom : ℝ := Real.exp (max Mq 0 * (t : ℝ)) * (max ML 0 + max Mt 0 + max Mu 0 * max Mq 0)
  let ET (s : ℝ) : ℝ := Real.exp (∫ τ in (0 : ℝ)..s, qT ((t : ℝ) - τ) (ω (Real.toNNReal τ)))
  have hET_cont : ContinuousOn ET (Icc (0 : ℝ) S_T) := by
    rw [← uIcc_of_le hST_pos.le]; exact continuousOn_exp_qT t hqT_meas hqT_bdd ω S_T
  change Tendsto (fun N ↦ ∫ σ in (0 : ℝ)..S_T, riemannIntegrand t η uT dtT LuT qT N ω σ) atTop (𝓝 0)
  simp_rw [intervalIntegral.integral_of_le hST_pos.le]
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) S_T)) := inferInstance
  have hg_meas : ∀ N, AEStronglyMeasurable (riemannIntegrand t η uT dtT LuT qT N ω)
      (volume.restrict (Ioc (0 : ℝ) S_T)) := fun N ↦
    ((measurable_riemannIntegrand huT_meas hdtT_meas hLuT_meas hqT_meas N).comp
      (measurable_prodMk_left (m := inferInstance))).aestronglyMeasurable
  have hg_bdd : ∀ N, ∀ᵐ σ ∂volume.restrict (Ioc (0 : ℝ) S_T),
      ‖riemannIntegrand t η uT dtT LuT qT N ω σ‖ ≤ C_dom := fun N ↦
    (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun σ hσ ↦
      (Real.norm_eq_abs _).trans_le (abs_riemannCellTerm_le hη0 hηt huT_bdd hdtT_bdd hLuT_bdd
        hqT_bdd (min_le_left _ _) hσ.1.le hσ.2 ω))
  let Δ (N : ℕ) : ℝ := S_T / ((N : ℝ) + 1); let idx (N : ℕ) (σ : ℝ) : ℕ := min N ⌊σ / Δ N⌋₊
  let sPt (N k : ℕ) : ℝ := (k : ℝ) * Δ N; let rPt (N k : ℕ) : ℝ := (t : ℝ) - ((k + 1 : ℕ) : ℝ) * Δ N
  have hΔ_lim : Tendsto Δ atTop (𝓝 0) :=
    (show Tendsto (fun n : ℕ ↦ S_T * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) by
      simpa using (tendsto_const_nhds (x := S_T)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).congr fun n ↦ by dsimp [Δ]; ring
  have hg_lim : ∀ᵐ σ ∂volume.restrict (Ioc (0 : ℝ) S_T),
      Tendsto (fun N ↦ riemannIntegrand t η uT dtT LuT qT N ω σ) atTop (𝓝 0) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton S_T)] with σ hσ_ne hσ
    have hσ_lt : σ < S_T := lt_of_le_of_ne hσ.2 hσ_ne
    have hidx_fl : ∀ N, idx N σ = ⌊σ / Δ N⌋₊ := fun N ↦ by
      have hΔ_pos : 0 < Δ N := div_pos hST_pos (by positivity)
      have hlt : σ / Δ N < (N : ℝ) + 1 := by
        dsimp only [Δ]; rw [div_div_eq_mul_div, div_lt_iff₀ hST_pos]; nlinarith
      exact min_eq_right (Nat.le_of_lt_succ
        ((Nat.floor_lt (div_nonneg hσ.1.le hΔ_pos.le)).mpr (by exact_mod_cast hlt)))
    have hs_le : ∀ N, sPt N (idx N σ) ≤ σ := fun N ↦ by
      rw [hidx_fl N]; dsimp only [sPt]; exact (le_div_iff₀ (div_pos hST_pos (by positivity))).mp
        (Nat.floor_le (div_nonneg hσ.1.le (div_pos hST_pos (by positivity)).le))
    have hs_gt : ∀ N, σ - Δ N ≤ sPt N (idx N σ) := fun N ↦ by
      rw [hidx_fl N]; dsimp only [sPt]
      linarith [(div_lt_iff₀ (div_pos hST_pos (by positivity))).mp (Nat.lt_floor_add_one (σ / Δ N))]
    have hs_lim : Tendsto (fun N ↦ sPt N (idx N σ)) atTop (𝓝 σ) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using (tendsto_const_nhds (x := σ)).sub hΔ_lim) tendsto_const_nhds hs_gt hs_le
    have hs1_lim : Tendsto (fun N ↦ sPt N (idx N σ + 1)) atTop (𝓝 σ) := by
      have heq : (fun N ↦ sPt N (idx N σ + 1)) = fun N ↦ sPt N (idx N σ) + Δ N :=
        funext fun N ↦ by dsimp only [sPt]; push_cast; ring
      rw [heq]; simpa using hs_lim.add hΔ_lim
    have hr_lim := (tendsto_const_nhds (x := (t : ℝ))).sub hs1_lim
    have hs1_ST : ∀ N, sPt N (idx N σ + 1) ≤ S_T := fun N ↦ by
      dsimp only [sPt, Δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      have hk : ((idx N σ + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 :=
        by exact_mod_cast Nat.succ_le_succ (min_le_left _ _)
      nlinarith
    have hr_mem : ∀ N, rPt N (idx N σ) ∈ Icc η (t : ℝ) := fun N ↦
      ⟨by dsimp [rPt, sPt, S_T] at hs1_ST ⊢; linarith [hs1_ST N], by
        have hpos : 0 ≤ ((idx N σ + 1 : ℕ) : ℝ) * Δ N :=
          mul_nonneg (Nat.cast_nonneg _) (div_pos hST_pos (by positivity)).le
        dsimp only [rPt]; linarith⟩
    have htσ_mem : (t : ℝ) - σ ∈ Icc η (t : ℝ) :=
      ⟨by dsimp [S_T] at hσ_lt; linarith, by linarith [hσ.1]⟩
    have hET_lim : Tendsto (fun N ↦ ET (Real.toNNReal (sPt N (idx N σ)) : ℝ)) atTop (𝓝 (ET σ)) := by
      refine ((hET_cont.continuousWithinAt ⟨hσ.1.le, hσ.2⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_lim
          (Eventually.of_forall fun N ↦
            ⟨mul_nonneg (Nat.cast_nonneg _) (div_pos hST_pos (by positivity)).le,
              (hs_le N).trans hσ.2⟩))).congr fun N ↦ ?_
      dsimp only [Function.comp_def]
      rw [Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) (div_pos hST_pos (by positivity)).le)]
    have hLu_lim := tendsto_uncurry_of_continuousOn hLu_cont hLuT_eq htσ_mem
      (hω (Real.toNNReal σ)) hr_lim (ySeq := fun _ ↦ ω (Real.toNNReal σ)) tendsto_const_nhds
      hr_mem (fun _ ↦ hω _)
    have hω_sk_lim :=
      (ω.continuous.tendsto _).comp ((continuous_real_toNNReal.tendsto σ).comp hs_lim)
    have hω_sk1_lim :=
      (ω.continuous.tendsto _).comp ((continuous_real_toNNReal.tendsto σ).comp hs1_lim)
    have hdt_lim := tendsto_uncurry_of_continuousOn hdt_cont hdtT_eq htσ_mem
      (hω (Real.toNNReal σ)) (rSeq := fun _ ↦ (t : ℝ) - σ) tendsto_const_nhds hω_sk_lim
      (fun _ ↦ htσ_mem) (fun _ ↦ hω _)
    have hu_lim := tendsto_uncurry_of_continuousOn hu_cont huT_eq
      ⟨hη0.le.trans htσ_mem.1, htσ_mem.2⟩ (hω (Real.toNNReal σ)) hr_lim hω_sk1_lim
      (fun N ↦ ⟨hη0.le.trans (hr_mem N).1, (hr_mem N).2⟩) (fun _ ↦ hω _)
    have hcomb := ((hET_lim.mul hLu_lim).sub (hET_lim.mul hdt_lim)).add
      (hu_lim.mul (tendsto_const_nhds (x := qT ((t : ℝ) - σ) (ω (Real.toNNReal σ)) *
        ET (Real.toNNReal σ : ℝ))))
    have hzero : ET σ * Lu ((t : ℝ) - σ) (ω (Real.toNNReal σ)) -
        ET σ * dt_u ((t : ℝ) - σ) (ω (Real.toNNReal σ)) +
        u ((t : ℝ) - σ) (ω (Real.toNNReal σ)) *
          (qT ((t : ℝ) - σ) (ω (Real.toNNReal σ)) * ET (Real.toNNReal σ : ℝ)) = 0 := by
      rw [Real.coe_toNNReal σ hσ.1.le, hqT_eq _ ⟨hη0.le.trans htσ_mem.1, htσ_mem.2⟩ _ (hω _),
        hpde ((t : ℝ) - σ) ⟨hη0.trans_le htσ_mem.1, htσ_mem.2⟩ _ (hω _)]
      ring
    rw [hzero] at hcomb; exact hcomb
  simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ C_dom) hg_meas
    (integrable_const C_dom) hg_bdd hg_lim

private lemma eta_regularized_feynman_kac {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {D : Set S} (hD_meas : MeasurableSet D) {x₀ : S} (hx₀ : x₀ ∈ D)
    (hsupp : ∀ᵐ ω ∂P x₀, ∀ s : ℝ≥0, ω s ∈ D) {t : ℝ≥0} {u dt_u Lu q : ℝ → S → ℝ} {Mu Mq : ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) (t : ℝ) ×ˢ D))
    (hu_bdd : ∀ r ∈ Icc (0 : ℝ) (t : ℝ), ∀ y ∈ D, |u r y| ≤ Mu)
    (hq_meas : Measurable (Function.uncurry q))
    (hq_bdd : ∀ r ∈ Icc (0 : ℝ) (t : ℝ), ∀ y ∈ D, |q r y| ≤ Mq)
    {η : ℝ} (hη0 : 0 < η) (hηt : η < (t : ℝ)) {Mt ML : ℝ}
    (hdt_cont : ContinuousOn (Function.uncurry dt_u) (Icc η (t : ℝ) ×ˢ D))
    (hdt_bdd : ∀ r ∈ Icc η (t : ℝ), ∀ y ∈ D, |dt_u r y| ≤ Mt)
    (hLu_cont : ContinuousOn (Function.uncurry Lu) (Icc η (t : ℝ) ×ˢ D))
    (hLu_bdd : ∀ r ∈ Icc η (t : ℝ), ∀ y ∈ D, |Lu r y| ≤ ML)
    (hderiv_t : ∀ y ∈ D, ∀ r ∈ Icc η (t : ℝ),
      HasDerivWithinAt (fun τ ↦ u τ y) (dt_u r y) (Icc η (t : ℝ)) r)
    (hpde : ∀ r ∈ Ioc (0 : ℝ) (t : ℝ), ∀ y ∈ D, dt_u r y = Lu r y + q r y * u r y)
    (hdynkin : ∀ r ∈ Ioc (0 : ℝ) (t : ℝ), ∀ y ∈ D, ∀ δ : ℝ≥0, (δ : ℝ) ≤ r →
      ∫ ω, (u r (ω δ) - u r y - ∫ τ in (0 : ℝ)..(δ : ℝ), Lu r (ω (Real.toNNReal τ))) ∂P y = 0) :
    u (t : ℝ) x₀ = ∫ ω, u η (ω (Real.toNNReal ((t : ℝ) - η))) *
      Real.exp (∫ s in (0 : ℝ)..((t : ℝ) - η), q ((t : ℝ) - s) (ω (Real.toNNReal s))) ∂P x₀ := by
  have := hP.isProbabilityMeasure x₀
  let S_T : ℝ := (t : ℝ) - η; have hST_pos : 0 < S_T := sub_pos.mpr hηt
  let uT : ℝ → S → ℝ := fun r y ↦ (Icc (0 : ℝ) (t : ℝ) ×ˢ D).indicator (Function.uncurry u) (r, y)
  let dtT : ℝ → S → ℝ := fun r y ↦ (Icc η (t : ℝ) ×ˢ D).indicator (Function.uncurry dt_u) (r, y)
  let LuT : ℝ → S → ℝ := fun r y ↦ (Icc η (t : ℝ) ×ˢ D).indicator (Function.uncurry Lu) (r, y)
  let qT : ℝ → S → ℝ := fun r y ↦ (Icc (0 : ℝ) (t : ℝ) ×ˢ D).indicator (Function.uncurry q) (r, y)
  have huT_meas := measurable_indicator_of_continuousOn (measurableSet_Icc.prod hD_meas) hu_cont
  have hdtT_meas := measurable_indicator_of_continuousOn (measurableSet_Icc.prod hD_meas) hdt_cont
  have hLuT_meas := measurable_indicator_of_continuousOn (measurableSet_Icc.prod hD_meas) hLu_cont
  have hqT_meas : Measurable (Function.uncurry qT) :=
    hq_meas.indicator (measurableSet_Icc.prod hD_meas)
  have huT_bdd := indicator_prod_bdd hu_bdd; have hdtT_bdd := indicator_prod_bdd hdt_bdd
  have hLuT_bdd := indicator_prod_bdd hLu_bdd; have hqT_bdd := indicator_prod_bdd hq_bdd
  have huT_eq : ∀ r ∈ Icc (0 : ℝ) (t : ℝ), ∀ y ∈ D, uT r y = u r y := fun r hr y hy ↦
    indicator_of_mem (⟨hr, hy⟩ : (r, y) ∈ Icc 0 (t : ℝ) ×ˢ D) _
  have hdtT_eq : ∀ r ∈ Icc η (t : ℝ), ∀ y ∈ D, dtT r y = dt_u r y := fun r hr y hy ↦
    indicator_of_mem (⟨hr, hy⟩ : (r, y) ∈ Icc η (t : ℝ) ×ˢ D) _
  have hLuT_eq : ∀ r ∈ Icc η (t : ℝ), ∀ y ∈ D, LuT r y = Lu r y := fun r hr y hy ↦
    indicator_of_mem (⟨hr, hy⟩ : (r, y) ∈ Icc η (t : ℝ) ×ˢ D) _
  have hqT_eq : ∀ r ∈ Icc (0 : ℝ) (t : ℝ), ∀ y ∈ D, qT r y = q r y := fun r hr y hy ↦
    indicator_of_mem (⟨hr, hy⟩ : (r, y) ∈ Icc 0 (t : ℝ) ×ˢ D) _
  let ET (s : ℝ) (ω : C(ℝ≥0, S)) : ℝ :=
    Real.exp (∫ τ in (0 : ℝ)..s, qT ((t : ℝ) - τ) (ω (Real.toNNReal τ)))
  let ME : ℝ := Real.exp (max Mq 0 * (t : ℝ))
  let C_dom : ℝ := ME * (max ML 0 + max Mt 0 + max Mu 0 * max Mq 0)
  let Δ (N : ℕ) : ℝ := S_T / ((N : ℝ) + 1); let sPt (N k : ℕ) : ℝ := (k : ℝ) * Δ N
  let Ψ (N : ℕ) (ω : C(ℝ≥0, S)) : ℝ :=
    ∫ σ in (0 : ℝ)..S_T, riemannIntegrand t η uT dtT LuT qT N ω σ
  have hΦ_meas : ∀ N, Measurable (Function.uncurry (riemannIntegrand t η uT dtT LuT qT N)) :=
    fun N ↦ measurable_riemannIntegrand huT_meas hdtT_meas hLuT_meas hqT_meas N
  have hΨ_meas : ∀ N, Measurable (Ψ N) := fun N ↦
    measurable_intervalIntegral_zero measurable_const (fun _ ↦ hST_pos.le) (hΦ_meas N)
  have hΨ_bdd : ∀ N ω, |Ψ N ω| ≤ S_T * C_dom := fun N ω ↦ by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := C_dom)
      (a := (0 : ℝ)) (b := S_T) (f := riemannIntegrand t η uT dtT LuT qT N ω) fun σ hσ ↦ by
        rw [uIoc_of_le hST_pos.le, mem_Ioc] at hσ
        exact (Real.norm_eq_abs _).trans_le (abs_riemannCellTerm_le hη0 hηt huT_bdd hdtT_bdd
          hLuT_bdd hqT_bdd (min_le_left _ _) hσ.1.le hσ.2 ω)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hST_pos.le, mul_comm] at hle; exact hle
  let term (s : ℝ) (ω : C(ℝ≥0, S)) : ℝ := uT ((t : ℝ) - s) (ω (Real.toNNReal s)) * ET s ω
  have hterm_int : ∀ s, 0 ≤ s → s ≤ S_T → Integrable (term s) (P x₀) := fun s hs0 hsST ↦
    integrable_of_bdd (max Mu 0 * ME) ((huT_meas.comp
      (measurable_const.prodMk (ContinuousMap.measurable_eval _))).mul
      (measurable_exp_qT hqT_meas hs0)) fun ω ↦ by
        rw [abs_mul]; exact mul_le_mul (huT_bdd _ _)
          (abs_exp_qT_le hqT_bdd hs0 (hsST.trans (by dsimp [S_T]; linarith)) ω)
          (abs_nonneg _) (le_max_right _ _)
  let lhsGoal : ℝ := ∫ ω, (term S_T ω - term 0 ω) ∂P x₀
  have htelescope : ∀ N, Δ N ≤ η → lhsGoal = ∫ ω, Ψ N ω ∂P x₀ := by
    intro N hΔη
    have hΔ_pos : 0 < Δ N := div_pos hST_pos (by positivity)
    have hs_nn : ∀ k, 0 ≤ sPt N k := fun k ↦ mul_nonneg (Nat.cast_nonneg k) hΔ_pos.le
    have hs_ST : ∀ k ≤ N + 1, sPt N k ≤ S_T := fun k hk ↦ by
      dsimp only [sPt, Δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      have hk' : (k : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hk
      nlinarith
    have hs_add : ∀ k, sPt N (k + 1) = sPt N k + Δ N := fun k ↦ by dsimp only [sPt]; push_cast; ring
    have hsum_lhs : lhsGoal =
        ∑ k ∈ Finset.range (N + 1), ∫ ω, (term (sPt N (k + 1)) ω - term (sPt N k) ω) ∂P x₀ := by
      rw [← integral_finsetSum (Finset.range (N + 1))
        (f := fun k ω ↦ term (sPt N (k + 1)) ω - term (sPt N k) ω) fun k hk ↦
          (hterm_int _ (hs_nn _) (hs_ST _ (Finset.mem_range.mp hk))).sub
            (hterm_int _ (hs_nn _) (hs_ST _ (Nat.le_of_lt (Finset.mem_range.mp hk))))]
      have htel : ∀ ω, (∑ k ∈ Finset.range (N + 1),
            (term (sPt N (k + 1)) ω - term (sPt N k) ω)) = term S_T ω - term 0 ω := fun ω ↦ by
        rw [Finset.sum_range_sub (fun k ↦ term (sPt N k) ω) (N + 1)]
        have hs0 : sPt N 0 = 0 := by simp [sPt]
        have hsN1 : sPt N (N + 1) = S_T := by dsimp only [sPt, Δ]; push_cast; field_simp
        rw [hs0, hsN1]
      simp_rw [htel]; rfl
    have hi_idx : ∀ ω a b, 0 ≤ a → a ≤ b → b ≤ S_T →
        IntervalIntegrable (riemannIntegrand t η uT dtT LuT qT N ω) volume a b :=
      fun ω a b ha hab hb ↦ MeasureTheory.IntegrableOn.intervalIntegrable (Integrable.mono'
        (integrableOn_const (C := C_dom) (hs := by simp))
        (((hΦ_meas N).comp (measurable_prodMk_left (m := inferInstance))).aestronglyMeasurable)
        ((ae_restrict_iff' measurableSet_uIcc).mpr (Eventually.of_forall fun σ hσ ↦ by
          rw [uIcc_of_le hab, mem_Icc] at hσ
          exact (Real.norm_eq_abs _).trans_le (abs_riemannCellTerm_le hη0 hηt huT_bdd hdtT_bdd
            hLuT_bdd hqT_bdd (min_le_left _ _) (ha.trans hσ.1) (hσ.2.trans hb) ω))))
    have hstep_int : ∀ k ∈ Finset.range (N + 1), Integrable (fun ω ↦
        ∫ σ in sPt N k..sPt N (k + 1), riemannIntegrand t η uT dtT LuT qT N ω σ) (P x₀) := by
      intro k hk; have hk_lt := Finset.mem_range.mp hk
      have hs_le : sPt N k ≤ sPt N (k + 1) := by linarith [hs_add k, hΔ_pos]
      have hm : Measurable (fun ω ↦
          ∫ σ in sPt N k..sPt N (k + 1), riemannIntegrand t η uT dtT LuT qT N ω σ) := by
        have heq : (fun ω ↦ ∫ σ in sPt N k..sPt N (k + 1),
              riemannIntegrand t η uT dtT LuT qT N ω σ) =
            fun ω ↦ (∫ σ in (0 : ℝ)..sPt N (k + 1), riemannIntegrand t η uT dtT LuT qT N ω σ) -
              ∫ σ in (0 : ℝ)..sPt N k, riemannIntegrand t η uT dtT LuT qT N ω σ := funext fun ω ↦ by
          linarith [intervalIntegral.integral_add_adjacent_intervals
            (hi_idx ω 0 (sPt N k) le_rfl (hs_nn k) (hs_ST k (Nat.le_of_lt hk_lt)))
            (hi_idx ω (sPt N k) (sPt N (k + 1)) (hs_nn k) hs_le (hs_ST (k + 1) hk_lt))]
        rw [heq]
        exact (measurable_intervalIntegral_zero measurable_const (fun _ ↦ hs_nn (k + 1))
          (hΦ_meas N)).sub
          (measurable_intervalIntegral_zero measurable_const (fun _ ↦ hs_nn k) (hΦ_meas N))
      refine integrable_of_bdd (Δ N * C_dom) hm fun ω ↦ ?_
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := C_dom)
        (a := sPt N k) (b := sPt N (k + 1)) (f := riemannIntegrand t η uT dtT LuT qT N ω)
        fun σ hσ ↦ by
          rw [uIoc_of_le hs_le, mem_Ioc] at hσ
          exact (Real.norm_eq_abs _).trans_le (abs_riemannCellTerm_le hη0 hηt huT_bdd hdtT_bdd
            hLuT_bdd hqT_bdd (min_le_left _ _) ((hs_nn k).trans hσ.1.le)
            (hσ.2.trans (hs_ST (k + 1) hk_lt)) ω)
      have hsub : sPt N (k + 1) - sPt N k = Δ N := by linarith [hs_add k]
      rw [Real.norm_eq_abs, hsub, abs_of_nonneg hΔ_pos.le, mul_comm] at hle; exact hle
    rw [hsum_lhs]
    have hsum_step : (∑ k ∈ Finset.range (N + 1),
          ∫ ω, (term (sPt N (k + 1)) ω - term (sPt N k) ω) ∂P x₀) =
        ∑ k ∈ Finset.range (N + 1), ∫ ω, (∫ σ in sPt N k..sPt N (k + 1),
          riemannIntegrand t η uT dtT LuT qT N ω σ) ∂P x₀ := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt := Finset.mem_range.mp hk
      have hs_le : sPt N k ≤ sPt N (k + 1) := by linarith [hs_add k, hΔ_pos]
      refine (step_telescoping_integral_eq hP hD_meas hsupp hη0 hu_cont hdt_cont hderiv_t hdynkin
        huT_meas hdtT_meas hLuT_meas hqT_meas huT_bdd hdtT_bdd hLuT_bdd hqT_bdd huT_eq hdtT_eq
        hLuT_eq (hs_nn k) hΔ_pos (hs_add k) (hs_ST (k + 1) hk_lt) hΔη).trans
        (integral_congr_ae (Eventually.of_forall fun ω ↦ intervalIntegral.integral_congr_ae ?_))
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (sPt N (k + 1)))] with σ hσ_ne hmem
      rw [uIoc_of_le hs_le, mem_Ioc] at hmem
      have hdiv_ge : (k : ℝ) ≤ σ / Δ N := (le_div_iff₀ hΔ_pos).mpr hmem.1.le
      have hdiv_lt : σ / Δ N < (k : ℝ) + 1 := by
        rw [div_lt_iff₀ hΔ_pos]; simpa [sPt, add_mul] using lt_of_le_of_ne hmem.2 hσ_ne
      have hidx_eq : min N ⌊σ / Δ N⌋₊ = k := by
        rw [(Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hdiv_ge)).mpr ⟨hdiv_ge, hdiv_lt⟩,
          min_eq_right (Nat.le_of_lt_succ hk_lt)]
      change _ = riemannCellTerm t η uT dtT LuT qT N (min N ⌊σ / Δ N⌋₊) σ ω
      rw [hidx_eq]; dsimp only [riemannCellTerm]
      rw [Real.coe_toNNReal _ (hs_nn k), Real.coe_toNNReal _ ((hs_nn k).trans hmem.1.le)]
    rw [hsum_step, ← integral_finsetSum _ hstep_int]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := sPt N)
      (f := riemannIntegrand t η uT dtT LuT qT N ω) (n := N + 1) fun k hk ↦
        hi_idx ω (sPt N k) (sPt N (k + 1)) (hs_nn k) (by linarith [hs_add k, hΔ_pos])
          (hs_ST (k + 1) hk)
    have hs0 : sPt N 0 = 0 := by simp [sPt]
    have hsN1 : sPt N (N + 1) = S_T := by dsimp only [sPt, Δ]; push_cast; field_simp
    rw [hs0, hsN1] at hadj; exact hadj
  have hΨ_tendsto : Tendsto (fun N ↦ ∫ ω, Ψ N ω ∂P x₀) atTop (𝓝 0) := by
    have hae_lim : ∀ᵐ ω ∂P x₀, Tendsto (fun N ↦ Ψ N ω) atTop (𝓝 0) := by
      filter_upwards [hsupp] with ω hω using tendsto_riemann_defect_zero hη0 hηt hu_cont hdt_cont
        hLu_cont hpde huT_meas hdtT_meas hLuT_meas hqT_meas huT_bdd hdtT_bdd hLuT_bdd hqT_bdd
        huT_eq hdtT_eq hLuT_eq hqT_eq hω
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ S_T * C_dom)
      (fun N ↦ (hΨ_meas N).aestronglyMeasurable) (integrable_const _)
      (fun N ↦ Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hΨ_bdd N ω)) hae_lim
  have hΔ_ev : ∀ᶠ N in atTop, Δ N ≤ η :=
    ((show Tendsto (fun n : ℕ ↦ S_T * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) by
      simpa using (tendsto_const_nhds (x := S_T)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).congr
      fun n ↦ by dsimp [Δ]; ring).eventually (ge_mem_nhds hη0)
  have hlhs_zero : lhsGoal = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (hΔ_ev.mono fun N hN ↦ htelescope N hN)) hΨ_tendsto
  dsimp only [lhsGoal] at hlhs_zero
  rw [integral_sub (hterm_int S_T hST_pos.le le_rfl) (hterm_int 0 le_rfl hST_pos.le),
    sub_eq_zero] at hlhs_zero
  have hterm0 : ∫ ω, term 0 ω ∂P x₀ = u (t : ℝ) x₀ := by
    have hae0 : term 0 =ᵐ[P x₀] fun _ ↦ u (t : ℝ) x₀ := by
      filter_upwards [hP.ae_eval_zero_eq x₀] with ω hω0
      simp only [term, ET, sub_zero, Real.toNNReal_zero, hω0, intervalIntegral.integral_same,
        Real.exp_zero, mul_one]
      exact huT_eq (t : ℝ) ⟨NNReal.coe_nonneg t, le_rfl⟩ x₀ hx₀
    rw [integral_congr_ae hae0, integral_const, probReal_univ, one_smul]
  have htermST : ∫ ω, term S_T ω ∂P x₀ = ∫ ω, u η (ω (Real.toNNReal S_T)) *
      Real.exp (∫ s in (0 : ℝ)..S_T, q ((t : ℝ) - s) (ω (Real.toNNReal s))) ∂P x₀ := by
    refine integral_congr_ae ?_; filter_upwards [hsupp] with ω hω
    have hts : (t : ℝ) - S_T = η := by dsimp [S_T]; ring
    dsimp only [term, ET]; rw [hts, huT_eq η ⟨hη0.le, hηt.le⟩ _ (hω _)]; congr 2
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le hST_pos.le, mem_Ioc] at hs
    exact hqT_eq ((t : ℝ) - s) ⟨by dsimp [S_T] at hs; linarith [hs.2, hη0], by linarith [hs.1]⟩
      _ (hω _)
  linarith

/-- **Classical Linear Multiplicative Feynman–Kac Formula** on an invariant measurable subset
`D ⊆ S` of a topological Borel space `S` for `∂_t u = Lu + q * u` with `u 0 = u₀` on `D`. -/
theorem classical_linear_feynman_kac {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    {D : Set S} (hD_meas : MeasurableSet D) {x₀ : S} (hx₀ : x₀ ∈ D)
    (hsupp : ∀ᵐ ω ∂P x₀, ∀ s : ℝ≥0, ω s ∈ D) (t : ℝ≥0) (u₀ : S → ℝ) {u dt_u Lu q : ℝ → S → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) (t : ℝ) ×ˢ D))
    (hu_bdd : ∃ Mu, ∀ r ∈ Icc (0 : ℝ) (t : ℝ), ∀ y ∈ D, |u r y| ≤ Mu)
    (hu₀ : ∀ y ∈ D, u 0 y = u₀ y) (hq_meas : Measurable (Function.uncurry q))
    (hq_bdd : ∃ Mq, ∀ r ∈ Icc (0 : ℝ) (t : ℝ), ∀ y ∈ D, |q r y| ≤ Mq)
    (hdt_cont : ∀ η, 0 < η → η ≤ (t : ℝ) →
      ContinuousOn (Function.uncurry dt_u) (Icc η (t : ℝ) ×ˢ D))
    (hdt_bdd : ∀ η, 0 < η → η ≤ (t : ℝ) → ∃ Mt, ∀ r ∈ Icc η (t : ℝ), ∀ y ∈ D, |dt_u r y| ≤ Mt)
    (hLu_cont : ∀ η, 0 < η → η ≤ (t : ℝ) → ContinuousOn (Function.uncurry Lu) (Icc η (t : ℝ) ×ˢ D))
    (hLu_bdd : ∀ η, 0 < η → η ≤ (t : ℝ) → ∃ ML, ∀ r ∈ Icc η (t : ℝ), ∀ y ∈ D, |Lu r y| ≤ ML)
    (hderiv_t : ∀ η, 0 < η → η ≤ (t : ℝ) → ∀ y ∈ D, ∀ r ∈ Icc η (t : ℝ),
      HasDerivWithinAt (fun τ ↦ u τ y) (dt_u r y) (Icc η (t : ℝ)) r)
    (hpde : ∀ r ∈ Ioc (0 : ℝ) (t : ℝ), ∀ y ∈ D, dt_u r y = Lu r y + q r y * u r y)
    (hdynkin : ∀ r ∈ Ioc (0 : ℝ) (t : ℝ), ∀ y ∈ D, ∀ δ : ℝ≥0, (δ : ℝ) ≤ r →
      ∫ ω, (u r (ω δ) - u r y - ∫ τ in (0 : ℝ)..(δ : ℝ), Lu r (ω (Real.toNNReal τ))) ∂P y = 0) :
    u (t : ℝ) x₀ = linearFeynmanKacExpectation P u₀ q t x₀ := by
  by_cases ht0 : t = 0
  · subst ht0; rw [NNReal.coe_zero, hu₀ x₀ hx₀, hP.linearFeynmanKacExpectation_zero]
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
  have := hP.isProbabilityMeasure x₀
  rcases hu_bdd with ⟨Mu, hMu⟩; rcases hq_bdd with ⟨Mq, hMq⟩
  let ηSeq (n : ℕ) : ℝ := (t : ℝ) / ((n : ℝ) + 2)
  have hη_pos : ∀ n, 0 < ηSeq n := fun n ↦ div_pos htR (by positivity)
  have hη_lt : ∀ n, ηSeq n < (t : ℝ) := fun n ↦ by
    dsimp only [ηSeq]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hη_lim : Tendsto ηSeq atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    exact (show Tendsto (fun n : ℕ ↦ (t : ℝ) * (1 / ((n + 1 : ℕ) + 1 : ℝ))) atTop (𝓝 0) by
      simpa using (tendsto_const_nhds (x := (t : ℝ))).mul h1).congr fun n ↦ by
        dsimp [ηSeq]; push_cast; ring
  let uT : ℝ → S → ℝ := fun r y ↦ (Icc (0 : ℝ) (t : ℝ) ×ˢ D).indicator (Function.uncurry u) (r, y)
  let qT : ℝ → S → ℝ := fun r y ↦ (Icc (0 : ℝ) (t : ℝ) ×ˢ D).indicator (Function.uncurry q) (r, y)
  have huT_meas := measurable_indicator_of_continuousOn (measurableSet_Icc.prod hD_meas) hu_cont
  have hqT_meas : Measurable (Function.uncurry qT) :=
    hq_meas.indicator (measurableSet_Icc.prod hD_meas)
  have huT_bdd := indicator_prod_bdd hMu; have hqT_bdd := indicator_prod_bdd hMq
  let FSeq (n : ℕ) (ω : C(ℝ≥0, S)) : ℝ :=
    uT (ηSeq n) (ω (Real.toNNReal ((t : ℝ) - ηSeq n))) *
      Real.exp (∫ s in (0 : ℝ)..((t : ℝ) - ηSeq n), qT ((t : ℝ) - s) (ω (Real.toNNReal s)))
  have hF_meas : ∀ n, Measurable (FSeq n) := fun n ↦
    ((huT_meas.comp (measurable_prodMk_left (m := inferInstance))).comp
      (ContinuousMap.measurable_eval _)).mul
      (measurable_exp_qT hqT_meas (sub_nonneg.mpr (hη_lt n).le))
  let B_dom : ℝ := max Mu 0 * Real.exp (max Mq 0 * (t : ℝ))
  have hF_bdd : ∀ n ω, |FSeq n ω| ≤ B_dom := fun n ω ↦ by
    dsimp only [FSeq, B_dom]; rw [abs_mul]
    exact mul_le_mul (huT_bdd _ _)
      (abs_exp_qT_le hqT_bdd (sub_nonneg.mpr (hη_lt n).le) (by linarith [hη_pos n]) ω)
      (abs_nonneg _) (le_max_right _ _)
  have hF_int_eq : ∀ n, u (t : ℝ) x₀ = ∫ ω, FSeq n ω ∂P x₀ := fun n ↦ by
    rcases hdt_bdd (ηSeq n) (hη_pos n) (hη_lt n).le with ⟨Mt, hMt⟩
    rcases hLu_bdd (ηSeq n) (hη_pos n) (hη_lt n).le with ⟨ML, hML⟩
    refine (eta_regularized_feynman_kac hP hD_meas hx₀ hsupp hu_cont hMu hq_meas hMq (hη_pos n)
      (hη_lt n) (hdt_cont _ (hη_pos n) (hη_lt n).le) hMt (hLu_cont _ (hη_pos n) (hη_lt n).le)
      hML (hderiv_t _ (hη_pos n) (hη_lt n).le) hpde hdynkin).trans (integral_congr_ae ?_)
    filter_upwards [hsupp] with ω hω
    have hmem_u : (ηSeq n, ω (Real.toNNReal ((t : ℝ) - ηSeq n))) ∈ Icc (0 : ℝ) (t : ℝ) ×ˢ D :=
      ⟨⟨(hη_pos n).le, (hη_lt n).le⟩, hω _⟩
    dsimp only [FSeq]; simp only [uT, indicator_of_mem hmem_u, Function.uncurry_apply_pair]; congr 2
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le (sub_nonneg.mpr (hη_lt n).le), mem_Ioc] at hs
    have hmem_q : ((t : ℝ) - s, ω (Real.toNNReal s)) ∈ Icc (0 : ℝ) (t : ℝ) ×ˢ D :=
      ⟨⟨by linarith [hs.2, hη_pos n], by linarith [hs.1]⟩, hω _⟩
    simp [qT, indicator_of_mem hmem_q]
  have hae_lim : ∀ᵐ ω ∂P x₀, Tendsto (fun n ↦ FSeq n ω) atTop
      (𝓝 (linearFeynmanKacPayoff u₀ q t ω)) := by
    filter_upwards [hsupp] with ω hω
    have hsub_lim : Tendsto (fun n ↦ (t : ℝ) - ηSeq n) atTop (𝓝 (t : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (t : ℝ))).sub hη_lim
    have hnn_lim : Tendsto (fun n ↦ Real.toNNReal ((t : ℝ) - ηSeq n)) atTop (𝓝 t) := by
      have h1 := (continuous_real_toNNReal.tendsto (t : ℝ)).comp hsub_lim
      rw [Real.toNNReal_coe] at h1; exact h1
    have hu_lim : Tendsto (fun n ↦ uT (ηSeq n) (ω (Real.toNNReal ((t : ℝ) - ηSeq n)))) atTop
        (𝓝 (u₀ (ω t))) := by
      rw [← hu₀ (ω t) (hω t)]
      exact tendsto_uncurry_of_continuousOn (fT := uT) hu_cont
        (fun r hr y hy ↦ indicator_of_mem (⟨hr, hy⟩ : (r, y) ∈ Icc 0 (t : ℝ) ×ˢ D) _)
        ⟨le_rfl, NNReal.coe_nonneg t⟩ (hω t) hη_lim ((ω.continuous.tendsto t).comp hnn_lim)
        (fun n ↦ ⟨(hη_pos n).le, (hη_lt n).le⟩) (fun _ ↦ hω _)
    have hET_cont : ContinuousOn (fun b ↦
        Real.exp (∫ s in (0 : ℝ)..b, qT ((t : ℝ) - s) (ω (Real.toNNReal s))))
        (Icc (0 : ℝ) (t : ℝ)) := by
      rw [← uIcc_of_le (NNReal.coe_nonneg t)]; exact continuousOn_exp_qT t hqT_meas hqT_bdd ω _
    have hexp_lim : Tendsto
        (fun n ↦ Real.exp (∫ s in (0 : ℝ)..((t : ℝ) - ηSeq n),
          qT ((t : ℝ) - s) (ω (Real.toNNReal s)))) atTop
        (𝓝 (Real.exp (∫ s in (0 : ℝ)..(t : ℝ), q ((t : ℝ) - s) (ω (Real.toNNReal s))))) := by
      have h1 := (hET_cont.continuousWithinAt ⟨NNReal.coe_nonneg t, le_rfl⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub_lim
          (Eventually.of_forall fun n ↦ ⟨sub_nonneg.mpr (hη_lt n).le, by linarith [hη_pos n]⟩))
      have heq_t : (∫ s in (0 : ℝ)..(t : ℝ), qT ((t : ℝ) - s) (ω (Real.toNNReal s))) =
          ∫ s in (0 : ℝ)..(t : ℝ), q ((t : ℝ) - s) (ω (Real.toNNReal s)) := by
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
        rw [uIoc_of_le (NNReal.coe_nonneg t), mem_Ioc] at hs
        exact indicator_of_mem (⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, hω _⟩ :
          ((t : ℝ) - s, ω (Real.toNNReal s)) ∈ Icc 0 (t : ℝ) ×ˢ D) _
      rw [heq_t] at h1; exact h1
    simpa only [FSeq, linearFeynmanKacPayoff_apply] using hu_lim.mul hexp_lim
  exact tendsto_nhds_unique (by simp_rw [← hF_int_eq]; exact tendsto_const_nhds)
    (tendsto_integral_of_dominated_convergence (fun _ ↦ B_dom)
      (fun n ↦ (hF_meas n).aestronglyMeasurable) (integrable_const B_dom)
      (fun n ↦ Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hF_bdd n ω)) hae_lim)

/-- Whole-space (`D = univ`) specialization of `ProbabilityTheory.classical_linear_feynman_kac`. -/
theorem classical_linear_feynman_kac_univ {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (x₀ : S) (t : ℝ≥0) (u₀ : S → ℝ) {u dt_u Lu q : ℝ → S → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) (t : ℝ) ×ˢ univ))
    (hu_bdd : ∃ Mu, ∀ r ∈ Icc (0 : ℝ) (t : ℝ), ∀ y : S, |u r y| ≤ Mu) (hu₀ : ∀ y : S, u 0 y = u₀ y)
    (hq_meas : Measurable (Function.uncurry q))
    (hq_bdd : ∃ Mq, ∀ r ∈ Icc (0 : ℝ) (t : ℝ), ∀ y : S, |q r y| ≤ Mq)
    (hdt_cont : ∀ η, 0 < η → η ≤ (t : ℝ) →
      ContinuousOn (Function.uncurry dt_u) (Icc η (t : ℝ) ×ˢ univ))
    (hdt_bdd : ∀ η, 0 < η → η ≤ (t : ℝ) → ∃ Mt, ∀ r ∈ Icc η (t : ℝ), ∀ y : S, |dt_u r y| ≤ Mt)
    (hLu_cont : ∀ η, 0 < η → η ≤ (t : ℝ) →
      ContinuousOn (Function.uncurry Lu) (Icc η (t : ℝ) ×ˢ univ))
    (hLu_bdd : ∀ η, 0 < η → η ≤ (t : ℝ) → ∃ ML, ∀ r ∈ Icc η (t : ℝ), ∀ y : S, |Lu r y| ≤ ML)
    (hderiv_t : ∀ η, 0 < η → η ≤ (t : ℝ) → ∀ (y : S), ∀ r ∈ Icc η (t : ℝ),
      HasDerivWithinAt (fun τ ↦ u τ y) (dt_u r y) (Icc η (t : ℝ)) r)
    (hpde : ∀ r ∈ Ioc (0 : ℝ) (t : ℝ), ∀ y : S, dt_u r y = Lu r y + q r y * u r y)
    (hdynkin : ∀ r ∈ Ioc (0 : ℝ) (t : ℝ), ∀ (y : S) (δ : ℝ≥0), (δ : ℝ) ≤ r →
      ∫ ω, (u r (ω δ) - u r y - ∫ τ in (0 : ℝ)..(δ : ℝ), Lu r (ω (Real.toNNReal τ))) ∂P y = 0) :
    u (t : ℝ) x₀ = linearFeynmanKacExpectation P u₀ q t x₀ :=
  classical_linear_feynman_kac hP MeasurableSet.univ trivial
    (Eventually.of_forall fun _ _ ↦ trivial) t u₀ hu_cont
    (let ⟨Mu, h⟩ := hu_bdd; ⟨Mu, fun r hr y _ ↦ h r hr y⟩) (fun y _ ↦ hu₀ y) hq_meas
    (let ⟨Mq, h⟩ := hq_bdd; ⟨Mq, fun r hr y _ ↦ h r hr y⟩) hdt_cont
    (fun η h1 h2 ↦ let ⟨Mt, h⟩ := hdt_bdd η h1 h2; ⟨Mt, fun r hr y _ ↦ h r hr y⟩) hLu_cont
    (fun η h1 h2 ↦ let ⟨ML, h⟩ := hLu_bdd η h1 h2; ⟨ML, fun r hr y _ ↦ h r hr y⟩)
    (fun η h1 h2 y _ r hr ↦ hderiv_t η h1 h2 y r hr)
    (fun r hr y _ ↦ hpde r hr y) (fun r hr y _ δ hδ ↦ hdynkin r hr y δ hδ)

/-- Positivity preservation via `classical_linear_feynman_kac`: `u₀ ≥ 0 → 0 ≤ u t x₀`. -/
theorem nonneg_of_classical_linear_feynman_kac {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {D : Set S} (hD_meas : MeasurableSet D) {x₀ : S} (hx₀ : x₀ ∈ D)
    (hsupp : ∀ᵐ ω ∂P x₀, ∀ s : ℝ≥0, ω s ∈ D) (t : ℝ≥0) {u₀ : S → ℝ} (hu₀_nonneg : ∀ y ∈ D, 0 ≤ u₀ y)
    {u dt_u Lu q : ℝ → S → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) (t : ℝ) ×ˢ D))
    (hu_bdd : ∃ Mu, ∀ r ∈ Icc (0 : ℝ) (t : ℝ), ∀ y ∈ D, |u r y| ≤ Mu)
    (hu₀ : ∀ y ∈ D, u 0 y = u₀ y) (hq_meas : Measurable (Function.uncurry q))
    (hq_bdd : ∃ Mq, ∀ r ∈ Icc (0 : ℝ) (t : ℝ), ∀ y ∈ D, |q r y| ≤ Mq)
    (hdt_cont : ∀ η, 0 < η → η ≤ (t : ℝ) →
      ContinuousOn (Function.uncurry dt_u) (Icc η (t : ℝ) ×ˢ D))
    (hdt_bdd : ∀ η, 0 < η → η ≤ (t : ℝ) → ∃ Mt, ∀ r ∈ Icc η (t : ℝ), ∀ y ∈ D, |dt_u r y| ≤ Mt)
    (hLu_cont : ∀ η, 0 < η → η ≤ (t : ℝ) → ContinuousOn (Function.uncurry Lu) (Icc η (t : ℝ) ×ˢ D))
    (hLu_bdd : ∀ η, 0 < η → η ≤ (t : ℝ) → ∃ ML, ∀ r ∈ Icc η (t : ℝ), ∀ y ∈ D, |Lu r y| ≤ ML)
    (hderiv_t : ∀ η, 0 < η → η ≤ (t : ℝ) → ∀ y ∈ D, ∀ r ∈ Icc η (t : ℝ),
      HasDerivWithinAt (fun τ ↦ u τ y) (dt_u r y) (Icc η (t : ℝ)) r)
    (hpde : ∀ r ∈ Ioc (0 : ℝ) (t : ℝ), ∀ y ∈ D, dt_u r y = Lu r y + q r y * u r y)
    (hdynkin : ∀ r ∈ Ioc (0 : ℝ) (t : ℝ), ∀ y ∈ D, ∀ δ : ℝ≥0, (δ : ℝ) ≤ r →
      ∫ ω, (u r (ω δ) - u r y - ∫ τ in (0 : ℝ)..(δ : ℝ), Lu r (ω (Real.toNNReal τ))) ∂P y = 0) :
    0 ≤ u (t : ℝ) x₀ := by
  rw [classical_linear_feynman_kac hP hD_meas hx₀ hsupp t u₀ hu_cont hu_bdd hu₀ hq_meas hq_bdd
    hdt_cont hdt_bdd hLu_cont hLu_bdd hderiv_t hpde hdynkin]
  exact linearFeynmanKacExpectation_nonneg hsupp hu₀_nonneg q t

/-- Signed exponential bound `|u (t : ℝ) x₀| ≤ M₀ * exp (K * t)` when `|u₀| ≤ M₀` and `q ≤ K`. -/
theorem abs_le_of_classical_linear_feynman_kac {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {D : Set S} (hD_meas : MeasurableSet D) {x₀ : S} (hx₀ : x₀ ∈ D)
    (hsupp : ∀ᵐ ω ∂P x₀, ∀ s : ℝ≥0, ω s ∈ D) (t : ℝ≥0) {u₀ : S → ℝ} {M₀ : ℝ}
    (hu₀_bdd : ∀ y ∈ D, |u₀ y| ≤ M₀) {u dt_u Lu q : ℝ → S → ℝ} {K : ℝ}
    (hq_le : ∀ r ∈ Icc (0 : ℝ) (t : ℝ), ∀ y ∈ D, q r y ≤ K)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) (t : ℝ) ×ˢ D))
    (hu_bdd : ∃ Mu, ∀ r ∈ Icc (0 : ℝ) (t : ℝ), ∀ y ∈ D, |u r y| ≤ Mu)
    (hu₀ : ∀ y ∈ D, u 0 y = u₀ y) (hq_meas : Measurable (Function.uncurry q))
    (hq_bdd : ∃ Mq, ∀ r ∈ Icc (0 : ℝ) (t : ℝ), ∀ y ∈ D, |q r y| ≤ Mq)
    (hdt_cont : ∀ η, 0 < η → η ≤ (t : ℝ) →
      ContinuousOn (Function.uncurry dt_u) (Icc η (t : ℝ) ×ˢ D))
    (hdt_bdd : ∀ η, 0 < η → η ≤ (t : ℝ) → ∃ Mt, ∀ r ∈ Icc η (t : ℝ), ∀ y ∈ D, |dt_u r y| ≤ Mt)
    (hLu_cont : ∀ η, 0 < η → η ≤ (t : ℝ) → ContinuousOn (Function.uncurry Lu) (Icc η (t : ℝ) ×ˢ D))
    (hLu_bdd : ∀ η, 0 < η → η ≤ (t : ℝ) → ∃ ML, ∀ r ∈ Icc η (t : ℝ), ∀ y ∈ D, |Lu r y| ≤ ML)
    (hderiv_t : ∀ η, 0 < η → η ≤ (t : ℝ) → ∀ y ∈ D, ∀ r ∈ Icc η (t : ℝ),
      HasDerivWithinAt (fun τ ↦ u τ y) (dt_u r y) (Icc η (t : ℝ)) r)
    (hpde : ∀ r ∈ Ioc (0 : ℝ) (t : ℝ), ∀ y ∈ D, dt_u r y = Lu r y + q r y * u r y)
    (hdynkin : ∀ r ∈ Ioc (0 : ℝ) (t : ℝ), ∀ y ∈ D, ∀ δ : ℝ≥0, (δ : ℝ) ≤ r →
      ∫ ω, (u r (ω δ) - u r y - ∫ τ in (0 : ℝ)..(δ : ℝ), Lu r (ω (Real.toNNReal τ))) ∂P y = 0) :
    |u (t : ℝ) x₀| ≤ M₀ * Real.exp (K * (t : ℝ)) := by
  have := hP.isProbabilityMeasure x₀
  rw [classical_linear_feynman_kac hP hD_meas hx₀ hsupp t u₀ hu_cont hu_bdd hu₀ hq_meas hq_bdd
    hdt_cont hdt_bdd hLu_cont hLu_bdd hderiv_t hpde hdynkin, linearFeynmanKacExpectation_apply,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const
    (C := M₀ * Real.exp (K * (t : ℝ))) ?_).trans_eq (by simp)
  filter_upwards [hsupp] with ω hω
  rw [Real.norm_eq_abs]; exact abs_linearFeynmanKacPayoff_le_of_le hu₀_bdd hq_meas hq_bdd hq_le hω

/-- Uniqueness / zero-propagation corollary: if `u₀ = 0` on `D`, then `u (t : ℝ) x₀ = 0`. -/
theorem eq_zero_of_classical_linear_feynman_kac {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {D : Set S} (hD_meas : MeasurableSet D) {x₀ : S} (hx₀ : x₀ ∈ D)
    (hsupp : ∀ᵐ ω ∂P x₀, ∀ s : ℝ≥0, ω s ∈ D) (t : ℝ≥0) {u₀ : S → ℝ} (hu₀_zero : ∀ y ∈ D, u₀ y = 0)
    {u dt_u Lu q : ℝ → S → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) (t : ℝ) ×ˢ D))
    (hu_bdd : ∃ Mu, ∀ r ∈ Icc (0 : ℝ) (t : ℝ), ∀ y ∈ D, |u r y| ≤ Mu)
    (hu₀ : ∀ y ∈ D, u 0 y = u₀ y) (hq_meas : Measurable (Function.uncurry q))
    (hq_bdd : ∃ Mq, ∀ r ∈ Icc (0 : ℝ) (t : ℝ), ∀ y ∈ D, |q r y| ≤ Mq)
    (hdt_cont : ∀ η, 0 < η → η ≤ (t : ℝ) →
      ContinuousOn (Function.uncurry dt_u) (Icc η (t : ℝ) ×ˢ D))
    (hdt_bdd : ∀ η, 0 < η → η ≤ (t : ℝ) → ∃ Mt, ∀ r ∈ Icc η (t : ℝ), ∀ y ∈ D, |dt_u r y| ≤ Mt)
    (hLu_cont : ∀ η, 0 < η → η ≤ (t : ℝ) → ContinuousOn (Function.uncurry Lu) (Icc η (t : ℝ) ×ˢ D))
    (hLu_bdd : ∀ η, 0 < η → η ≤ (t : ℝ) → ∃ ML, ∀ r ∈ Icc η (t : ℝ), ∀ y ∈ D, |Lu r y| ≤ ML)
    (hderiv_t : ∀ η, 0 < η → η ≤ (t : ℝ) → ∀ y ∈ D, ∀ r ∈ Icc η (t : ℝ),
      HasDerivWithinAt (fun τ ↦ u τ y) (dt_u r y) (Icc η (t : ℝ)) r)
    (hpde : ∀ r ∈ Ioc (0 : ℝ) (t : ℝ), ∀ y ∈ D, dt_u r y = Lu r y + q r y * u r y)
    (hdynkin : ∀ r ∈ Ioc (0 : ℝ) (t : ℝ), ∀ y ∈ D, ∀ δ : ℝ≥0, (δ : ℝ) ≤ r →
      ∫ ω, (u r (ω δ) - u r y - ∫ τ in (0 : ℝ)..(δ : ℝ), Lu r (ω (Real.toNNReal τ))) ∂P y = 0) :
    u (t : ℝ) x₀ = 0 := by
  rcases hq_bdd with ⟨Mq, hMq⟩
  have habs := abs_le_of_classical_linear_feynman_kac hP hD_meas hx₀ hsupp t
    (M₀ := 0) (fun y hy ↦ by simp [hu₀_zero y hy]) (K := Mq)
    (fun r hr y hy ↦ (le_abs_self _).trans (hMq r hr y hy))
    hu_cont hu_bdd hu₀ hq_meas ⟨Mq, hMq⟩ hdt_cont hdt_bdd hLu_cont hLu_bdd hderiv_t hpde hdynkin
  rw [zero_mul] at habs; exact abs_nonpos_iff.mp habs
end ClassicalLinearFeynmanKacMain

/-! ### Genuine Brownian and space-time witnesses and sharpness counterexamples -/
section PositiveWitnessesAndSharpnessCounterexamples

/-- Exact Gaussian cosine expectation `∫ ω, cos (ω δ) ∂wienerPathLaw y = exp (-δ / 2) * cos y`. -/
theorem integral_cos_eval_wienerPathLaw (y : ℝ) (δ : ℝ≥0) :
    ∫ ω, Real.cos (ω δ) ∂wienerPathLaw y = Real.exp (-(δ : ℝ) / 2) * Real.cos y := by
  have := isMarkovPathLawFamily_wienerPathLaw.isProbabilityMeasure y
  have hmgf := complexMGF_gaussianReal (hasLaw_eval_wienerPathLaw y δ) Complex.I
  have hint_c : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ Complex.exp (Complex.I * (ω δ : ℂ)))
      (wienerPathLaw y) :=
    Integrable.mono' (integrable_const 1) ((Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (ContinuousMap.measurable_eval δ)))).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
  have hre := congrArg (fun z : ℂ ↦ Complex.reCLM z) hmgf
  rw [complexMGF, ← Complex.reCLM.integral_comp_comm hint_c] at hre
  have hlhs : (fun ω : C(ℝ≥0, ℝ) ↦ Complex.reCLM (Complex.exp (Complex.I * (ω δ : ℂ)))) =
      fun ω ↦ Real.cos (ω δ) := by
    ext ω; change (Complex.exp (Complex.I * (ω δ : ℂ))).re = Real.cos (ω δ)
    rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re]
  have hrhs : Complex.reCLM (Complex.exp (Complex.I * (y : ℂ) + (δ : ℂ) * Complex.I ^ 2 / 2)) =
      Real.exp (-(δ : ℝ) / 2) * Real.cos y := by
    change (Complex.exp (Complex.I * (y : ℂ) + (δ : ℂ) * Complex.I ^ 2 / 2)).re = _
    have hexp : Complex.I * (y : ℂ) + (δ : ℂ) * Complex.I ^ 2 / 2 =
        Complex.ofReal (-(δ : ℝ) / 2) + (y : ℂ) * Complex.I := by
      push_cast; rw [Complex.I_sq]; ring
    rw [hexp, Complex.exp_add, Complex.exp_mul_I, Complex.mul_re, Complex.exp_ofReal_re,
      Complex.exp_ofReal_im]; simp [Complex.cos_ofReal_re]
  rw [hlhs, hrhs] at hre; exact hre

private lemma dynkin_cos_wienerPathLaw (y : ℝ) (δ : ℝ≥0) :
    ∫ ω, (Real.cos (ω δ) - Real.cos y -
      ∫ τ in (0 : ℝ)..(δ : ℝ), -(1 / 2 : ℝ) * Real.cos (ω (Real.toNNReal τ)))
      ∂wienerPathLaw y = 0 := by
  have := isMarkovPathLawFamily_wienerPathLaw.isProbabilityMeasure y
  have hcos_int : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ Real.cos (ω δ)) (wienerPathLaw y) :=
    integrable_of_bdd 1 (Real.continuous_cos.measurable.comp (ContinuousMap.measurable_eval δ))
      fun ω ↦ Real.abs_cos_le_one (ω δ)
  have h2_meas : Measurable (Function.uncurry fun (ω : C(ℝ≥0, ℝ)) (τ : ℝ) ↦
      -(1 / 2 : ℝ) * Real.cos (ω (Real.toNNReal τ))) :=
    measurable_const.mul (Real.continuous_cos.measurable.comp
      ((continuous_eval.comp continuous_swap).measurable.comp
        ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)))
  have h2_int : Integrable (fun ω : C(ℝ≥0, ℝ) ↦
      ∫ τ in (0 : ℝ)..(δ : ℝ), -(1 / 2 : ℝ) * Real.cos (ω (Real.toNNReal τ))) (wienerPathLaw y) :=
    integrable_of_bdd ((δ : ℝ) * (1 / 2)) (measurable_intervalIntegral_zero measurable_const
      (fun _ ↦ NNReal.coe_nonneg δ) h2_meas) fun ω ↦ by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / 2) (a := (0 : ℝ))
          (b := (δ : ℝ)) (f := fun τ ↦ -(1 / 2 : ℝ) * Real.cos (ω (Real.toNNReal τ))) fun τ _ ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            linarith [Real.abs_cos_le_one (ω (Real.toNNReal τ))]
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (NNReal.coe_nonneg δ), mul_comm] at hle
        exact hle
  rw [integral_sub (f := fun ω ↦ Real.cos (ω δ) - Real.cos y)
      (hcos_int.sub (integrable_const _)) h2_int,
    integral_sub hcos_int (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_cos_eval_wienerPathLaw]
  simp_rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg δ)]
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (δ : ℝ))) := inferInstance
  have hswap := MeasureTheory.integral_integral_swap (μ := wienerPathLaw y)
    (ν := volume.restrict (Ioc (0 : ℝ) (δ : ℝ)))
    (f := fun ω τ ↦ -(1 / 2 : ℝ) * Real.cos (ω (Real.toNNReal τ)))
    (integrable_of_bdd (1 / 2) h2_meas fun ⟨ω, τ⟩ ↦ by
      dsimp only [Function.uncurry_apply_pair]
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [Real.abs_cos_le_one (ω (Real.toNNReal τ))])
  rw [hswap, ← intervalIntegral.integral_of_le (NNReal.coe_nonneg δ)]
  have hcongr : (∫ τ in (0 : ℝ)..(δ : ℝ),
        ∫ ω, -(1 / 2 : ℝ) * Real.cos (ω (Real.toNNReal τ)) ∂wienerPathLaw y) =
      ∫ τ in (0 : ℝ)..(δ : ℝ), Real.cos y * (-(1 / 2 : ℝ) * Real.exp (-τ / 2)) :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ by
      rw [uIoc_of_le (NNReal.coe_nonneg δ), mem_Ioc] at hτ
      rw [integral_const_mul, integral_cos_eval_wienerPathLaw, Real.coe_toNNReal τ hτ.1.le]; ring)
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hftc : ∫ τ in (0 : ℝ)..(δ : ℝ), -(1 / 2 : ℝ) * Real.exp (-τ / 2) =
      Real.exp (-(δ : ℝ) / 2) - 1 := by
    by_cases hδ0 : (δ : ℝ) = 0
    · simp [hδ0]
    · have hpos : 0 < (δ : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg δ) (Ne.symm hδ0)
      simpa only [neg_zero, zero_div, Real.exp_zero] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
          (f := fun s : ℝ ↦ Real.exp (-s / 2)) hpos.le (by fun_prop)
          (fun τ _ ↦ by simpa [neg_div, mul_comm] using ((hasDerivAt_id τ).neg.div_const 2).exp)
          (Continuous.intervalIntegrable (by fun_prop) 0 (δ : ℝ))
  rw [hftc]; ring

/-- Concrete stochastic reaction–diffusion witness on standard Brownian motion `wienerPathLaw`:
`u(r, y) = exp ((lam - 1 / 2) * r) * cos y` solves `∂_r u = (1 / 2) ∂_{yy} u + lam * u`. -/
theorem wienerPathLaw_cos_feynman_kac (lam : ℝ) (t : ℝ≥0) (x₀ : ℝ) :
    Real.exp ((lam - 1 / 2) * (t : ℝ)) * Real.cos x₀ =
      linearFeynmanKacExpectation wienerPathLaw Real.cos (fun _ _ ↦ lam) t x₀ := by
  let u (r y : ℝ) : ℝ := Real.exp ((lam - 1 / 2) * r) * Real.cos y
  let dt_u (r y : ℝ) : ℝ := (lam - 1 / 2) * Real.exp ((lam - 1 / 2) * r) * Real.cos y
  let Lu (r y : ℝ) : ℝ := -(1 / 2 : ℝ) * Real.exp ((lam - 1 / 2) * r) * Real.cos y
  have hu_c : Continuous (Function.uncurry u) := by dsimp [Function.uncurry, u]; fun_prop
  have hdt_c : Continuous (Function.uncurry dt_u) := by dsimp [Function.uncurry, dt_u]; fun_prop
  have hLu_c : Continuous (Function.uncurry Lu) := by dsimp [Function.uncurry, Lu]; fun_prop
  let Mexp : ℝ := max (Real.exp ((lam - 1 / 2) * (t : ℝ))) 1
  have hexp_le : ∀ r ∈ Icc (0 : ℝ) (t : ℝ), Real.exp ((lam - 1 / 2) * r) ≤ Mexp := fun r hr ↦ by
    by_cases h : 0 ≤ lam - 1 / 2
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 h)).trans (le_max_left _ _)
    · push Not at h; exact (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg h.le hr.1)).trans (le_max_right _ _)
  refine classical_linear_feynman_kac_univ isMarkovPathLawFamily_wienerPathLaw x₀ t Real.cos
    (u := u) (dt_u := dt_u) (Lu := Lu) hu_c.continuousOn
    ⟨Mexp, fun r hr y ↦ by
      dsimp [u]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one y) (Real.exp_nonneg _)).trans
        (by linarith [hexp_le r hr])⟩
    (fun y ↦ by simp [u]) measurable_const ⟨|lam|, fun _ _ _ ↦ le_rfl⟩
    (fun _ _ _ ↦ hdt_c.continuousOn) (fun η hη0 _ ↦ ⟨|lam - 1 / 2| * Mexp, fun r hr y ↦ by
      have hle := mul_le_mul_of_nonneg_left (hexp_le r ⟨hη0.le.trans hr.1, hr.2⟩)
        (abs_nonneg (lam - 1 / 2))
      dsimp [dt_u]; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one y) (by positivity)).trans
        (by linarith)⟩)
    (fun _ _ _ ↦ hLu_c.continuousOn) (fun η hη0 _ ↦ ⟨(1 / 2) * Mexp, fun r hr y ↦ by
      have hle := mul_le_mul_of_nonneg_left (hexp_le r ⟨hη0.le.trans hr.1, hr.2⟩)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      dsimp [Lu]; rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one y) (by positivity)).trans
        (by linarith)⟩)
    (fun _ _ _ y r _ ↦ (((hasDerivAt_id r).const_mul (lam - 1 / 2)).exp.mul_const
      (Real.cos y) |>.congr_deriv (by dsimp [dt_u]; ring)).hasDerivWithinAt)
    (fun r _ y ↦ by dsimp [dt_u, Lu, u]; ring) (fun r _ y δ _ ↦ ?_)
  have hfact : (fun ω : C(ℝ≥0, ℝ) ↦ u r (ω δ) - u r y -
        ∫ τ in (0 : ℝ)..(δ : ℝ), Lu r (ω (Real.toNNReal τ))) =
      fun ω ↦ Real.exp ((lam - 1 / 2) * r) * (Real.cos (ω δ) - Real.cos y -
        ∫ τ in (0 : ℝ)..(δ : ℝ), -(1 / 2 : ℝ) * Real.cos (ω (Real.toNNReal τ))) := by
    ext ω; dsimp [u, Lu]
    have hmul : (fun τ : ℝ ↦ -(1 / 2 : ℝ) * Real.exp ((lam - 1 / 2) * r) *
          Real.cos (ω (Real.toNNReal τ))) =
        fun τ ↦ Real.exp ((lam - 1 / 2) * r) * (-(1 / 2 : ℝ) * Real.cos (ω (Real.toNNReal τ))) :=
      funext fun _ ↦ by ring
    rw [hmul, intervalIntegral.integral_const_mul]; ring
  rw [hfact, integral_const_mul, dynkin_cos_wienerPathLaw, mul_zero]

/-- Concrete invariant-subdomain witness with non-autonomous space-time potential `q(r, y) = 2 r y`
on `D = Icc 0 1 ⊆ ℝ` under `constPathLaw`. -/
theorem constPathLaw_spacetime_feynman_kac_Icc (t : ℝ≥0) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) :
    (1 + x₀) * Real.exp ((t : ℝ) ^ 2 * x₀) =
      linearFeynmanKacExpectation constPathLaw (fun y ↦ 1 + y) (fun r y ↦ 2 * r * y) t x₀ := by
  let u (r y : ℝ) : ℝ := (1 + y) * Real.exp (r ^ 2 * y)
  let dt_u (r y : ℝ) : ℝ := 2 * r * y * (1 + y) * Real.exp (r ^ 2 * y)
  have hu_c : Continuous (Function.uncurry u) := by dsimp [Function.uncurry, u]; fun_prop
  have hdt_c : Continuous (Function.uncurry dt_u) := by dsimp [Function.uncurry, dt_u]; fun_prop
  have hsupp : ∀ᵐ ω ∂constPathLaw x₀, ∀ s : ℝ≥0, ω s ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [show ({ContinuousMap.const ℝ≥0 x₀} : Set C(ℝ≥0, ℝ)) ∈ ae (constPathLaw x₀) by
      rw [constPathLaw_def, mem_ae_dirac_iff isClosed_singleton.measurableSet]; rfl] with ω hω s
    rw [mem_singleton_iff.mp hω]; exact hx₀
  refine classical_linear_feynman_kac isMarkovPathLawFamily_constPathLaw measurableSet_Icc hx₀
    hsupp t (fun y ↦ 1 + y) (u := u) (dt_u := dt_u) (Lu := fun _ _ ↦ 0) hu_c.continuousOn
    ⟨2 * Real.exp ((t : ℝ) ^ 2), fun r hr y hy ↦ by
      dsimp [u]; rw [abs_mul, abs_of_nonneg (by linarith [hy.1]), abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (by linarith [hy.2])
        (Real.exp_le_exp.mpr (by nlinarith [hr.1, hr.2, hy.1, hy.2]))
        (Real.exp_nonneg _) (by norm_num)⟩
    (fun y _ ↦ by simp [u]) (by fun_prop)
    ⟨2 * (t : ℝ), fun r hr y hy ↦ by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hr.1,
        abs_of_nonneg hy.1]; nlinarith [hr.1, hr.2, hy.1, hy.2]⟩
    (fun _ _ _ ↦ hdt_c.continuousOn) (fun η hη0 _ ↦ ⟨4 * (t : ℝ) * Real.exp ((t : ℝ) ^ 2),
      fun r hr y hy ↦ by
        have hr0 : 0 ≤ r := hη0.le.trans hr.1
        have hy1 : y * (1 + y) ≤ 2 := by nlinarith [hy.1, hy.2]
        have h1 : 2 * r * y * (1 + y) ≤ 4 * (t : ℝ) := by
          nlinarith [hr0, hr.2, hy.1, hy1, mul_le_mul_of_nonneg_left hy1 hr0]
        dsimp [dt_u]; rw [abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hr0, abs_of_nonneg hy.1,
          abs_of_nonneg (by linarith [hy.1]), abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul h1 (Real.exp_le_exp.mpr (by nlinarith [hr0, hr.2, hy.1, hy.2]))
          (Real.exp_nonneg _) (by positivity)⟩)
    (fun _ _ _ ↦ continuousOn_const) (fun _ _ _ ↦ ⟨0, fun _ _ _ _ ↦ by simp⟩)
    (fun _ _ _ y _ r _ ↦ ((((hasDerivAt_pow 2 r).mul_const y).exp.const_mul (1 + y)).congr_deriv
      (by dsimp [dt_u]; ring)).hasDerivWithinAt)
    (fun r _ y _ ↦ by dsimp [dt_u, u]; ring)
    (fun r _ y _ δ _ ↦ by rw [constPathLaw_def, integral_dirac]; simp)

/-- **Sharpness of continuity down to `t = 0`**: `u(r, y) = 1_{(0, ∞)}(r)` satisfies boundedness,
`u 0 = u₀ = 0`, and all interior regularity, PDE, and Dynkin hypotheses on `[η, 1] × ℝ` for every
`η > 0`, yet `u 1 0 ≠ linearFeynmanKacExpectation constPathLaw 0 0 1 0`. -/
theorem exists_discontinuous_at_zero_ne_linearFeynmanKacExpectation :
    ∃ (u : ℝ → ℝ → ℝ), (∃ Mu, ∀ r ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, |u r y| ≤ Mu) ∧ (∀ y : ℝ, u 0 y = 0) ∧
      (∀ η, 0 < η → η ≤ 1 → ContinuousOn (Function.uncurry u) (Icc η 1 ×ˢ (univ : Set ℝ))) ∧
      (∀ η, 0 < η → η ≤ 1 → ∀ (y : ℝ), ∀ r ∈ Icc η 1,
        HasDerivWithinAt (fun τ ↦ u τ y) 0 (Icc η 1) r) ∧
      (∀ r ∈ Ioc (0 : ℝ) 1, ∀ (y : ℝ) (δ : ℝ≥0), (δ : ℝ) ≤ r →
        ∫ ω, (u r (ω δ) - u r y - ∫ _ in (0 : ℝ)..(δ : ℝ), (0 : ℝ)) ∂constPathLaw y = 0) ∧
      u 1 0 ≠ linearFeynmanKacExpectation constPathLaw (fun _ ↦ 0) (fun _ _ ↦ 0) 1 0 := by
  refine ⟨fun r _ ↦ if r ≤ 0 then 0 else 1, ⟨1, fun _ _ _ ↦ by dsimp only; split_ifs <;> norm_num⟩,
    fun _ ↦ by simp, fun η hη0 _ ↦ ?_, fun η hη0 _ _ r hr ↦ ?_, fun _ _ _ _ _ ↦ ?_, ?_⟩
  · refine (continuousOn_const (c := (1 : ℝ))).congr fun ⟨r, _⟩ hp ↦ ?_
    simp only [Function.uncurry_apply_pair, ite_eq_right_iff]; intro hr0; linarith [hp.1.1, hη0]
  · refine (hasDerivWithinAt_const r (Icc η 1) (1 : ℝ)).congr (fun τ hτ ↦ ?_)
      (by simp only [ite_eq_right_iff]; intro hr0; linarith [hr.1, hη0])
    simp only [ite_eq_right_iff]; intro hτ0; linarith [hτ.1, hη0]
  · rw [constPathLaw_def, integral_dirac]; simp
  · rw [linearFeynmanKacExpectation_apply, constPathLaw_def, integral_dirac]
    norm_num [linearFeynmanKacPayoff]

/-- **Sharpness of trajectory domain invariance `hsupp`**: on `D = {0}` with `wienerPathLaw`,
`u₀(y) = 1 - cos y` and `u = 0` satisfy every hypothesis of `classical_linear_feynman_kac` except
path invariance on `D`, yet `0 ≠ linearFeynmanKacExpectation wienerPathLaw u₀ 0 1 0`. -/
theorem exists_noninvariant_domain_ne_linearFeynmanKacExpectation :
    let D : Set ℝ := {0}; let u₀ : ℝ → ℝ := fun y ↦ 1 - Real.cos y
    MeasurableSet D ∧ (0 : ℝ) ∈ D ∧ (∀ y ∈ D, (0 : ℝ) = u₀ y) ∧
      (∀ r ∈ Ioc (0 : ℝ) 1, ∀ y ∈ D, ∀ δ : ℝ≥0, (δ : ℝ) ≤ r →
        ∫ _, ((0 : ℝ) - 0 - ∫ _ in (0 : ℝ)..(δ : ℝ), (0 : ℝ)) ∂wienerPathLaw y = 0) ∧
      (0 : ℝ) ≠ linearFeynmanKacExpectation wienerPathLaw u₀ (fun _ _ ↦ 0) 1 0 := by
  refine ⟨measurableSet_singleton 0, rfl, fun y hy ↦ by simp [mem_singleton_iff.mp hy],
    fun _ _ _ _ _ _ ↦ by simp, ?_⟩
  have := isMarkovPathLawFamily_wienerPathLaw.isProbabilityMeasure 0
  have heval : linearFeynmanKacExpectation wienerPathLaw (fun y ↦ 1 - Real.cos y)
      (fun _ _ ↦ 0) 1 0 = 1 - Real.exp (-1 / 2) := by
    rw [linearFeynmanKacExpectation_apply]
    have hsimp : (fun ω : C(ℝ≥0, ℝ) ↦
          linearFeynmanKacPayoff (fun y ↦ 1 - Real.cos y) (fun _ _ ↦ 0) 1 ω) =
        fun ω ↦ 1 - Real.cos (ω 1) := funext fun ω ↦ by simp [linearFeynmanKacPayoff]
    have hcos_int : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ Real.cos (ω 1)) (wienerPathLaw 0) :=
      integrable_of_bdd 1 (Real.continuous_cos.measurable.comp (ContinuousMap.measurable_eval 1))
        fun ω ↦ Real.abs_cos_le_one (ω 1)
    rw [hsimp, integral_sub (integrable_const 1) hcos_int, integral_const, probReal_univ, one_smul,
      integral_cos_eval_wienerPathLaw]; simp [neg_div]
  rw [heval]; linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 / 2 : ℝ) < 0)]

end PositiveWitnessesAndSharpnessCounterexamples
end ProbabilityTheory
