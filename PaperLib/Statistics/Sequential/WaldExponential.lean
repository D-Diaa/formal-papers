module

public import PaperLib.Statistics.Sequential.EProcess
public import PaperLib.Statistics.Sequential.WaldIdentity
public import Mathlib.Probability.Moments.Basic

import PaperLib.Statistics.Sequential.ConfidenceSequence
import PaperLib.Statistics.Sequential.WaldMoment
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Martingale.OptionalSampling
import TauCeti.Probability.Process.StoppedValue

/-!
# Wald's Exponential Fundamental Identity and Upper-Tilt Sharpness

This module establishes Wald's exponential fundamental identity
(`\label{thm:wald_fundamental_identity}`), its `IsTestMartingale`/`IsEProcess` laws, the symmetric
Rademacher first-passage Laplace transform and upper-tilt sharpness counterexample
(`\label{rem:wald_fundamental_drift_guard}`), and a joint `[Nontrivial]` witness for all three Wald
identities.

## Main declarations

* `waldExpProcess`, `isTestMartingale_waldExpProcess`, `martingale_waldExpProcess`,
  `isEProcess_waldExpProcess`: Wald's exponential test martingale and e-process.
* `integral_stoppedValue_waldExpProcess_of_le`, `integrable_stoppedValue_waldExpProcess`,
  `integral_stoppedValue_waldExpProcess`, `integral_stoppedValue_waldExpProcess_of_indep`,
  `integral_stoppedValue_waldExpProcess_of_iIndepFun`: Wald's fundamental identity.
* `mgf_eq_cosh_of_symm_rademacher`, `ae_ne_top_sInf_partialSumProcess_eq_one`,
  `integral_cosh_zpow_neg_sInf_partialSumProcess_eq_one`,
  `integral_stoppedValue_waldExpProcess_sInf_eq_one_of_neg`,
  `exists_nontrivial_waldExpProcess_drift_guard_counterexample`,
  `exists_nontrivial_wald_identities_witness`: Rademacher first-passage generating identity,
  upper-tilt sharpness counterexample, and joint `[Nontrivial]` witness.
-/

@[expose] public section

open TopologicalSpace MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Wald's Exponential Process -/

section WaldExponentialDefs

variable {Ω : Type*}

/-- **Wald's exponential process** `Z_n(ω) = φ ^ (-n) * exp (θ * S_n(ω))`. -/
noncomputable def waldExpProcess (X : ℕ → Ω → ℝ) (θ φ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  φ ^ (-(n : ℤ)) * Real.exp (θ * partialSumProcess X n ω)

/-- Definitional formula for `waldExpProcess` at horizon `n`. -/
theorem waldExpProcess_def (X : ℕ → Ω → ℝ) (θ φ : ℝ) (n : ℕ) :
    waldExpProcess X θ φ n = fun ω ↦ φ ^ (-(n : ℤ)) * Real.exp (θ * partialSumProcess X n ω) :=
  rfl

/-- At horizon `0`, `waldExpProcess X θ φ 0 ω` equals `1`. -/
@[simp, grind =]
theorem waldExpProcess_zero (X : ℕ → Ω → ℝ) (θ φ : ℝ) (ω : Ω) :
    waldExpProcess X θ φ 0 ω = 1 := by simp [waldExpProcess]

/-- Multiplicative step-one recurrence for `waldExpProcess` when `φ ≠ 0`. -/
@[simp, grind =]
theorem waldExpProcess_succ (X : ℕ → Ω → ℝ) (θ : ℝ) {φ : ℝ} (hφ : φ ≠ 0) (n : ℕ) (ω : Ω) :
    waldExpProcess X θ φ (n + 1) ω =
      waldExpProcess X θ φ n ω * (φ⁻¹ * Real.exp (θ * X n ω)) := by
  simp only [waldExpProcess, partialSumProcess_succ, mul_add, Real.exp_add]
  rw [show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) + (-1 : ℤ) by omega, zpow_add₀ hφ, zpow_neg_one]; ring

/-- Whenever `0 < φ`, `waldExpProcess X θ φ n ω` is strictly positive for all `n` and `ω`. -/
theorem waldExpProcess_pos (X : ℕ → Ω → ℝ) (θ : ℝ) {φ : ℝ} (hφ : 0 < φ) (n : ℕ) (ω : Ω) :
    0 < waldExpProcess X θ φ n ω :=
  mul_pos (zpow_pos hφ _) (Real.exp_pos _)

/-- Whenever `0 ≤ φ`, `waldExpProcess X θ φ n ω` is nonnegative for all `n` and `ω`. -/
theorem waldExpProcess_nonneg (X : ℕ → Ω → ℝ) (θ : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) (n : ℕ) (ω : Ω) :
    0 ≤ waldExpProcess X θ φ n ω :=
  mul_nonneg (zpow_nonneg hφ _) (Real.exp_pos _).le

end WaldExponentialDefs

/-! ### Wald's Fundamental Exponential Identity -/

section WaldExponentialMartingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ}

/-- **Wald's Exponential Test Martingale.** Under `0 < φ`, `ℱ (k + 1)`-measurable `X k`,
`exp (θ * X k) ∈ L¹(P)`, and `P[exp (θ * X k) | ℱ k] =ᵐ[P] φ`, `waldExpProcess X θ φ` is a
`P`-test martingale with respect to `ℱ`. -/
theorem isTestMartingale_waldExpProcess {θ φ : ℝ} (hφ : 0 < φ)
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (h_int : ∀ k, Integrable (fun ω ↦ Real.exp (θ * X k ω)) P)
    (hmgf : ∀ k, P[fun ω ↦ Real.exp (θ * X k ω) | ℱ k] =ᵐ[P] fun _ ↦ φ) :
    IsTestMartingale (waldExpProcess X θ φ) ℱ P := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦ φ⁻¹ * Real.exp (θ * X k ω)
  have h_eq : waldExpProcess X θ φ = bettingWealthProcess Y 1 1 := by
    ext n ω; induction n with
    | zero => simp
    | succ n ih => rw [waldExpProcess_succ X θ hφ.ne', bettingWealthProcess_succ, ih]; simp [Y]
  rw [h_eq]
  refine isTestMartingale_bettingWealthProcess
    (fun k ↦ (Real.continuous_exp.comp_stronglyMeasurable ((hX_meas k).const_mul θ)).const_mul φ⁻¹)
    (fun k ↦ (h_int k).const_mul φ⁻¹) (fun _ ↦ stronglyMeasurable_const)
    (fun k ↦ Eventually.of_forall fun ω ↦ ?_) (fun k ↦ ?_)
  · simp only [Pi.one_apply, one_mul, add_sub_cancel, Y]
    exact mul_nonneg (inv_nonneg.mpr hφ.le) (Real.exp_pos _).le
  · refine (condExp_smul φ⁻¹ (fun ω ↦ Real.exp (θ * X k ω)) (ℱ k)).trans ?_
    filter_upwards [hmgf k] with ω hω
    simp [hω, inv_mul_cancel₀ hφ.ne']

/-- **Wald's Fundamental Exponential Martingale** (`0 < φ`, `P[exp (θ * X k) | ℱ k] =ᵐ[P] φ`). -/
theorem martingale_waldExpProcess {θ φ : ℝ} (hφ : 0 < φ)
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (h_int : ∀ k, Integrable (fun ω ↦ Real.exp (θ * X k ω)) P)
    (hmgf : ∀ k, P[fun ω ↦ Real.exp (θ * X k ω) | ℱ k] =ᵐ[P] fun _ ↦ φ) :
    Martingale (waldExpProcess X θ φ) ℱ P :=
  (isTestMartingale_waldExpProcess hφ hX_meas h_int hmgf).martingale

/-- **Wald's Exponential E-Process** (`0 < φ`, `P[exp (θ * X k) | ℱ k] =ᵐ[P] φ`). -/
theorem isEProcess_waldExpProcess {θ φ : ℝ} (hφ : 0 < φ)
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (h_int : ∀ k, Integrable (fun ω ↦ Real.exp (θ * X k ω)) P)
    (hmgf : ∀ k, P[fun ω ↦ Real.exp (θ * X k ω) | ℱ k] =ᵐ[P] fun _ ↦ φ) :
    IsEProcess (waldExpProcess X θ φ) ℱ P :=
  (isTestMartingale_waldExpProcess hφ hX_meas h_int hmgf).isEProcess

/-- **Wald's Fundamental Identity (bounded stopping time).** Under the hypotheses of
`martingale_waldExpProcess` and a bounded stopping time `τ ≤ N`, `∫ Z_τ ∂P = 1`. -/
theorem integral_stoppedValue_waldExpProcess_of_le {θ φ : ℝ} {N : ℕ} (hφ : 0 < φ)
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (h_int : ∀ k, Integrable (fun ω ↦ Real.exp (θ * X k ω)) P)
    (hmgf : ∀ k, P[fun ω ↦ Real.exp (θ * X k ω) | ℱ k] =ᵐ[P] fun _ ↦ φ)
    (hτ : IsStoppingTime ℱ τ) (hbdd : ∀ ω, τ ω ≤ N) :
    ∫ ω, stoppedValue (waldExpProcess X θ φ) τ ω ∂P = 1 := by
  have heq := (martingale_waldExpProcess hφ hX_meas h_int hmgf).expected_stoppedValue_eq_zero
    hτ hbdd
  simpa only [waldExpProcess_zero, integral_const, probReal_univ, one_smul] using heq

private lemma waldExpProcess_stopped_min_le_exp_of_one_le {θ φ B : ℝ} {n : ℕ} (hφ : 1 ≤ φ)
    {ω : Ω} (hB : θ * stoppedValue (partialSumProcess X) (fun ω' ↦ min (τ ω') n) ω ≤ B) :
    ‖stoppedValue (waldExpProcess X θ φ) (fun ω' ↦ min (τ ω') n) ω‖ ≤ Real.exp B := by
  have hpos : 0 < stoppedValue (waldExpProcess X θ φ) (fun ω' ↦ min (τ ω') n) ω :=
    waldExpProcess_pos X θ (zero_lt_one.trans_le hφ) _ ω
  rw [Real.norm_eq_abs, abs_of_pos hpos]
  change φ ^ (-(((min (τ ω) (n : WithTop ℕ)).untopA : ℕ) : ℤ)) *
    Real.exp (θ * stoppedValue (partialSumProcess X) (fun ω' ↦ min (τ ω') n) ω) ≤ Real.exp B
  simpa only [one_mul] using mul_le_mul
    (zpow_le_one_of_nonpos₀ hφ (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg _)))
    (Real.exp_le_exp.mpr hB) (Real.exp_pos _).le zero_le_one

/-- **Wald's Fundamental Identity (integrability at unbounded stopping time).** When `1 ≤ φ`,
`τ < ∞` a.s., and `θ * S_{τ ∧ n} ≤ B` a.s., `stoppedValue (waldExpProcess X θ φ) τ ∈ L¹(P)`. -/
theorem integrable_stoppedValue_waldExpProcess {θ φ : ℝ} (hφ : 1 ≤ φ)
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) (hτ : IsStoppingTime ℱ τ)
    (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (hbdd : ∃ B : ℝ, ∀ n : ℕ, ∀ᵐ ω ∂P,
      θ * stoppedValue (partialSumProcess X) (fun ω' ↦ min (τ ω') n) ω ≤ B) :
    Integrable (stoppedValue (waldExpProcess X θ φ) τ) P := by
  rcases hbdd with ⟨B, hB⟩
  have hS := stronglyAdapted_partialSumProcess hX_meas
  refine Integrable.of_bound (measurable_stoppedValue_of_countable (fun n ↦
    (((Real.continuous_exp.comp_stronglyMeasurable ((hS n).const_mul θ)).const_mul
      (φ ^ (-(n : ℤ)))).mono (ℱ.le n)).measurable) hτ.measurable').aestronglyMeasurable
    (Real.exp B) ?_
  filter_upwards [hτ_fin, ae_all_iff.mpr hB] with ω hfin hωB
  lift τ ω to ℕ using hfin with k hk
  have hmin : min (τ ω) (k : WithTop ℕ) = τ ω := hk ▸ min_self (k : WithTop ℕ)
  have heq : stoppedValue (waldExpProcess X θ φ) τ ω =
      stoppedValue (waldExpProcess X θ φ) (fun ω' ↦ min (τ ω') k) ω := by
    change waldExpProcess X θ φ (τ ω).untopA ω =
      waldExpProcess X θ φ (min (τ ω) (k : WithTop ℕ)).untopA ω
    rw [hmin]
  exact heq ▸ waldExpProcess_stopped_min_le_exp_of_one_le hφ (hωB k)

/-- **Wald's Fundamental Exponential Identity (unbounded stopping time).** Under single-step
exponential integrability with `φ ≥ 1`, `τ < ∞` a.s., and `θ * S_{τ ∧ n} ≤ B` a.s.,
`∫ stoppedValue (waldExpProcess X θ φ) τ ∂P = 1`. -/
theorem integral_stoppedValue_waldExpProcess {θ φ : ℝ} (hφ : 1 ≤ φ)
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (h_int : ∀ k, Integrable (fun ω ↦ Real.exp (θ * X k ω)) P)
    (hmgf : ∀ k, P[fun ω ↦ Real.exp (θ * X k ω) | ℱ k] =ᵐ[P] fun _ ↦ φ)
    (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hbdd : ∃ B : ℝ, ∀ n : ℕ, ∀ᵐ ω ∂P,
      θ * stoppedValue (partialSumProcess X) (fun ω' ↦ min (τ ω') n) ω ≤ B) :
    ∫ ω, stoppedValue (waldExpProcess X θ φ) τ ω ∂P = 1 := by
  rcases hbdd with ⟨B, hB⟩
  have hφ_pos : 0 < φ := zero_lt_one.trans_le hφ
  have hmart := martingale_waldExpProcess hφ_pos hX_meas h_int hmgf
  have hlhs := tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp B)
    (fun n ↦ (integrable_stoppedValue ℕ (hτ.min_const n) hmart.integrable
      fun _ ↦ min_le_right _ _).aestronglyMeasurable) (integrable_const (Real.exp B))
    (fun n ↦ by filter_upwards [hB n] with ω hωB using
      waldExpProcess_stopped_min_le_exp_of_one_le hφ hωB)
    (ae_tendsto_stoppedValue_min_atTop (waldExpProcess X θ φ) hτ_fin)
  have heq_n (n : ℕ) := integral_stoppedValue_waldExpProcess_of_le hφ_pos hX_meas h_int hmgf
    (hτ.min_const n) fun _ ↦ min_le_right _ _
  simp_rw [heq_n] at hlhs
  exact tendsto_nhds_unique hlhs tendsto_const_nhds

private lemma indep_exp_props {θ : ℝ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hindep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (X k) inferInstance) P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX0_exp : Integrable (fun ω ↦ Real.exp (θ * X 0 ω)) P) :
    (∀ k, Integrable (fun ω ↦ Real.exp (θ * X k ω)) P) ∧
      ∀ k, P[fun ω ↦ Real.exp (θ * X k ω) | ℱ k] =ᵐ[P] fun _ ↦ mgf (X 0) P θ := by
  refine ⟨fun k ↦ ((hident k).symm.comp (measurable_const_mul θ).exp).integrable_snd hX0_exp,
    fun k ↦ ?_⟩
  filter_upwards [condExp_comp_of_indep hX_meas hindep (fun x ↦ Real.exp (θ * x))
    (measurable_const_mul θ).exp k] with ω hω
  rw [hω]; exact ((hident k).comp (measurable_const_mul θ).exp).integral_eq

/-- **Wald's Exponential Test Martingale (`mgf` independent-filtration specialization).** -/
theorem isTestMartingale_waldExpProcess_of_indep {θ : ℝ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hindep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (X k) inferInstance) P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX0_exp : Integrable (fun ω ↦ Real.exp (θ * X 0 ω)) P) :
    IsTestMartingale (waldExpProcess X θ (mgf (X 0) P θ)) ℱ P := by
  obtain ⟨hint, hce⟩ := indep_exp_props hX_meas hindep hident hX0_exp
  exact isTestMartingale_waldExpProcess (mgf_pos hX0_exp) hX_meas hint hce

/-- **Wald's Exponential Martingale (`mgf` independent-filtration specialization).** -/
theorem martingale_waldExpProcess_of_indep {θ : ℝ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hindep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (X k) inferInstance) P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX0_exp : Integrable (fun ω ↦ Real.exp (θ * X 0 ω)) P) :
    Martingale (waldExpProcess X θ (mgf (X 0) P θ)) ℱ P :=
  (isTestMartingale_waldExpProcess_of_indep hX_meas hindep hident hX0_exp).martingale

/-- **Wald's Exponential E-Process (`mgf` independent-filtration specialization).** -/
theorem isEProcess_waldExpProcess_of_indep {θ : ℝ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hindep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (X k) inferInstance) P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX0_exp : Integrable (fun ω ↦ Real.exp (θ * X 0 ω)) P) :
    IsEProcess (waldExpProcess X θ (mgf (X 0) P θ)) ℱ P :=
  (isTestMartingale_waldExpProcess_of_indep hX_meas hindep hident hX0_exp).isEProcess

/-- **Wald's Fundamental Identity (`mgf` independent-filtration specialization).** -/
theorem integral_stoppedValue_waldExpProcess_of_indep {θ : ℝ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hindep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (X k) inferInstance) P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX0_exp : Integrable (fun ω ↦ Real.exp (θ * X 0 ω)) P) (hmgf_ge_one : 1 ≤ mgf (X 0) P θ)
    (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (hbdd : ∃ B : ℝ, ∀ n : ℕ, ∀ᵐ ω ∂P,
      θ * stoppedValue (partialSumProcess X) (fun ω' ↦ min (τ ω') n) ω ≤ B) :
    ∫ ω, stoppedValue (waldExpProcess X θ (mgf (X 0) P θ)) τ ω ∂P = 1 := by
  obtain ⟨hint, hce⟩ := indep_exp_props hX_meas hindep hident hX0_exp
  exact integral_stoppedValue_waldExpProcess hmgf_ge_one hX_meas hint hce hτ hτ_fin hbdd

/-- **Wald's Fundamental Identity (`mgf` i.i.d. `prefixFiltration` specialization).** For i.i.d.
observations with integrable `exp (θ * X 0)`, `1 ≤ mgf (X 0) P θ`, `τ < ∞` a.s., and
`θ * S_{τ ∧ n} ≤ B` a.s., `∫ stoppedValue (waldExpProcess X θ (mgf (X 0) P θ)) τ ∂P = 1`. -/
theorem integral_stoppedValue_waldExpProcess_of_iIndepFun {θ : ℝ}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX0_exp : Integrable (fun ω ↦ Real.exp (θ * X 0 ω)) P) (hmgf_ge_one : 1 ≤ mgf (X 0) P θ)
    (hτ : IsStoppingTime (prefixFiltration X hX) τ) (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hbdd : ∃ B : ℝ, ∀ n : ℕ, ∀ᵐ ω ∂P,
      θ * stoppedValue (partialSumProcess X) (fun ω' ↦ min (τ ω') n) ω ≤ B) :
    ∫ ω, stoppedValue (waldExpProcess X θ (mgf (X 0) P θ)) τ ω ∂P = 1 :=
  integral_stoppedValue_waldExpProcess_of_indep
    (fun k ↦ (measurable_prefixFiltration_succ X hX k).stronglyMeasurable)
    (hindep.indep_prefixFiltration hX) hident hX0_exp hmgf_ge_one hτ hτ_fin hbdd

end WaldExponentialMartingale

/-! ### Rademacher First-Passage Laplace Transform and Sharpness of Upper Tilt Control -/

section WaldExponentialDriftGuard

private lemma cosh_sub_one_eq_sq_div_two (θ : ℝ) :
    Real.cosh θ - 1 = (Real.exp (θ / 2) - Real.exp (-(θ / 2))) ^ 2 / 2 := by
  rw [Real.cosh_eq]
  have hexp : Real.exp (θ / 2) * Real.exp (-(θ / 2)) = 1 := by rw [← Real.exp_add]; simp
  have h1 : Real.exp (θ / 2) ^ 2 = Real.exp θ := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : Real.exp (-(θ / 2)) ^ 2 = Real.exp (-θ) := by rw [← Real.exp_nat_mul]; ring_nf
  linarith [show (Real.exp (θ / 2) - Real.exp (-(θ / 2))) ^ 2 =
    Real.exp (θ / 2) ^ 2 - 2 * (Real.exp (θ / 2) * Real.exp (-(θ / 2))) +
      Real.exp (-(θ / 2)) ^ 2 by ring]

private lemma one_le_cosh_real (θ : ℝ) : 1 ≤ Real.cosh θ := by
  linarith [cosh_sub_one_eq_sq_div_two θ, sq_nonneg (Real.exp (θ / 2) - Real.exp (-(θ / 2)))]

private lemma one_lt_cosh_of_ne_zero {θ : ℝ} (hθ : θ ≠ 0) : 1 < Real.cosh θ :=
  by linarith [cosh_sub_one_eq_sq_div_two θ, sq_pos_of_ne_zero (sub_ne_zero.mpr
    (Real.exp_injective.ne fun h : θ / 2 = -(θ / 2) ↦ hθ (by linarith)))]

private lemma partialSumProcess_le_one_of_pm_one {Ω : Type*} {X : ℕ → Ω → ℝ} {ω : Ω}
    (hpm : ∀ k, X k ω = 1 ∨ X k ω = -1) :
    ∀ n, (∀ k < n, partialSumProcess X k ω ≠ 1) → partialSumProcess X n ω ≤ 1 := by
  have hint : ∀ n, ∃ z : ℤ, partialSumProcess X n ω = z := fun n ↦ by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ m ihm =>
      obtain ⟨z, hz⟩ := ihm; rcases hpm m with h | h
      · exact ⟨z + 1, by simp [partialSumProcess_succ, hz, h]⟩
      · exact ⟨z - 1, by simp [partialSumProcess_succ, hz, h]; ring⟩
  intro n; induction n with
  | zero => intro _; simp
  | succ m ihm =>
    intro hnot
    obtain ⟨z, hz⟩ := hint m
    have hz_le : z ≤ 1 := by exact_mod_cast hz ▸ ihm fun k hk ↦ hnot k (Nat.lt_succ_of_lt hk)
    have hz_ne : z ≠ 1 := fun h ↦ hnot m (Nat.lt_succ_self m) (by simp [hz, h])
    have hm0 : partialSumProcess X m ω ≤ 0 := by rw [hz]; exact_mod_cast (show z ≤ 0 by omega)
    rw [partialSumProcess_succ]; rcases hpm m with h | h <;> linarith

private lemma sInf_eq_hittingAfter_zero {Ω : Type*} (u : ℕ → Ω → ℝ) (s : Set ℝ) (ω : Ω) :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | u n ω ∈ s}) = hittingAfter u s 0 ω := by
  simp only [hittingAfter_def]; split_ifs with hex
  · obtain ⟨j, _, hj⟩ := hex
    have hne : ({i : ℕ | 0 ≤ i ∧ u i ω ∈ s} : Set ℕ).Nonempty := ⟨j, Nat.zero_le j, hj⟩
    rw [show {n : ℕ | u n ω ∈ s} = {i : ℕ | 0 ≤ i ∧ u i ω ∈ s} by ext i; simp]
    exact (WithTop.coe_sInf' hne (OrderBot.bddBelow _)).symm
  · rw [show {n : ℕ | u n ω ∈ s} = ∅ from Set.eq_empty_of_forall_notMem
      fun i hi ↦ hex ⟨i, Nat.zero_le i, hi⟩]; simp

private lemma hittingAfter_Ici_one_eq_sInf_eq_one_of_pm_one {Ω : Type*} {X : ℕ → Ω → ℝ} {ω : Ω}
    (hpm : ∀ k, X k ω = 1 ∨ X k ω = -1) :
    hittingAfter (partialSumProcess X) {x : ℝ | 1 ≤ x} 0 ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | partialSumProcess X n ω = 1}) := by
  have hrhs := sInf_eq_hittingAfter_zero (partialSumProcess X) {1} ω
  simp only [Set.mem_singleton_iff] at hrhs; rw [hrhs]; apply le_antisymm
  · exact hittingAfter_anti (partialSumProcess X) 0 (fun _ hx ↦ (Set.mem_singleton_iff.mp hx).ge) ω
  · by_cases htop : hittingAfter (partialSumProcess X) {x : ℝ | 1 ≤ x} 0 ω = ⊤
    · simp [htop]
    · have hge1_raw : 1 ≤ partialSumProcess X
          (hittingAfter (partialSumProcess X) {x : ℝ | 1 ≤ x} 0 ω).untopA ω :=
        hittingAfter_mem_set_of_ne_top htop
      lift hittingAfter (partialSumProcess X) {x : ℝ | 1 ≤ x} 0 ω to ℕ using htop with m hm
      have hge1 : 1 ≤ partialSumProcess X m ω := hge1_raw
      have hle1 := partialSumProcess_le_one_of_pm_one hpm m fun k hk heq ↦
        notMem_of_lt_hittingAfter (hm ▸ WithTop.coe_lt_coe.mpr hk) (Nat.zero_le k) heq.ge
      exact hittingAfter_le_of_mem (u := partialSumProcess X) (Nat.zero_le m)
        (Set.mem_singleton_iff.mpr (le_antisymm hle1 hge1))

private lemma stoppedValue_min_hittingAfter_le_one_of_pm_one {Ω : Type*} {X : ℕ → Ω → ℝ}
    {s : Set ℝ} (hs : (1 : ℝ) ∈ s) {ω : Ω} (hpm : ∀ k, X k ω = 1 ∨ X k ω = -1) (n : ℕ) :
    stoppedValue (partialSumProcess X)
      (fun ω' ↦ min (hittingAfter (partialSumProcess X) s 0 ω') n) ω ≤ 1 := by
  lift min (hittingAfter (partialSumProcess X) s 0 ω) (n : WithTop ℕ) to ℕ using
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _) with m hm
  rw [stoppedValue_of_eq (τ := fun ω' ↦ min (hittingAfter (partialSumProcess X) s 0 ω') n) hm.symm]
  exact partialSumProcess_le_one_of_pm_one hpm m fun k hk heq ↦ notMem_of_lt_hittingAfter
    (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hk) (hm ▸ min_le_left _ _)) (Nat.zero_le k)
    (heq.symm ▸ hs)

private lemma sInf_partialSumProcess_eq_one_props {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) :
    (fun ω ↦ sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | partialSumProcess X n ω = 1})) =
        hittingAfter (partialSumProcess X) {1} 0 ∧
      IsStoppingTime (prefixFiltration X hX)
        (fun ω ↦ sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | partialSumProcess X n ω = 1})) ∧
      ∀ ω, sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | partialSumProcess X n ω = 1}) ≠ ⊤ →
        stoppedValue (partialSumProcess X)
          (fun ω' ↦ sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | partialSumProcess X n ω' = 1}))
            ω = 1 := by
  have hτ_hit : (fun ω ↦ sInf ((Nat.cast : ℕ → WithTop ℕ) ''
      {n : ℕ | partialSumProcess X n ω = 1})) = hittingAfter (partialSumProcess X) {1} 0 :=
    funext fun ω ↦ by
      simpa only [Set.mem_singleton_iff] using sInf_eq_hittingAfter_zero (partialSumProcess X) {1} ω
  have hS_adp := stronglyAdapted_partialSumProcess fun k ↦
    (measurable_prefixFiltration_succ X hX k).stronglyMeasurable
  refine ⟨hτ_hit,
    hτ_hit.symm ▸ hS_adp.adapted.isStoppingTime_hittingAfter (measurableSet_singleton 1),
    fun ω hne ↦ ?_⟩
  have hhit_ω := congrFun hτ_hit ω
  have hmem := Set.mem_singleton_iff.mp (hittingAfter_mem_set_of_ne_top (hhit_ω ▸ hne))
  change partialSumProcess X
    (sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | partialSumProcess X n ω = 1})).untopA ω = 1
  rwa [hhit_ω]

section SymmRademacherGeneral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma ae_of_measureReal_eq_one {s : Set Ω} (hs : MeasurableSet s) (hreal : P.real s = 1) :
    ∀ᵐ ω ∂P, ω ∈ s := by
  have hprob : P s = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P s)]
    exact (congrArg ENNReal.ofReal hreal).trans ENNReal.ofReal_one
  have hcompl : P sᶜ = 0 := by
    rw [measure_compl hs (measure_ne_top P s), measure_univ, hprob, tsub_self]
  exact mem_ae_iff.mpr hcompl

private lemma ae_eq_pm_one_of_symm_rademacher {Y : Ω → ℝ} (hY : Measurable Y)
    (hp1 : P.real {ω | Y ω = 1} = 1 / 2) (hm1 : P.real {ω | Y ω = -1} = 1 / 2) :
    ∀ᵐ ω ∂P, Y ω = 1 ∨ Y ω = -1 := by
  have hS₁ : MeasurableSet {ω | Y ω = 1} := hY (measurableSet_singleton 1)
  have hS₂ : MeasurableSet {ω | Y ω = -1} := hY (measurableSet_singleton (-1))
  have hdisj : Disjoint {ω | Y ω = 1} {ω | Y ω = -1} := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
    simp only [Set.mem_ofPred_eq] at h1 h2; linarith
  exact ae_of_measureReal_eq_one (hS₁.union hS₂)
    (by rw [measureReal_union hdisj hS₂, hp1, hm1]; norm_num)

/-- For a symmetric Rademacher random variable `Y` (`P.real {Y = 1} = P.real {Y = -1} = 1 / 2`),
`exp (θ * Y)` is `P`-integrable and its moment generating function equals `Real.cosh θ` for every
`θ : ℝ` (with `1 < Real.cosh θ` whenever `θ ≠ 0`). -/
theorem mgf_eq_cosh_of_symm_rademacher {Y : Ω → ℝ} (hY : Measurable Y)
    (hp1 : P.real {ω | Y ω = 1} = 1 / 2) (hm1 : P.real {ω | Y ω = -1} = 1 / 2) (θ : ℝ) :
    Integrable (fun ω ↦ Real.exp (θ * Y ω)) P ∧ mgf Y P θ = Real.cosh θ ∧
      (θ ≠ 0 → 1 < Real.cosh θ) := by
  have hae := ae_eq_pm_one_of_symm_rademacher hY hp1 hm1
  have hS₁ : MeasurableSet {ω | Y ω = 1} := hY (measurableSet_singleton 1)
  have hS₂ : MeasurableSet {ω | Y ω = -1} := hY (measurableSet_singleton (-1))
  have hi₁ : Integrable ({ω | Y ω = 1}.indicator (1 : Ω → ℝ)) P :=
    (integrable_const 1).indicator hS₁
  have hi₂ : Integrable ({ω | Y ω = -1}.indicator (1 : Ω → ℝ)) P :=
    (integrable_const 1).indicator hS₂
  have hae_ind : (fun ω ↦ {ω' | Y ω' = 1}.indicator (1 : Ω → ℝ) ω -
      {ω' | Y ω' = -1}.indicator (1 : Ω → ℝ) ω) =ᵐ[P] Y := by
    filter_upwards [hae] with ω hω; rcases hω with h1 | hm
    · have hn2 : ω ∉ {ω' | Y ω' = -1} := fun h ↦ by simp only [Set.mem_ofPred_eq] at h; linarith
      simp [Set.indicator_of_notMem hn2, h1]
    · have hn1 : ω ∉ {ω' | Y ω' = 1} := fun h ↦ by simp only [Set.mem_ofPred_eq] at h; linarith
      simp [Set.indicator_of_notMem hn1, hm]
  have hY_int : Integrable Y P := (hi₁.sub hi₂).congr hae_ind
  have hY_mean : ∫ ω, Y ω ∂P = 0 := by
    rw [← integral_congr_ae hae_ind, integral_sub hi₁ hi₂, integral_indicator_one hS₁,
      integral_indicator_one hS₂, hp1, hm1, sub_self]
  let lin : Ω → ℝ := fun ω ↦ Real.cosh θ + Real.sinh θ * Y ω
  have hae_lin : lin =ᵐ[P] fun ω ↦ Real.exp (θ * Y ω) := by
    filter_upwards [hae] with ω hω
    rcases hω with h1 | hm
    · simp only [lin, h1, mul_one]; exact Real.cosh_add_sinh θ
    · simp only [lin, hm, mul_neg, mul_one]; linarith [Real.cosh_sub_sinh θ]
  refine ⟨((integrable_const _).add (hY_int.const_mul _)).congr hae_lin, ?_,
    one_lt_cosh_of_ne_zero⟩
  rw [mgf, ← integral_congr_ae hae_lin,
    integral_add (integrable_const _) (hY_int.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, hY_mean, mul_zero, add_zero]

private lemma ae_forall_pm_one_of_iIndepFun {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hp1 : P.real {ω | X 0 ω = 1} = 1 / 2) (hm1 : P.real {ω | X 0 ω = -1} = 1 / 2) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, X k ω = 1 ∨ X k ω = -1 := by
  rw [ae_all_iff]; intro k
  have hae0 : ∀ᵐ ω ∂P, X 0 ω ∈ ({1, -1} : Set ℝ) := ae_eq_pm_one_of_symm_rademacher (hX 0) hp1 hm1
  exact mem_ae_iff.mpr ((((hident k).measure_mem_eq
    ((measurableSet_singleton (-1)).insert 1).compl)).trans (mem_ae_iff.mp hae0))

private lemma setIntegral_cosh_zpow_neg_sInf_eq_one_of_pos {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hp1 : P.real {ω | X 0 ω = 1} = 1 / 2) (hm1 : P.real {ω | X 0 ω = -1} = 1 / 2)
    {α : ℝ} (hα : 0 < α) :
    ∫ ω in {ω | sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | partialSumProcess X n ω = 1}) ≠ ⊤},
      (Real.cosh α) ^ (-(((sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {n : ℕ | partialSumProcess X n ω = 1})).untopA : ℕ) : ℤ)) ∂P = Real.exp (-α) := by
  set τ : Ω → WithTop ℕ :=
    fun ω ↦ sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | partialSumProcess X n ω = 1})
  obtain ⟨hτ_hit, hτ_raw, hS_τ⟩ := sInf_partialSumProcess_eq_one_props hX
  have hτ : IsStoppingTime (prefixFiltration X hX) τ := hτ_raw
  obtain ⟨hX0_exp, hmgf_eq, hcosh_gt_one⟩ := mgf_eq_cosh_of_symm_rademacher (hX 0) hp1 hm1 α
  have hφ_gt : 1 < Real.cosh α := hcosh_gt_one hα.ne'
  have hmart : Martingale (waldExpProcess X α (Real.cosh α)) (prefixFiltration X hX) P :=
    hmgf_eq ▸ martingale_waldExpProcess_of_indep
      (fun k ↦ (measurable_prefixFiltration_succ X hX k).stronglyMeasurable)
      (hindep.indep_prefixFiltration hX) hident hX0_exp
  let F : ℕ → Ω → ℝ :=
    fun n ↦ stoppedValue (waldExpProcess X α (Real.cosh α)) (fun ω ↦ min (τ ω) n)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) P := fun n ↦
    (integrable_stoppedValue ℕ (hτ.min_const n) hmart.integrable
      fun _ ↦ min_le_right _ _).aestronglyMeasurable
  have hF_int_one : ∀ n : ℕ, ∫ ω, F n ω ∂P = 1 := fun n ↦ by
    have heq := hmart.expected_stoppedValue_eq_zero (hτ.min_const n) fun _ ↦ min_le_right _ _
    simp only [waldExpProcess_zero, integral_const, probReal_univ, one_smul] at heq; exact heq
  have hae_pm := ae_forall_pm_one_of_iIndepFun hX hident hp1 hm1
  have hmin_le1 : ∀ {ω : Ω}, (∀ k, X k ω = 1 ∨ X k ω = -1) → ∀ n : ℕ,
      stoppedValue (partialSumProcess X) (fun ω' ↦ min (τ ω') n) ω ≤ 1 := fun {ω} hpm n ↦ by
    have hfn : (fun ω' ↦ min (τ ω') (n : WithTop ℕ)) =
        fun ω' ↦ min (hittingAfter (partialSumProcess X) {1} 0 ω') n :=
      funext fun ω' ↦ congrArg (fun t ↦ min t (n : WithTop ℕ)) (congrFun hτ_hit ω')
    rw [hfn]
    exact stoppedValue_min_hittingAfter_le_one_of_pm_one (Set.mem_singleton 1) hpm n
  let L : Ω → ℝ := {ω | τ ω ≠ ⊤}.indicator
    (fun ω ↦ (Real.cosh α) ^ (-(((τ ω).untopA : ℕ) : ℤ)) * Real.exp α)
  have hF_bdd : ∀ n : ℕ, ∀ᵐ ω ∂P, ‖F n ω‖ ≤ Real.exp α := fun n ↦ by
    filter_upwards [hae_pm] with ω hpm using waldExpProcess_stopped_min_le_exp_of_one_le hφ_gt.le
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hmin_le1 hpm n) hα.le)
  have hF_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n ↦ F n ω) atTop (𝓝 (L ω)) := by
    filter_upwards [hae_pm] with ω hpm
    by_cases htop : τ ω = ⊤
    · rw [show L ω = 0 by simp [L, htop]]
      have hFn_eq : ∀ n : ℕ, F n ω = waldExpProcess X α (Real.cosh α) n ω := fun n ↦
        stoppedValue_of_eq (τ := fun ω' ↦ min (τ ω') n) (by simp [htop])
      have hFn_le : ∀ n : ℕ, F n ω ≤ ((Real.cosh α)⁻¹) ^ n * Real.exp α := fun n ↦ by
        have hSn : partialSumProcess X n ω ≤ 1 := by
          have hSn_eq : stoppedValue (partialSumProcess X) (fun ω' ↦ min (τ ω') n) ω =
              partialSumProcess X n ω :=
            stoppedValue_of_eq (τ := fun ω' ↦ min (τ ω') n) (by simp [htop])
          exact hSn_eq ▸ hmin_le1 hpm n
        rw [hFn_eq, waldExpProcess_def, zpow_neg, zpow_natCast, inv_pow]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hSn hα.le))
          (inv_nonneg.mpr (pow_nonneg (zero_lt_one.trans hφ_gt).le n))
      have hzero : Tendsto (fun n : ℕ ↦ ((Real.cosh α)⁻¹) ^ n * Real.exp α) atTop (𝓝 0) := by
        simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (inv_nonneg.mpr (zero_lt_one.trans hφ_gt).le) (inv_lt_one_of_one_lt₀ hφ_gt)).mul_const _
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
        (fun n ↦ (hFn_eq n).symm ▸ waldExpProcess_nonneg X α (zero_lt_one.trans hφ_gt).le n ω)
        hFn_le
    · have hZ_eq : L ω = stoppedValue (waldExpProcess X α (Real.cosh α)) τ ω := by
        have hmem : ω ∈ {ω' | τ ω' ≠ ⊤} := htop
        simp only [L, Set.indicator_of_mem hmem]
        change _ = (Real.cosh α) ^ (-(((τ ω).untopA : ℕ) : ℤ)) *
          Real.exp (α * stoppedValue (partialSumProcess X) τ ω)
        rw [hS_τ ω htop, mul_one]
      exact hZ_eq ▸ tendsto_stoppedValue_min_atTop_of_ne_top (waldExpProcess X α (Real.cosh α)) htop
  have hlim := tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp α)
    hF_meas (integrable_const (Real.exp α)) hF_bdd hF_tendsto
  simp_rw [hF_int_one] at hlim
  have hL_int_one : ∫ ω, L ω ∂P = 1 := tendsto_nhds_unique hlim tendsto_const_nhds
  have hL_mul : L = fun ω ↦ ({ω' | τ ω' ≠ ⊤}.indicator
      (fun ω' ↦ (Real.cosh α) ^ (-(((τ ω').untopA : ℕ) : ℤ))) ω) * Real.exp α := by
    ext ω; by_cases hω : ω ∈ {ω' | τ ω' ≠ ⊤} <;> simp [L, hω]
  have hE_meas : MeasurableSet {ω | τ ω ≠ ⊤} := hτ.measurableSet_eq_top.compl
  rw [hL_mul, integral_mul_const, integral_indicator hE_meas] at hL_int_one
  have hmul : (∫ ω in {ω | τ ω ≠ ⊤}, (Real.cosh α) ^ (-(((τ ω).untopA : ℕ) : ℤ)) ∂P) *
      Real.exp α * Real.exp (-α) = Real.exp (-α) := by rw [hL_int_one, one_mul]
  rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul

/-- **Almost-sure hitting of `1` for symmetric Rademacher walks** (`τ = inf {n | S_n = 1} < ⊤`
`P`-almost everywhere). -/
theorem ae_ne_top_sInf_partialSumProcess_eq_one {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hp1 : P.real {ω | X 0 ω = 1} = 1 / 2) (hm1 : P.real {ω | X 0 ω = -1} = 1 / 2) :
    ∀ᵐ ω ∂P,
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | partialSumProcess X n ω = 1}) ≠ ⊤ := by
  set τ : Ω → WithTop ℕ :=
    fun ω ↦ sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | partialSumProcess X n ω = 1})
  obtain ⟨_, hτ, _⟩ := sInf_partialSumProcess_eq_one_props hX
  have hE_meas : MeasurableSet {ω | τ ω ≠ ⊤} := hτ.measurableSet_eq_top.compl
  have hα0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let g : ℕ → Ω → ℝ := fun m ↦ {ω' | τ ω' ≠ ⊤}.indicator
    (fun ω' ↦ (Real.cosh ((1 : ℝ) / ((m : ℝ) + 1))) ^ (-(((τ ω').untopA : ℕ) : ℤ)))
  have hg_meas (m : ℕ) : AEStronglyMeasurable (g m) P := (((measurable_of_countable
    (fun t : WithTop ℕ ↦ (Real.cosh ((1 : ℝ) / ((m : ℝ) + 1))) ^ (-((t.untopA : ℕ) : ℤ)))).comp
      hτ.measurable').indicator hE_meas).aestronglyMeasurable
  have hg_bdd (m : ℕ) : ∀ᵐ ω ∂P, ‖g m ω‖ ≤ 1 := Eventually.of_forall fun ω ↦ by
    by_cases hω : ω ∈ {ω' | τ ω' ≠ ⊤}
    · simp only [g, Set.indicator_of_mem hω, Real.norm_eq_abs,
        abs_of_pos (zpow_pos (zero_lt_one.trans_le (one_le_cosh_real _)) _)]
      exact zpow_le_one_of_nonpos₀ (one_le_cosh_real _)
        (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg _))
    · simp [g, Set.indicator_of_notMem hω]
  have hg_tendsto : ∀ᵐ ω ∂P,
      Tendsto (fun m ↦ g m ω) atTop (𝓝 ({ω' | τ ω' ≠ ⊤}.indicator 1 ω)) :=
    Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ {ω' | τ ω' ≠ ⊤}
      · simp only [g, Set.indicator_of_mem hω, Pi.one_apply]
        have hc : Tendsto (fun m : ℕ ↦ Real.cosh ((1 : ℝ) / ((m : ℝ) + 1))) atTop (𝓝 1) := by
          simpa only [Function.comp_def, Real.cosh_zero] using
            (Real.continuous_cosh.tendsto 0).comp hα0
        simpa only [Function.comp_def, one_zpow] using
          (continuousAt_zpow₀ (1 : ℝ) (-(((τ ω).untopA : ℕ) : ℤ))
            (Or.inl one_ne_zero)).tendsto.comp hc
      · simp [g, Set.indicator_of_notMem hω]
  have hlim := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    hg_meas (integrable_const 1) hg_bdd hg_tendsto
  have hg_int : ∀ m : ℕ, ∫ ω, g m ω ∂P = Real.exp (-((1 : ℝ) / ((m : ℝ) + 1))) := fun m ↦ by
    rw [integral_indicator hE_meas]
    exact setIntegral_cosh_zpow_neg_sInf_eq_one_of_pos hX hindep hident hp1 hm1 (by positivity)
  simp_rw [hg_int] at hlim
  have hrhs : Tendsto (fun m : ℕ ↦ Real.exp (-((1 : ℝ) / ((m : ℝ) + 1)))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp (by simpa only [neg_zero] using hα0.neg)
  exact ae_of_measureReal_eq_one hE_meas
    ((integral_indicator_one hE_meas).symm.trans (tendsto_nhds_unique hlim hrhs))

/-- **First-passage generating identity for symmetric Rademacher walks
(`\label{rem:wald_fundamental_drift_guard}`).** For i.i.d. symmetric Rademacher increments stopped
at `τ = inf {n | S_n = 1}`, `∫ ω, (Real.cosh θ) ^ (-((τ ω).untopA : ℤ)) ∂P = Real.exp (-|θ|)` for
every `θ : ℝ` (hence `= Real.exp (-θ)` for `0 ≤ θ` and `≠ Real.exp (-θ)` for `θ < 0`). -/
theorem integral_cosh_zpow_neg_sInf_partialSumProcess_eq_one {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hp1 : P.real {ω | X 0 ω = 1} = 1 / 2) (hm1 : P.real {ω | X 0 ω = -1} = 1 / 2) (θ : ℝ) :
    let τ : Ω → WithTop ℕ :=
      fun ω ↦ sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | partialSumProcess X n ω = 1})
    Integrable (fun ω ↦ (Real.cosh θ) ^ (-((τ ω).untopA : ℤ))) P ∧
      ∫ ω, (Real.cosh θ) ^ (-((τ ω).untopA : ℤ)) ∂P = Real.exp (-|θ|) := by
  intro τ
  obtain ⟨_, hτ, _⟩ := sInf_partialSumProcess_eq_one_props hX
  have hint : Integrable (fun ω ↦ (Real.cosh θ) ^ (-((τ ω).untopA : ℤ))) P := by
    refine Integrable.of_bound ((measurable_of_countable
      (fun t : WithTop ℕ ↦ (Real.cosh θ) ^ (-(t.untopA : ℤ)))).comp
        hτ.measurable').aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (zpow_pos (zero_lt_one.trans_le (one_le_cosh_real θ)) _)]
    exact zpow_le_one_of_nonpos₀ (one_le_cosh_real θ) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg _))
  refine ⟨hint, ?_⟩
  by_cases hθ0 : θ = 0
  · subst hθ0; simp
  · have hae_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ :=
      ae_ne_top_sInf_partialSumProcess_eq_one hX hindep hident hp1 hm1
    have hE_meas : MeasurableSet {ω | τ ω ≠ ⊤} := hτ.measurableSet_eq_top.compl
    have hset_eq : ∫ ω, (Real.cosh |θ|) ^ (-((τ ω).untopA : ℤ)) ∂P =
        ∫ ω in {ω | τ ω ≠ ⊤}, (Real.cosh |θ|) ^ (-((τ ω).untopA : ℤ)) ∂P := by
      rw [← integral_indicator hE_meas]
      refine integral_congr_ae ?_; filter_upwards [hae_fin] with ω hω
      exact (Set.indicator_of_mem (hω : ω ∈ {ω' | τ ω' ≠ ⊤})
        (fun ω' ↦ (Real.cosh |θ|) ^ (-((τ ω').untopA : ℤ)))).symm
    simp_rw [← Real.cosh_abs θ]
    exact hset_eq.trans
      (setIntegral_cosh_zpow_neg_sInf_eq_one_of_pos hX hindep hident hp1 hm1 (abs_pos.mpr hθ0))

/-- **Failure of Wald's Exponential Identity without upper tilt control (`θ < 0`).** For i.i.d.
symmetric Rademacher increments stopped at `τ = inf {n | S_n = 1}` and every `θ < 0`,
`stoppedValue (waldExpProcess X θ (mgf (X 0) P θ)) τ ∈ L¹(P)` has expectation `exp (2 * θ) ≠ 1`,
and `θ * S_{τ ∧ n}` admits no uniform `P`-almost-sure upper bound `B`. -/
theorem integral_stoppedValue_waldExpProcess_sInf_eq_one_of_neg {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hp1 : P.real {ω | X 0 ω = 1} = 1 / 2) (hm1 : P.real {ω | X 0 ω = -1} = 1 / 2)
    {θ : ℝ} (hθ : θ < 0) :
    let τ : Ω → WithTop ℕ :=
      fun ω ↦ sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | partialSumProcess X n ω = 1})
    Integrable (stoppedValue (waldExpProcess X θ (mgf (X 0) P θ)) τ) P ∧
      ∫ ω, stoppedValue (waldExpProcess X θ (mgf (X 0) P θ)) τ ω ∂P = Real.exp (2 * θ) ∧
      Real.exp (2 * θ) ≠ 1 ∧ ¬ ∃ B : ℝ, ∀ n : ℕ, ∀ᵐ ω ∂P,
        θ * stoppedValue (partialSumProcess X) (fun ω' ↦ min (τ ω') n) ω ≤ B := by
  intro τ
  obtain ⟨_, hτ, hS_τ⟩ := sInf_partialSumProcess_eq_one_props hX
  obtain ⟨hX0_exp, hmgf_eq, _⟩ := mgf_eq_cosh_of_symm_rademacher (hX 0) hp1 hm1 θ
  obtain ⟨hcosh_int, hcosh_val⟩ :=
    integral_cosh_zpow_neg_sInf_partialSumProcess_eq_one hX hindep hident hp1 hm1 θ
  have hae_fin := ae_ne_top_sInf_partialSumProcess_eq_one hX hindep hident hp1 hm1
  have hae_eq : (fun ω ↦ (Real.cosh θ) ^ (-((τ ω).untopA : ℤ)) * Real.exp θ) =ᵐ[P]
      stoppedValue (waldExpProcess X θ (mgf (X 0) P θ)) τ := by
    filter_upwards [hae_fin] with ω hfin
    change _ = (mgf (X 0) P θ) ^ (-(((τ ω).untopA : ℕ) : ℤ)) *
      Real.exp (θ * stoppedValue (partialSumProcess X) τ ω)
    rw [hmgf_eq, hS_τ ω hfin, mul_one]
  have hZ_val : ∫ ω, stoppedValue (waldExpProcess X θ (mgf (X 0) P θ)) τ ω ∂P =
      Real.exp (2 * θ) := by
    rw [← integral_congr_ae hae_eq, integral_mul_const, hcosh_val, abs_of_neg hθ, neg_neg,
      ← Real.exp_add]; ring_nf
  have hne_one : Real.exp (2 * θ) ≠ 1 := (Real.exp_lt_one_iff.mpr (by linarith)).ne
  exact ⟨(hcosh_int.mul_const (Real.exp θ)).congr hae_eq, hZ_val, hne_one, fun hbdd ↦
    hne_one (hZ_val.symm.trans (integral_stoppedValue_waldExpProcess_of_iIndepFun hX hindep hident
      hX0_exp (hmgf_eq ▸ one_le_cosh_real θ) hτ hae_fin hbdd))⟩

end SymmRademacherGeneral

end WaldExponentialDriftGuard

/-! ### Nontrivial Probability-Space Sharpness Counterexample and Joint Wald Witness -/

section NontrivialWitnesses

private noncomputable def waldCoinMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private instance : IsProbabilityMeasure waldCoinMeasure := by
  dsimp [waldCoinMeasure]; infer_instance

private lemma rademacherInfinitePi_props :
    let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ waldCoinMeasure)
    let X : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ if ω k then 1 else -1
    (∀ k, Measurable (X k)) ∧ iIndepFun X P ∧ (∀ k, IdentDistrib (X k) (X 0) P P) ∧
      (∀ k, P.real {ω | X k ω = 1} = 1 / 2 ∧ P.real {ω | X k ω = -1} = 1 / 2) := by
  intro P X
  let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hφ_meas : Measurable φ := Measurable.of_discrete
  have hX : ∀ k, Measurable (X k) := fun k ↦ hφ_meas.comp (measurable_pi_apply k)
  have hmap : ∀ k, P.map (fun ω : ℕ → Bool ↦ ω k) = waldCoinMeasure :=
    fun k ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ waldCoinMeasure) k
  have hp1 : ∀ k, P.real {ω | X k ω = 1} = 1 / 2 := fun k ↦ by
    have hset : {ω : ℕ → Bool | X k ω = 1} = (fun ω : ℕ → Bool ↦ ω k) ⁻¹' {true} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, X]
      cases ω k <;> norm_num
    rw [hset, measureReal_def, ← Measure.map_apply (measurable_pi_apply k)
      (measurableSet_singleton true), hmap k]
    simp [waldCoinMeasure]
  refine ⟨hX, iIndepFun_infinitePi (P := fun _ : ℕ ↦ waldCoinMeasure) (X := fun _ : ℕ ↦ φ)
    (fun _ ↦ hφ_meas), fun k ↦ (IdentDistrib.mk (measurable_pi_apply k).aemeasurable
      (measurable_pi_apply 0).aemeasurable ((hmap k).trans (hmap 0).symm)).comp hφ_meas,
    fun k ↦ ⟨hp1 k, ?_⟩⟩
  have hcompl : {ω : ℕ → Bool | X k ω = -1} = {ω : ℕ → Bool | X k ω = 1}ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, X]; cases ω k <;> norm_num
  have hm1_set : MeasurableSet {ω : ℕ → Bool | X k ω = 1} := hX k (measurableSet_singleton 1)
  rw [hcompl, measureReal_compl hm1_set, probReal_univ, hp1 k]; norm_num

/-- **Sharpness of upper tilt control (`\label{rem:wald_fundamental_drift_guard}`).** For i.i.d.
symmetric Rademacher steps on `ℕ → Bool` stopped at
`τ = hittingAfter (partialSumProcess X) {x | 1 ≤ x} 0` (`= sInf (Nat.cast '' {n | S_n = 1})`),
`mgf = cosh`, `τ < ∞` `P`-a.s., `∫ (cosh θ) ^ (-τ) ∂P = exp (-|θ|)`, and for `θ < 0`,
`∫ Z_τ(θ) ∂P = exp (2 * θ) ≠ 1`. -/
theorem exists_nontrivial_waldExpProcess_drift_guard_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : ℕ → Ω → ℝ) (hX : ∀ k, Measurable (X k)),
      let τ : Ω → WithTop ℕ := hittingAfter (partialSumProcess X) {x : ℝ | 1 ≤ x} 0
      iIndepFun X P ∧ (∀ k, IdentDistrib (X k) (X 0) P P) ∧
      (∀ k, P.real {ω | X k ω = 1} = 1 / 2 ∧ P.real {ω | X k ω = -1} = 1 / 2) ∧
      τ = (fun ω ↦ sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | partialSumProcess X n ω = 1})) ∧
      IsStoppingTime (prefixFiltration X hX) τ ∧ (∀ᵐ ω ∂P, τ ω ≠ ⊤) ∧
      (∀ ω, τ ω ≠ ⊤ → stoppedValue (partialSumProcess X) τ ω = 1) ∧
      (∀ θ : ℝ, Integrable (fun ω ↦ Real.exp (θ * X 0 ω)) P ∧
        mgf (X 0) P θ = Real.cosh θ ∧ (θ ≠ 0 → 1 < Real.cosh θ)) ∧
      (∀ θ : ℝ, ∫ ω, (Real.cosh θ) ^ (-((τ ω).untopA : ℤ)) ∂P = Real.exp (-|θ|)) ∧
      (∀ θ : ℝ, 0 < θ →
        (∀ (n : ℕ) ω, θ * stoppedValue (partialSumProcess X) (fun ω' ↦ min (τ ω') n) ω ≤ θ) ∧
        ∫ ω, (Real.cosh θ) ^ (-((τ ω).untopA : ℤ)) ∂P = Real.exp (-θ)) ∧
      (∀ θ : ℝ, θ < 0 →
        ∫ ω, (Real.cosh θ) ^ (-((τ ω).untopA : ℤ)) ∂P ≠ Real.exp (-θ) ∧
        Integrable (stoppedValue (waldExpProcess X θ (mgf (X 0) P θ)) τ) P ∧
        ∫ ω, stoppedValue (waldExpProcess X θ (mgf (X 0) P θ)) τ ω ∂P = Real.exp (2 * θ) ∧
        Real.exp (2 * θ) ≠ 1 ∧
        ¬ ∃ B : ℝ, ∀ n : ℕ, ∀ᵐ ω ∂P,
          θ * stoppedValue (partialSumProcess X) (fun ω' ↦ min (τ ω') n) ω ≤ B) := by
  let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ waldCoinMeasure)
  let X : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ if ω k then 1 else -1
  obtain ⟨hX, hindep, hident, hsymm⟩ := rademacherInfinitePi_props
  let τ : (ℕ → Bool) → WithTop ℕ := hittingAfter (partialSumProcess X) {x : ℝ | 1 ≤ x} 0
  have hpm : ∀ ω k, X k ω = 1 ∨ X k ω = -1 := fun ω k ↦ by dsimp [X]; cases ω k <;> simp
  have hτ_eq : τ =
      fun ω ↦ sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | partialSumProcess X n ω = 1}) :=
    funext fun ω ↦ hittingAfter_Ici_one_eq_sInf_eq_one_of_pm_one (hpm ω)
  obtain ⟨_, hτ_stop_sInf, hS_sInf⟩ := sInf_partialSumProcess_eq_one_props hX
  obtain ⟨hp1, hm1⟩ := hsymm 0
  have hcosh_eq : ∀ θ : ℝ,
      ∫ ω, (Real.cosh θ) ^ (-((τ ω).untopA : ℤ)) ∂P = Real.exp (-|θ|) := fun θ ↦ by
    rw [hτ_eq]
    exact (integral_cosh_zpow_neg_sInf_partialSumProcess_eq_one hX hindep hident hp1 hm1 θ).2
  have hτ_stop : IsStoppingTime (prefixFiltration X hX) τ := hτ_eq.symm ▸ hτ_stop_sInf
  have hae_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ :=
    hτ_eq.symm ▸ ae_ne_top_sInf_partialSumProcess_eq_one hX hindep hident hp1 hm1
  have hS_τ : ∀ ω, τ ω ≠ ⊤ → stoppedValue (partialSumProcess X) τ ω = 1 := by
    rw [hτ_eq]; exact hS_sInf
  have hmin_le1 (n : ℕ) (ω : ℕ → Bool) :
      stoppedValue (partialSumProcess X) (fun ω' ↦ min (τ ω') n) ω ≤ 1 :=
    stoppedValue_min_hittingAfter_le_one_of_pm_one (Set.mem_ofPred_eq.mpr le_rfl) (hpm ω) n
  refine ⟨ℕ → Bool, inferInstance, inferInstance, P, inferInstance, X, hX, hindep, hident, hsymm,
    hτ_eq, hτ_stop, hae_fin, hS_τ, mgf_eq_cosh_of_symm_rademacher (hX 0) hp1 hm1, hcosh_eq,
    fun θ hθ ↦ ⟨fun n ω ↦ by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hmin_le1 n ω) hθ.le, by rw [hcosh_eq θ, abs_of_pos hθ]⟩,
    fun θ hθ ↦ ?_⟩
  obtain ⟨hneg_int, hneg_val, hneg_ne, hneg_nbdd⟩ :=
    integral_stoppedValue_waldExpProcess_sInf_eq_one_of_neg hX hindep hident hp1 hm1 hθ
  have hτ_sInf :
      (fun ω ↦ sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | partialSumProcess X n ω = 1})) = τ :=
    hτ_eq.symm
  rw [hτ_sInf] at hneg_int hneg_val hneg_nbdd
  exact ⟨by rw [hcosh_eq θ, abs_of_neg hθ, neg_neg]; exact Real.exp_injective.ne (by linarith),
    hneg_int, hneg_val, hneg_ne, hneg_nbdd⟩

/-- Active `[Nontrivial]` witness instantiating `prefixFiltration`, `partialSumProcess`,
`waldExpProcess`, and all three Wald identities on `ℕ → Bool` at a non-constant stopping time `τ`
with `E[τ] = 3 / 2`. -/
theorem exists_nontrivial_wald_identities_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : ℕ → Ω → ℝ) (hX : ∀ k, Measurable (X k))
      (τ : Ω → WithTop ℕ), iIndepFun X P ∧ (∀ k, IdentDistrib (X k) (X 0) P P) ∧
      IsStoppingTime (prefixFiltration X hX) τ ∧ (∃ ω₁ ω₂, τ ω₁ ≠ τ ω₂) ∧
      (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal = 3 / 2 ∧
      ∫ ω, stoppedValue (partialSumProcess X) τ ω ∂P = 0 ∧
      ∫ ω, (stoppedValue (partialSumProcess X) τ ω) ^ 2 ∂P = 3 / 2 ∧
      ∫ ω, stoppedValue (waldExpProcess X 1 (mgf (X 0) P 1)) τ ω ∂P = 1 := by
  let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ waldCoinMeasure)
  let X : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ if ω k then 1 else -1
  obtain ⟨hX, hindep, hident, hsymm⟩ := rademacherInfinitePi_props
  have hmap0 := Measure.infinitePi_map_eval (fun _ : ℕ ↦ waldCoinMeasure) 0
  have hX0_L2 : MemLp (X 0) 2 P := MemLp.of_bound (hX 0).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; dsimp [X]; cases ω 0 <;> norm_num)
  have hX0_mean : ∫ ω, X 0 ω ∂P = 0 := by
    rw [show ∫ ω, X 0 ω ∂P = ∫ b, (if b then (1 : ℝ) else -1) ∂waldCoinMeasure by
      rw [← hmap0, integral_map (measurable_pi_apply 0).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]]
    simp only [waldCoinMeasure, integral_bernoulliMeasure]; norm_num
  have hX0_var : variance (X 0) P = 1 := by
    rw [variance_eq_sub hX0_L2, hX0_mean, show X 0 ^ 2 = fun _ ↦ (1 : ℝ) from
      funext fun ω ↦ by dsimp [X]; cases ω 0 <;> norm_num]; simp
  let τ₀ : (ℕ → Bool) → ℕ := fun ω ↦ if ω 0 then 1 else 2
  let τ : (ℕ → Bool) → WithTop ℕ := fun ω ↦ (τ₀ ω : WithTop ℕ)
  have hτ : IsStoppingTime (prefixFiltration X hX) τ := fun n ↦ match n with
    | 0 => show MeasurableSet[prefixFiltration X hX 0] {ω | τ ω ≤ ((0 : ℕ) : WithTop ℕ)} from by
        rw [show {ω : ℕ → Bool | τ ω ≤ ((0 : ℕ) : WithTop ℕ)} = ∅ by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, τ]
          exact not_le_of_gt (WithTop.coe_lt_coe.mpr (by dsimp [τ₀]; split_ifs <;> omega))]
        exact @MeasurableSet.empty _ (prefixFiltration X hX 0)
    | 1 => show MeasurableSet[prefixFiltration X hX 1] {ω | τ ω ≤ ((1 : ℕ) : WithTop ℕ)} from by
        rw [show {ω : ℕ → Bool | τ ω ≤ ((1 : ℕ) : WithTop ℕ)} = X 0 ⁻¹' {1} by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, τ, τ₀, X]
          cases ω 0 <;> norm_num]
        exact measurable_prefixFiltration_succ X hX 0 (measurableSet_singleton 1)
    | n + 2 => show MeasurableSet[prefixFiltration X hX (n + 2)]
        {ω | τ ω ≤ ((n + 2 : ℕ) : WithTop ℕ)} from by
        rw [show {ω : ℕ → Bool | τ ω ≤ ((n + 2 : ℕ) : WithTop ℕ)} = Set.univ by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, τ]
          exact WithTop.coe_le_coe.mpr (by dsimp [τ₀]; split_ifs <;> omega)]
        exact @MeasurableSet.univ _ (prefixFiltration X hX (n + 2))
  have hτ_bdd : ∀ ω, τ ω ≤ ((2 : ℕ) : WithTop ℕ) :=
    fun ω ↦ WithTop.coe_le_coe.mpr (by dsimp [τ₀]; split_ifs <;> omega)
  have hτ_exp : (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal = 3 / 2 := by
    let ψ : Bool → ℝ := fun b ↦ if b then 1 else 2
    rw [← (hτ.integral_untopA_eq_toReal_lintegral_of_le (P := P) hτ_bdd).2,
      show (fun ω : ℕ → Bool ↦ ((τ ω).untopA : ℝ)) = fun ω ↦ ψ (ω 0) from funext fun ω ↦ by
        change ((τ₀ ω : ℕ) : ℝ) = ψ (ω 0); dsimp [τ₀, ψ]; cases ω 0 <;> norm_num,
      ← integral_map (measurable_pi_apply 0).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable, hmap0]
    simp only [waldCoinMeasure, integral_bernoulliMeasure, ψ]; norm_num
  have hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (lintegral_mono fun ω ↦ ENat.toENNReal_mono (hτ_bdd ω)) (by
      rw [show (fun _ : ℕ → Bool ↦ ENat.toENNReal ((2 : ℕ) : WithTop ℕ)) = fun _ ↦ (2 : ℝ≥0∞) from
        funext fun _ ↦ ENat.toENNReal_coe 2]; simp))
  refine ⟨ℕ → Bool, inferInstance, inferInstance, P, inferInstance, X, hX, τ, hindep, hident, hτ,
    ⟨fun _ ↦ true, fun _ ↦ false, by simp [τ, τ₀]⟩, hτ_exp,
    by rw [integral_stoppedValue_partialSumProcess_of_iIndepFun hX hindep hident
         (hX0_L2.integrable one_le_two) hτ hτ_int, hX0_mean, zero_mul],
    by rw [integral_stoppedValue_partialSumProcess_sq_of_iIndepFun hX hindep hident hX0_L2 hX0_mean
         hτ hτ_int, hX0_var, one_mul, hτ_exp], ?_⟩
  simpa only [waldExpProcess_zero, integral_const, probReal_univ, one_smul] using
    (martingale_waldExpProcess_of_indep
      (fun k ↦ (measurable_prefixFiltration_succ X hX k).stronglyMeasurable)
      (hindep.indep_prefixFiltration hX) hident
      (mgf_eq_cosh_of_symm_rademacher (hX 0) (hsymm 0).1 (hsymm 0).2 1).1
    ).expected_stoppedValue_eq_zero hτ hτ_bdd

end NontrivialWitnesses

end ProbabilityTheory
