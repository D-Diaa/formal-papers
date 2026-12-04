module

public import PaperLib.InformationTheory.KullbackLeibler.ExponentialWeights
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Optimization.OnlineConvex.ProjectedGradient

/-!
# Continuous Exponential Weights (Hedge) on the Unit Hypercube

Standard-axiom continuous exponential weights (Hedge) with time-varying learning rates on measurable
spaces and on the `m`-dimensional unit hypercube `[0, 1]^m` endowed with product Lebesgue
probability measure `unitCubeProbMeasure m`, reusing `InformationTheory.expWeightsUpdate`,
`InformationTheory.log_integral_exp_mul_le_of_mem_Icc`, and
`Optimization.sum_inv_sqrt_add_one_le_two_sqrt`: the soft-minimum potential `softMinPotential`
and its step-size monotonicity (`softMinPotential_mono_step`), time-varying continuous Hedge
regret bounds via Hoeffding's CGF inequality and volume lower bounds, explicit `O(√(m n log n))`
regret for Lipschitz rewards and for nonnegative one-sided monotone rewards vanishing on the
upper-boundary faces, and positive and boundary-sharpness witnesses on `[0, 1]` and `[0, 1]^2`.

## Main declarations

- Unit hypercube & measure: `Optimization.unitCube`, `Optimization.unitCube_def`,
  `Optimization.mem_unitCube_iff`, `Optimization.measurableSet_unitCube`,
  `Optimization.unitCubeProbMeasure`, `Optimization.unitCubeProbMeasure_def`,
  `Optimization.isProbabilityMeasure_unitCubeProbMeasure`,
  `Optimization.unitCubeProbMeasure_pi_Icc`,
  `Optimization.unitCubeProbMeasure_apply_unitCube`, `Optimization.ae_mem_unitCube`.
- Soft-minimum potential & Hedge iterates: `Optimization.softMinPotential`,
  `Optimization.softMinPotential_def`, `Optimization.softMinPotential_zero_step`,
  `Optimization.softMinPotential_zero_loss`, `Optimization.softMinPotential_mono_step`,
  `Optimization.softMinPotential_le_of_forall_le`, `Optimization.continuousHedgeCumLoss`,
  `Optimization.continuousHedgeCumLoss_def`, `Optimization.continuousHedgeCumLoss_zero`,
  `Optimization.continuousHedgeCumLoss_succ`, `Optimization.continuousHedgeWeights`,
  `Optimization.continuousHedgeWeights_def`, `Optimization.continuousHedgeWeights_zero`,
  `Optimization.isProbabilityMeasure_continuousHedgeWeights`.
- Regret bounds & witnesses: `Optimization.continuousHedge_step_le_softMinPotential_sub`,
  `Optimization.continuousHedge_regret_le_krichene`,
  `Optimization.continuousHedge_reward_regret_le_of_subcube`,
  `Optimization.continuousHedge_reward_regret_lipschitz_le`,
  `Optimization.continuousHedge_reward_regret_oneSided_of_upperBoundaryZero`,
  `Optimization.continuousHedge_reward_regret_unitInterval`,
  `Optimization.oneSided_modulus_of_lipschitz_mul_monotone`,
  `Optimization.continuousHedge_unitInterval_piecewise_witness`,
  `Optimization.not_continuousHedge_regret_sublinear_without_upperBoundaryFaces_witness`,
  `Optimization.not_continuousHedge_regret_sublinear_without_nonneg_witness`.
-/

public section

open scoped ENNReal BigOperators
open Finset MeasureTheory Set

namespace Optimization

section ContinuousHedge

/-- The `m`-dimensional unit hypercube `[0, 1]^m` inside `Fin m → ℝ`. -/
def unitCube (m : ℕ) : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1

/-- Definitional unfolding lemma for `Optimization.unitCube`. -/
theorem unitCube_def (m : ℕ) :
    unitCube m = Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1 := by rfl

/-- Coordinatewise membership characterization for `Optimization.unitCube`. -/
@[simp, grind =] theorem mem_unitCube_iff {m : ℕ} {u : Fin m → ℝ} :
    u ∈ unitCube m ↔ ∀ j : Fin m, u j ∈ Icc (0 : ℝ) 1 := by
  rw [unitCube_def, Set.mem_univ_pi]

/-- Measurability of the unit hypercube `Optimization.unitCube m`. -/
theorem measurableSet_unitCube (m : ℕ) : MeasurableSet (unitCube m) := by
  rw [unitCube_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Uniform Lebesgue probability measure on `[0, 1]^m`, constructed via `Measure.pi`. -/
noncomputable def unitCubeProbMeasure (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m ↦ volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding lemma for `Optimization.unitCubeProbMeasure`. -/
theorem unitCubeProbMeasure_def (m : ℕ) :
    unitCubeProbMeasure m =
      Measure.pi fun _ : Fin m ↦ volume.restrict (Set.Icc (0 : ℝ) 1) := by rfl

private lemma isProbabilityMeasure_restrict_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
    sub_zero, ENNReal.ofReal_one]⟩

instance isProbabilityMeasure_unitCubeProbMeasure (m : ℕ) :
    IsProbabilityMeasure (unitCubeProbMeasure m) := by
  rw [unitCubeProbMeasure_def]
  exact @Measure.pi.instIsProbabilityMeasure (Fin m) (fun _ ↦ ℝ) _ _ _
    fun _ ↦ isProbabilityMeasure_restrict_Icc_zero_one

/-- Measure of any coordinate box `∏ j, [a j, b j] ⊆ [0, 1]^m` under `unitCubeProbMeasure m`. -/
theorem unitCubeProbMeasure_pi_Icc (m : ℕ) {a b : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hb : ∀ j, b j ≤ 1) (hab : ∀ j, a j ≤ b j) :
    unitCubeProbMeasure m (Set.univ.pi fun j ↦ Icc (a j) (b j)) =
      ENNReal.ofReal (∏ j : Fin m, (b j - a j)) := by
  have hprob : ∀ _ : Fin m, IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    fun _ ↦ isProbabilityMeasure_restrict_Icc_zero_one
  rw [unitCubeProbMeasure_def, Measure.pi_pi,
    ENNReal.ofReal_prod_of_nonneg fun j _ ↦ sub_nonneg.mpr (hab j)]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc (ha j) (hb j)), Real.volume_Icc]

/-- Full measure of `unitCube m` under `unitCubeProbMeasure m`. -/
@[simp, grind =] theorem unitCubeProbMeasure_apply_unitCube (m : ℕ) :
    unitCubeProbMeasure m (unitCube m) = 1 := by
  rw [unitCube_def, unitCubeProbMeasure_pi_Icc m (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ ↦ zero_le_one)]; simp

/-- Points are almost surely in `unitCube m` under `unitCubeProbMeasure m`. -/
theorem ae_mem_unitCube (m : ℕ) : ∀ᵐ u ∂(unitCubeProbMeasure m), u ∈ unitCube m := by
  rw [ae_iff]; change unitCubeProbMeasure m (unitCube m)ᶜ = 0
  rw [measure_compl (measurableSet_unitCube m) (measure_ne_top _ _),
    unitCubeProbMeasure_apply_unitCube, measure_univ]; norm_num

/-- Krichene–Balandat–Bayen soft-minimum potential `-(1 / η) * Real.log (∫ exp (-η * L) ∂μ)`. -/
noncomputable def softMinPotential {α : Type*} [MeasurableSpace α] (μ : Measure α) (η : ℝ)
    (L : α → ℝ) : ℝ := -(1 / η) * Real.log (∫ u, Real.exp (-η * L u) ∂μ)

/-- Definitional unfolding lemma for `Optimization.softMinPotential`. -/
theorem softMinPotential_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (η : ℝ)
    (L : α → ℝ) :
    softMinPotential μ η L = -(1 / η) * Real.log (∫ u, Real.exp (-η * L u) ∂μ) := by rfl

/-- Evaluation of `Optimization.softMinPotential` at `η = 0`. -/
@[simp, grind =] theorem softMinPotential_zero_step {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (L : α → ℝ) : softMinPotential μ 0 L = 0 := by simp [softMinPotential]

/-- Evaluation of `Optimization.softMinPotential` for zero loss on a probability space. -/
@[simp, grind =] theorem softMinPotential_zero_loss {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (η : ℝ) : softMinPotential μ η 0 = 0 := by
  simp [softMinPotential]

private lemma integrable_exp_mul_Icc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {X : α → ℝ} {a b : ℝ} (hX : AEMeasurable X μ)
    (hIcc : ∀ᵐ x ∂μ, X x ∈ Icc a b) (v : ℝ) : Integrable (fun x ↦ Real.exp (v * X x)) μ :=
  InformationTheory.integrable_exp_mul_of_ae_abs_le hX (M := max |a| |b|)
    (hIcc.mono fun _ ⟨ha, hb⟩ ↦ abs_le.mpr ⟨by linarith [neg_le_abs a, le_max_left |a| |b|],
      by linarith [le_abs_self b, le_max_right |a| |b|]⟩) v

private lemma integrable_exp_smaller_step {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {η' η : ℝ} (hη' : 0 < η') (hη : η' ≤ η) {L : α → ℝ}
    (hL_exp : Integrable (fun u ↦ Real.exp (-η * L u)) μ) :
    Integrable (fun u ↦ Real.exp (-η' * L u)) μ := by
  have hη_pos : 0 < η := lt_of_lt_of_le hη' hη
  have hp_nn : 0 ≤ η' / η := div_nonneg hη'.le hη_pos.le
  rw [show (fun u ↦ Real.exp (-η' * L u)) = fun u ↦ (Real.exp (-η * L u)) ^ (η' / η) from
    funext fun u ↦ by rw [← Real.exp_mul]; congr 1; field_simp [hη_pos.ne']]
  refine ((integrable_const (1 : ℝ)).add hL_exp).mono'
    ((Real.continuous_rpow_const hp_nn).comp_aestronglyMeasurable hL_exp.aestronglyMeasurable)
    (ae_of_all _ fun u ↦ ?_)
  have hexp_pos : 0 < Real.exp (-η * L u) := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hexp_pos.le _)]; simp only [Pi.add_apply]
  rcases le_total (Real.exp (-η * L u)) 1 with hx1 | hx1
  · exact (Real.rpow_le_one hexp_pos.le hx1 hp_nn).trans (by linarith)
  · have hpow := Real.rpow_le_rpow_of_exponent_le hx1 ((div_le_one hη_pos).mpr hη)
    rw [Real.rpow_one] at hpow; linarith

/-- **Krichene–Balandat–Bayen step-size monotonicity of `softMinPotential`** via Jensen's
inequality (`convexOn_rpow`). -/
theorem softMinPotential_mono_step {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {η' η : ℝ} (hη' : 0 < η') (hη : η' ≤ η) {L : α → ℝ}
    (hL_exp : Integrable (fun u ↦ Real.exp (-η * L u)) μ) :
    softMinPotential μ η L ≤ softMinPotential μ η' L := by
  have hη_pos : 0 < η := lt_of_lt_of_le hη' hη
  have hL'_exp := integrable_exp_smaller_step hη' hη hL_exp
  have hjensen : (∫ u, Real.exp (-η' * L u) ∂μ) ^ (η / η') ≤ ∫ u, Real.exp (-η * L u) ∂μ := by
    have hcomp : (fun x : ℝ ↦ x ^ (η / η')) ∘ (fun u ↦ Real.exp (-η' * L u)) =
        fun u ↦ Real.exp (-η * L u) := funext fun u ↦ by
      dsimp only [Function.comp_apply]; rw [← Real.exp_mul]; congr 1; field_simp [hη'.ne']
    simpa only [Function.comp_apply, ← Real.exp_mul,
      show ∀ u, (-η' * L u) * (η / η') = -η * L u from fun u ↦ by field_simp [hη'.ne']] using
      (convexOn_rpow ((one_le_div hη').mpr hη)).map_integral_le
        (Real.continuous_rpow_const (by positivity)).continuousOn isClosed_Ici
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hL'_exp (hcomp ▸ hL_exp)
  have hI'_pos : 0 < ∫ u, Real.exp (-η' * L u) ∂μ := integral_exp_pos hL'_exp
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hI'_pos _) hjensen
  rw [Real.log_rpow hI'_pos] at hlog; rw [softMinPotential_def, softMinPotential_def]
  have hdiv : Real.log (∫ u, Real.exp (-η' * L u) ∂μ) / η' ≤
      Real.log (∫ u, Real.exp (-η * L u) ∂μ) / η := by
    rw [div_le_div_iff₀ hη' hη_pos]
    exact (mul_le_mul_of_nonneg_right hlog hη'.le).trans_eq' (by field_simp [hη'.ne'])
  linarith [show -(1 / η) * Real.log (∫ u, Real.exp (-η * L u) ∂μ) =
      -(Real.log (∫ u, Real.exp (-η * L u) ∂μ) / η) by ring,
    show -(1 / η') * Real.log (∫ u, Real.exp (-η' * L u) ∂μ) =
      -(Real.log (∫ u, Real.exp (-η' * L u) ∂μ) / η') by ring]

/-- Cumulative loss `L_t(u) = ∑ i ∈ range t, ℓ i u` for continuous Hedge. -/
def continuousHedgeCumLoss {α : Type*} (ℓ : ℕ → α → ℝ) (t : ℕ) (u : α) : ℝ :=
  ∑ i ∈ range t, ℓ i u

/-- Definitional unfolding lemma for `Optimization.continuousHedgeCumLoss`. -/
theorem continuousHedgeCumLoss_def {α : Type*} (ℓ : ℕ → α → ℝ) (t : ℕ) (u : α) :
    continuousHedgeCumLoss ℓ t u = ∑ i ∈ range t, ℓ i u := by rfl

/-- Base cumulative loss at `t = 0` for continuous Hedge. -/
@[simp, grind =] theorem continuousHedgeCumLoss_zero {α : Type*} (ℓ : ℕ → α → ℝ) :
    continuousHedgeCumLoss ℓ 0 = 0 := by ext u; simp [continuousHedgeCumLoss]

/-- Step recurrence for `Optimization.continuousHedgeCumLoss`. -/
@[simp, grind =] theorem continuousHedgeCumLoss_succ {α : Type*} (ℓ : ℕ → α → ℝ) (t : ℕ)
    (u : α) :
    continuousHedgeCumLoss ℓ (t + 1) u = continuousHedgeCumLoss ℓ t u + ℓ t u := by
  simp [continuousHedgeCumLoss, sum_range_succ]

/-- Time-varying continuous Hedge distribution
`expWeightsUpdate μ (η t) (continuousHedgeCumLoss ℓ t)`. -/
noncomputable def continuousHedgeWeights {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (η : ℕ → ℝ) (ℓ : ℕ → α → ℝ) (t : ℕ) : Measure α :=
  InformationTheory.expWeightsUpdate μ (η t) (continuousHedgeCumLoss ℓ t)

/-- Definitional unfolding lemma for `Optimization.continuousHedgeWeights`. -/
theorem continuousHedgeWeights_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (η : ℕ → ℝ)
    (ℓ : ℕ → α → ℝ) (t : ℕ) : continuousHedgeWeights μ η ℓ t =
      InformationTheory.expWeightsUpdate μ (η t) (continuousHedgeCumLoss ℓ t) := by rfl

/-- Initial continuous Hedge distribution at `t = 0` equals the reference measure `μ`. -/
@[simp, grind =] theorem continuousHedgeWeights_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (η : ℕ → ℝ) (ℓ : ℕ → α → ℝ) :
    continuousHedgeWeights μ η ℓ 0 = μ := by simp [continuousHedgeWeights_def]

private lemma aemeasurable_and_ae_mem_Icc_continuousHedgeCumLoss {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {ℓ : ℕ → α → ℝ} {a b : ℕ → ℝ} {n : ℕ}
    (hmeas : ∀ t < n, AEMeasurable (ℓ t) μ) (hIcc : ∀ t < n, ∀ᵐ u ∂μ, ℓ t u ∈ Icc (a t) (b t)) :
    ∀ t ≤ n, AEMeasurable (continuousHedgeCumLoss ℓ t) μ ∧
      ∀ᵐ u ∂μ, continuousHedgeCumLoss ℓ t u ∈ Icc (∑ i ∈ range t, a i) (∑ i ∈ range t, b i) := by
  intro t ht; induction t with
  | zero =>
    rw [continuousHedgeCumLoss_zero]
    exact ⟨aemeasurable_const, ae_of_all _ fun _ ↦ by simp⟩
  | succ k ih =>
    obtain ⟨hm_k, hb_k⟩ := ih (Nat.le_of_succ_le ht)
    refine ⟨?_, ?_⟩
    · rw [show continuousHedgeCumLoss ℓ (k + 1) =
          fun u ↦ continuousHedgeCumLoss ℓ k u + ℓ k u from
        funext fun u ↦ continuousHedgeCumLoss_succ ℓ k u]
      exact hm_k.add (hmeas k ht)
    · filter_upwards [hb_k, hIcc k ht] with u hu1 hu2
      rw [continuousHedgeCumLoss_succ, sum_range_succ, sum_range_succ]
      exact ⟨add_le_add hu1.1 hu2.1, add_le_add hu1.2 hu2.2⟩

/-- Probability measure property for `Optimization.continuousHedgeWeights` under bounded
a.e. measurable losses. -/
theorem isProbabilityMeasure_continuousHedgeWeights {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (η : ℕ → ℝ) {ℓ : ℕ → α → ℝ} {a b : ℕ → ℝ}
    {n : ℕ} (hmeas : ∀ t < n, AEMeasurable (ℓ t) μ)
    (hIcc : ∀ t < n, ∀ᵐ u ∂μ, ℓ t u ∈ Icc (a t) (b t)) {t : ℕ} (ht : t ≤ n) :
    IsProbabilityMeasure (continuousHedgeWeights μ η ℓ t) := by
  obtain ⟨hm, hbd⟩ := aemeasurable_and_ae_mem_Icc_continuousHedgeCumLoss hmeas hIcc t ht
  rw [continuousHedgeWeights_def]
  exact InformationTheory.isProbabilityMeasure_expWeightsUpdate (integrable_exp_mul_Icc hm hbd _)

/-- Single-step Krichene–Balandat–Bayen potential inequality via Hoeffding's CGF bound. -/
theorem continuousHedge_step_le_softMinPotential_sub {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {η : ℕ → ℝ} {ℓ : ℕ → α → ℝ} {a b : ℕ → ℝ}
    {B : ℝ} {n : ℕ} (hη_pos : ∀ t, 0 < η t) (hmeas : ∀ t < n, AEMeasurable (ℓ t) μ)
    (hIcc : ∀ t < n, ∀ᵐ u ∂μ, ℓ t u ∈ Icc (a t) (b t)) (hB : ∀ t < n, b t - a t ≤ B)
    {t : ℕ} (ht : t < n) :
    ∫ u, ℓ t u ∂(continuousHedgeWeights μ η ℓ t) ≤ (B ^ 2 / 8) * η t +
      softMinPotential μ (η t) (continuousHedgeCumLoss ℓ (t + 1)) -
      softMinPotential μ (η t) (continuousHedgeCumLoss ℓ t) := by
  obtain ⟨hm_t, hbd_t⟩ := aemeasurable_and_ae_mem_Icc_continuousHedgeCumLoss hmeas hIcc t ht.le
  obtain ⟨hm_succ, hbd_succ⟩ :=
    aemeasurable_and_ae_mem_Icc_continuousHedgeCumLoss hmeas hIcc (t + 1) ht
  have hexp_t := integrable_exp_mul_Icc hm_t hbd_t (-η t)
  have hexp_succ := integrable_exp_mul_Icc hm_succ hbd_succ (-η t)
  have hprob_t := isProbabilityMeasure_continuousHedgeWeights η hmeas hIcc ht.le
  have hac : continuousHedgeWeights μ η ℓ t ≪ μ := by
    rw [continuousHedgeWeights_def]
    exact InformationTheory.expWeightsUpdate_absolutelyContinuous _ _ _
  have hcgf := InformationTheory.log_integral_exp_mul_le_of_mem_Icc
    ((hmeas t ht).mono_ac hac) (hac.ae_le (hIcc t ht)) (-η t)
  have hratio : ∫ u, Real.exp (-η t * ℓ t u) ∂(continuousHedgeWeights μ η ℓ t) =
      (∫ u, Real.exp (-η t * continuousHedgeCumLoss ℓ (t + 1) u) ∂μ) /
        (∫ u, Real.exp (-η t * continuousHedgeCumLoss ℓ t u) ∂μ) := by
    rw [continuousHedgeWeights_def, InformationTheory.integral_expWeightsUpdate,
      show (fun u ↦ (Real.exp (-η t * continuousHedgeCumLoss ℓ t u) /
          ∫ y, Real.exp (-η t * continuousHedgeCumLoss ℓ t y) ∂μ) •
        Real.exp (-η t * ℓ t u)) = fun u ↦
          Real.exp (-η t * continuousHedgeCumLoss ℓ (t + 1) u) /
            ∫ y, Real.exp (-η t * continuousHedgeCumLoss ℓ t y) ∂μ from funext fun u ↦ by
      rw [smul_eq_mul, div_mul_eq_mul_div, ← Real.exp_add, continuousHedgeCumLoss_succ]
      congr 2; ring]
    exact integral_div _ _
  rw [hratio, Real.log_div (integral_exp_pos hexp_succ).ne' (integral_exp_pos hexp_t).ne']
    at hcgf
  have hwidth_sq : (b t - a t) ^ 2 ≤ B ^ 2 := by
    obtain ⟨u, hu⟩ := (hIcc t ht).exists
    exact pow_le_pow_left₀ (by linarith [hu.1, hu.2]) (hB t ht) 2
  have hdiv_eta : (Real.log (∫ u, Real.exp (-η t * continuousHedgeCumLoss ℓ (t + 1) u) ∂μ) -
        Real.log (∫ u, Real.exp (-η t * continuousHedgeCumLoss ℓ t u) ∂μ)) / η t ≤
      -∫ u, ℓ t u ∂(continuousHedgeWeights μ η ℓ t) + η t * B ^ 2 / 8 := by
    rw [div_le_iff₀ (hη_pos t)]
    have hmul : (-η t) ^ 2 * (b t - a t) ^ 2 / 8 ≤ (-η t) ^ 2 * B ^ 2 / 8 := by gcongr
    linarith [show (-η t * ∫ u, ℓ t u ∂continuousHedgeWeights μ η ℓ t +
          (-η t) ^ 2 * B ^ 2 / 8) =
        (-∫ u, ℓ t u ∂continuousHedgeWeights μ η ℓ t + η t * B ^ 2 / 8) * η t by ring]
  rw [softMinPotential_def, softMinPotential_def]
  have hsub_log : -(1 / η t) * Real.log
        (∫ u, Real.exp (-η t * continuousHedgeCumLoss ℓ (t + 1) u) ∂μ) -
      -(1 / η t) * Real.log (∫ u, Real.exp (-η t * continuousHedgeCumLoss ℓ t u) ∂μ) =
      -((Real.log (∫ u, Real.exp (-η t * continuousHedgeCumLoss ℓ (t + 1) u) ∂μ) -
        Real.log (∫ u, Real.exp (-η t * continuousHedgeCumLoss ℓ t u) ∂μ)) / η t) := by ring
  linarith

/-- **Krichene–Balandat–Bayen time-varying continuous Hedge regret bound**. -/
theorem continuousHedge_regret_le_krichene {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {η : ℕ → ℝ} (hη_pos : ∀ t, 0 < η t) (hη_anti : Antitone η)
    (ℓ : ℕ → α → ℝ) {a b : ℕ → ℝ} {B : ℝ} {n : ℕ} (hmeas : ∀ t < n, AEMeasurable (ℓ t) μ)
    (hIcc : ∀ t < n, ∀ᵐ u ∂μ, ℓ t u ∈ Icc (a t) (b t)) (hB : ∀ t < n, b t - a t ≤ B)
    (uStar : α) :
    ∑ t ∈ range n, ∫ u, ℓ t u ∂(continuousHedgeWeights μ η ℓ t) -
        continuousHedgeCumLoss ℓ n uStar ≤
      (B ^ 2 / 8) * ∑ t ∈ range n, η t +
        (softMinPotential μ (η (n - 1)) (continuousHedgeCumLoss ℓ n) -
          continuousHedgeCumLoss ℓ n uStar) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hsum_step : ∑ t ∈ range n, ∫ u, ℓ t u ∂(continuousHedgeWeights μ η ℓ t) ≤
        (B ^ 2 / 8) * ∑ t ∈ range n, η t + ∑ t ∈ range n, (softMinPotential μ (η t)
          (continuousHedgeCumLoss ℓ (t + 1)) -
          softMinPotential μ (η t) (continuousHedgeCumLoss ℓ t)) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun t ht ↦ by
        linarith [continuousHedge_step_le_softMinPotential_sub hη_pos hmeas hIcc hB
          (mem_range.mp ht)]
    have htele : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∑ t ∈ range k, (softMinPotential μ (η t)
        (continuousHedgeCumLoss ℓ (t + 1)) -
          softMinPotential μ (η t) (continuousHedgeCumLoss ℓ t)) ≤
        softMinPotential μ (η (k - 1)) (continuousHedgeCumLoss ℓ k) := by
      intro k hk hkn; induction k, hk using Nat.le_induction with
      | base => simp
      | succ j _ ih =>
        rw [sum_range_succ, Nat.add_sub_cancel]; have hj_lt : j ≤ n := Nat.le_of_succ_le hkn
        obtain ⟨hm_j, hbd_j⟩ :=
          aemeasurable_and_ae_mem_Icc_continuousHedgeCumLoss hmeas hIcc j hj_lt
        linarith [ih hj_lt, softMinPotential_mono_step μ (hη_pos j) (hη_anti (Nat.sub_le j 1))
          (integrable_exp_mul_Icc hm_j hbd_j (-η (j - 1)))]
    linarith [htele n hn le_rfl]

/-- **Krichene–Balandat–Bayen volume lower-bound estimate** for `softMinPotential`. -/
theorem softMinPotential_le_of_forall_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {η : ℝ} (hη : 0 < η) {L : α → ℝ} (hL : AEMeasurable L μ)
    {S : Set α} (hS : 0 < μ S) {M : ℝ} (hle : ∀ u ∈ S, L u ≤ M)
    (hexp : Integrable (fun u ↦ Real.exp (-η * L u)) μ) :
    softMinPotential μ η L ≤ M + (1 / η) * Real.log ((μ S).toReal)⁻¹ := by
  let g := hL.mk L; have hLg : L =ᵐ[μ] g := hL.ae_eq_mk
  let N := toMeasurable μ {u | L u ≠ g u}
  have hN_zero : μ N = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hLg
  let T : Set α := g ⁻¹' Iic M
  have hS_le_T : μ S ≤ μ T := calc
    μ S ≤ μ (T ∪ N) := measure_mono fun u hu ↦ by
      by_cases huN : u ∈ N; · exact Or.inr huN
      · left; have heq : L u = g u := by_contra fun hne ↦ huN (subset_toMeasurable μ _ hne)
        change g u ≤ M; linarith [hle u hu]
    _ ≤ μ T + μ N := measure_union_le T N
    _ = μ T := by rw [hN_zero, add_zero]
  have hS_tr_pos : 0 < (μ S).toReal := ENNReal.toReal_pos hS.ne' (measure_ne_top μ S)
  have hexp_g : Integrable (fun u ↦ Real.exp (-η * g u)) μ :=
    hexp.congr (hLg.mono fun u hu ↦ by simp [hu])
  have htot_ge : Real.exp (-η * M) * (μ S).toReal ≤ ∫ u, Real.exp (-η * L u) ∂μ := calc
    Real.exp (-η * M) * (μ S).toReal ≤ Real.exp (-η * M) * (μ T).toReal :=
      mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top μ T) hS_le_T)
        (Real.exp_pos _).le
    _ ≤ ∫ u in T, Real.exp (-η * g u) ∂μ := by
      simpa [measureReal_def] using setIntegral_ge_of_const_le_real
        (hL.measurable_mk measurableSet_Iic) (measure_ne_top μ T)
        (fun u (hu : g u ≤ M) ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hu (by linarith)))
        hexp_g.integrableOn
    _ ≤ ∫ u, Real.exp (-η * g u) ∂μ :=
      setIntegral_le_integral hexp_g (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    _ = ∫ u, Real.exp (-η * L u) ∂μ := integral_congr_ae (hLg.symm.mono fun u hu ↦ by simp [hu])
  have hlog_ge : -η * M + Real.log ((μ S).toReal) ≤ Real.log (∫ u, Real.exp (-η * L u) ∂μ) := by
    have h1 := Real.log_le_log (mul_pos (Real.exp_pos _) hS_tr_pos) htot_ge
    rwa [Real.log_mul (Real.exp_pos _).ne' hS_tr_pos.ne', Real.log_exp] at h1
  rw [softMinPotential_def, Real.log_inv]
  nlinarith [mul_le_mul_of_nonneg_left hlog_ge (show 0 ≤ 1 / η by positivity),
    show -(1 / η) * (-η * M) = M by field_simp [hη.ne']]

/-- General subcube-based continuous Hedge reward regret bound on `unitCube m`. -/
theorem continuousHedge_reward_regret_le_of_subcube {m : ℕ} {η : ℕ → ℝ}
    (hη_pos : ∀ t, 0 < η t) (hη_anti : Antitone η) (r : ℕ → (Fin m → ℝ) → ℝ) {a b : ℕ → ℝ}
    {B : ℝ} {n : ℕ} (hmeas : ∀ t < n, AEMeasurable (r t) (unitCubeProbMeasure m))
    (hIcc : ∀ t < n, ∀ u ∈ unitCube m, r t u ∈ Icc (a t) (b t)) (hB : ∀ t < n, b t - a t ≤ B)
    {uStar : Fin m → ℝ} {S : Set (Fin m → ℝ)} {δ ε : ℝ} (hδ_pos : 0 < δ)
    (hvol : ENNReal.ofReal (δ ^ m) ≤ unitCubeProbMeasure m S)
    (hclose : ∀ t < n, ∀ u ∈ S, r t uStar - r t u ≤ ε) :
    ∑ t ∈ range n, r t uStar - ∑ t ∈ range n,
        ∫ u, r t u ∂(continuousHedgeWeights (unitCubeProbMeasure m) η (fun t u ↦ -r t u) t) ≤
      (B ^ 2 / 8) * ∑ t ∈ range n, η t + ((m : ℝ) / η (n - 1)) * Real.log (1 / δ) +
        (n : ℝ) * ε := by
  let ℓ : ℕ → (Fin m → ℝ) → ℝ := fun t u ↦ -r t u
  have hℓ_meas : ∀ t < n, AEMeasurable (ℓ t) (unitCubeProbMeasure m) :=
    fun t ht ↦ (hmeas t ht).neg
  have hℓ_Icc : ∀ t < n, ∀ᵐ u ∂(unitCubeProbMeasure m), ℓ t u ∈ Icc (-b t) (-a t) :=
    fun t ht ↦ (ae_mem_unitCube m).mono fun u hu ↦
      ⟨neg_le_neg (hIcc t ht u hu).2, neg_le_neg (hIcc t ht u hu).1⟩
  have hkric := continuousHedge_regret_le_krichene (unitCubeProbMeasure m) hη_pos hη_anti ℓ
    hℓ_meas hℓ_Icc (B := B) (fun t ht ↦ by linarith [hB t ht]) uStar
  rw [show ∑ t ∈ range n, r t uStar -
      ∑ t ∈ range n, ∫ u, r t u ∂(continuousHedgeWeights (unitCubeProbMeasure m) η ℓ t) =
    ∑ t ∈ range n, ∫ u, ℓ t u ∂(continuousHedgeWeights (unitCubeProbMeasure m) η ℓ t) -
      continuousHedgeCumLoss ℓ n uStar by
    simp only [ℓ, continuousHedgeCumLoss_def, integral_neg, sum_neg_distrib]; ring]
  refine hkric.trans ?_
  have hS_pos : 0 < unitCubeProbMeasure m S :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (pow_pos hδ_pos m)) hvol
  have hS_toReal_ge : δ ^ m ≤ (unitCubeProbMeasure m S).toReal := by
    rw [← ENNReal.toReal_ofReal (pow_nonneg hδ_pos.le m)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hvol
  obtain ⟨hm_n, hbd_n⟩ :=
    aemeasurable_and_ae_mem_Icc_continuousHedgeCumLoss hℓ_meas hℓ_Icc n le_rfl
  have hS_le : ∀ u ∈ S,
      continuousHedgeCumLoss ℓ n u ≤ continuousHedgeCumLoss ℓ n uStar + (n : ℝ) * ε :=
    fun u hu ↦ by
      simp only [continuousHedgeCumLoss_def, ℓ]
      have hs : ∑ t ∈ range n, (-r t u) ≤ ∑ t ∈ range n, (-r t uStar + ε) :=
        sum_le_sum fun t ht ↦ by linarith [hclose t (mem_range.mp ht) u hu]
      simpa [sum_add_distrib, sum_const, nsmul_eq_mul] using hs
  have hlem2 := softMinPotential_le_of_forall_le (hη_pos (n - 1)) hm_n hS_pos hS_le
    (integrable_exp_mul_Icc hm_n hbd_n (-η (n - 1)))
  have hS_tr_pos : 0 < (unitCubeProbMeasure m S).toReal :=
    lt_of_lt_of_le (pow_pos hδ_pos m) hS_toReal_ge
  have hlog_le :
      Real.log ((unitCubeProbMeasure m S).toReal)⁻¹ ≤ (m : ℝ) * Real.log (1 / δ) :=
    (Real.log_le_log (inv_pos.mpr hS_tr_pos) (by
      rw [one_div, inv_pow]
      exact (inv_le_inv₀ hS_tr_pos (pow_pos hδ_pos m)).mpr hS_toReal_ge)).trans_eq
      (Real.log_pow (1 / δ) m)
  have hmul : (1 / η (n - 1)) * Real.log ((unitCubeProbMeasure m S).toReal)⁻¹ ≤
      ((m : ℝ) / η (n - 1)) * Real.log (1 / δ) :=
    (mul_le_mul_of_nonneg_left hlog_le (by positivity [hη_pos (n - 1)])).trans_eq (by ring)
  linarith

private lemma inv_sqrt_step_pos (c : ℝ) (hc : 0 < c) (t : ℕ) :
    0 < c / Real.sqrt (t + 1 : ℝ) := by positivity

private lemma inv_sqrt_step_antitone {c : ℝ} (hc : 0 < c) :
    Antitone (fun t : ℕ ↦ c / Real.sqrt (t + 1 : ℝ)) := fun _ _ hij ↦
  div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hij 1))

private lemma hedge_inv_sqrt_simplify {m n : ℕ} {c L B : ℝ} (hn : 1 ≤ n) (hc : 0 < c) :
    (B ^ 2 / 8) * ∑ t ∈ range n, c / Real.sqrt (t + 1 : ℝ) +
        ((m : ℝ) / (c / Real.sqrt (((n - 1 : ℕ) : ℝ) + 1))) * Real.log (1 / (Real.sqrt n)⁻¹) +
        (n : ℝ) * (L * (Real.sqrt n)⁻¹) ≤
      ((B ^ 2 / 4) * c + ((m : ℝ) / (2 * c)) * Real.log n + L) * Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_eta : ∑ t ∈ range n, c / Real.sqrt (t + 1 : ℝ) ≤ 2 * c * Real.sqrt n := by
    simp_rw [div_eq_mul_inv, ← mul_sum]; nlinarith [sum_inv_sqrt_add_one_le_two_sqrt n]
  have hterm1 := mul_le_mul_of_nonneg_left hsum_eta (show 0 ≤ B ^ 2 / 8 by positivity)
  have hlog_inv : Real.log (1 / (Real.sqrt n)⁻¹) = (1 / 2) * Real.log n := by
    rw [show 1 / (Real.sqrt n)⁻¹ = Real.sqrt n by simp, Real.sqrt_eq_rpow, Real.log_rpow hn_pos]
  have hterm2 : ((m : ℝ) / (c / Real.sqrt (((n - 1 : ℕ) : ℝ) + 1))) *
      Real.log (1 / (Real.sqrt n)⁻¹) = ((m : ℝ) / (2 * c)) * Real.log n * Real.sqrt n := by
    rw [show (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) by exact_mod_cast Nat.sub_add_cancel hn, hlog_inv]
    field_simp [hc.ne']
  have hterm3 : (n : ℝ) * (L * (Real.sqrt n)⁻¹) = L * Real.sqrt n := by
    field_simp [(Real.sqrt_pos.mpr hn_pos).ne']; rw [Real.sq_sqrt hn_pos.le, mul_comm]
  linarith

private lemma min_one_sub_max_zero_ge {x δ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : δ ≤ min 1 (x + δ) - max 0 (x - δ) := by
  rcases le_total x δ with hxd | hxd
  · rw [max_eq_left (sub_nonpos.mpr hxd), sub_zero]; exact le_min hδ1 (by linarith)
  · rw [max_eq_right (sub_nonneg.mpr hxd)]
    rcases le_total (x + δ) 1 with hx1' | hx1' <;>
      [rw [min_eq_right hx1']; rw [min_eq_left hx1']] <;> linarith

/-- **Continuous Hedge `O(√(m n log n))` regret bound for Lipschitz rewards on `[0, 1]^m`**. -/
theorem continuousHedge_reward_regret_lipschitz_le {m : ℕ} {c L B : ℝ} (hc : 0 < c)
    (r : ℕ → (Fin m → ℝ) → ℝ) {a b : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hmeas : ∀ t < n, AEMeasurable (r t) (unitCubeProbMeasure m))
    (hIcc : ∀ t < n, ∀ u ∈ unitCube m, r t u ∈ Icc (a t) (b t)) (hB : ∀ t < n, b t - a t ≤ B)
    (hlip : ∀ t < n, ∀ u ∈ unitCube m, ∀ v ∈ unitCube m, ∀ δ : ℝ,
      (∀ j, |u j - v j| ≤ δ) → r t u - r t v ≤ L * δ)
    {uStar : Fin m → ℝ} (huStar : uStar ∈ unitCube m) :
    ∑ t ∈ range n, r t uStar - ∑ t ∈ range n, ∫ u, r t u ∂(continuousHedgeWeights
        (unitCubeProbMeasure m) (fun t ↦ c / Real.sqrt (t + 1 : ℝ)) (fun t u ↦ -r t u) t) ≤
      ((B ^ 2 / 4) * c + ((m : ℝ) / (2 * c)) * Real.log n + L) * Real.sqrt n := by
  let δ : ℝ := (Real.sqrt n)⁻¹; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδ_pos : 0 < δ := inv_pos.mpr (by positivity)
  have hδ_le : δ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hn))
  let lo : Fin m → ℝ := fun j ↦ max 0 (uStar j - δ)
  let hi : Fin m → ℝ := fun j ↦ min 1 (uStar j + δ)
  let S : Set (Fin m → ℝ) := Set.univ.pi fun j ↦ Icc (lo j) (hi j)
  have hlen : ∀ j, δ ≤ hi j - lo j := fun j ↦
    min_one_sub_max_zero_ge (huStar j trivial).1 (huStar j trivial).2 hδ_pos.le hδ_le
  have hvol : ENNReal.ofReal (δ ^ m) ≤ unitCubeProbMeasure m S := by
    rw [unitCubeProbMeasure_pi_Icc m (fun _ ↦ le_max_left _ _) (fun _ ↦ min_le_left _ _)
      (fun j ↦ by linarith [hlen j, hδ_pos])]
    refine ENNReal.ofReal_le_ofReal ?_; rw [show δ ^ m = ∏ _ : Fin m, δ by simp]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ hδ_pos.le) fun j _ ↦ hlen j
  exact (continuousHedge_reward_regret_le_of_subcube (inv_sqrt_step_pos c hc)
    (inv_sqrt_step_antitone hc) r hmeas hIcc hB hδ_pos hvol fun t ht u hu ↦
      hlip t ht uStar huStar u (fun j _ ↦
        ⟨(le_max_left 0 _).trans (hu j trivial).1, (hu j trivial).2.trans (min_le_left 1 _)⟩) δ
        fun j ↦ abs_le.mpr
          ⟨by linarith [(hu j (mem_univ j)).2.trans (min_le_right 1 (uStar j + δ))],
           by linarith [(le_max_right 0 (uStar j - δ)).trans (hu j (mem_univ j)).1]⟩).trans
    (hedge_inv_sqrt_simplify hn hc)

/-- **Continuous Hedge regret theorem for piecewise-continuous one-sided monotone rewards with
upper-boundary vanishing** on `unitCube m` (`m ≥ 1`). -/
theorem continuousHedge_reward_regret_oneSided_of_upperBoundaryZero {m : ℕ} {c L B : ℝ}
    (hc : 0 < c) (r : ℕ → (Fin m → ℝ) → ℝ) {a b : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hmeas : ∀ t < n, AEMeasurable (r t) (unitCubeProbMeasure m))
    (hIcc : ∀ t < n, ∀ u ∈ unitCube m, r t u ∈ Icc (a t) (b t)) (hB : ∀ t < n, b t - a t ≤ B)
    (hnonneg : ∀ t < n, ∀ u ∈ unitCube m, 0 ≤ r t u)
    (hbdry : ∀ t < n, ∀ u ∈ unitCube m, (∃ j : Fin m, u j = 1) → r t u = 0)
    (hmod : ∀ t < n, ∀ u ∈ unitCube m, ∀ v ∈ unitCube m, ∀ δ : ℝ,
      (∀ j, u j ≤ v j) → (∀ j, v j - u j ≤ δ) → r t u - r t v ≤ L * δ)
    {uStar : Fin m → ℝ} (huStar : uStar ∈ unitCube m) :
    ∑ t ∈ range n, r t uStar - ∑ t ∈ range n, ∫ u, r t u ∂(continuousHedgeWeights
        (unitCubeProbMeasure m) (fun t ↦ c / Real.sqrt (t + 1 : ℝ)) (fun t u ↦ -r t u) t) ≤
      ((B ^ 2 / 4) * c + ((m : ℝ) / (2 * c)) * Real.log n + L) * Real.sqrt n := by
  let δ : ℝ := (Real.sqrt n)⁻¹; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδ_pos : 0 < δ := inv_pos.mpr (by positivity)
  have hδ_le : δ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hn))
  have hex : ∃ S : Set (Fin m → ℝ), ENNReal.ofReal (δ ^ m) ≤ unitCubeProbMeasure m S ∧
      (∀ t < n, ∀ u ∈ S, r t uStar - r t u ≤ L * δ) := by
    by_cases hInt : ∀ j : Fin m, uStar j ≤ 1 - δ
    · refine ⟨Set.univ.pi fun j ↦ Icc (uStar j) (uStar j + δ), ?_, fun t ht u hu ↦
        hmod t ht uStar huStar u (fun j _ ↦ ⟨(huStar j trivial).1.trans (hu j trivial).1,
          (hu j trivial).2.trans (by linarith [hInt j])⟩) δ
          (fun j ↦ (hu j trivial).1) (fun j ↦ by linarith [(hu j trivial).2])⟩
      rw [unitCubeProbMeasure_pi_Icc m (fun j ↦ (huStar j trivial).1)
        (fun j ↦ by linarith [hInt j]) (fun _ ↦ by linarith [hδ_pos])]; simp
    · push Not at hInt; obtain ⟨j₀, hj₀⟩ := hInt
      let uBdry : Fin m → ℝ := fun j ↦ if 1 - δ < uStar j then 1 else uStar j
      have huBdry : uBdry ∈ unitCube m := fun j _ ↦ by
        by_cases hj : 1 - δ < uStar j
        · simp [uBdry, hj]
        · simp [uBdry, hj, (huStar j trivial).1, (huStar j trivial).2]
      refine ⟨Set.univ.pi fun _ : Fin m ↦ Icc (1 - δ) 1, ?_, fun t ht u hu ↦ ?_⟩
      · rw [unitCubeProbMeasure_pi_Icc m (fun _ ↦ by linarith [hδ_le]) (fun _ ↦ le_rfl)
          (fun _ ↦ by linarith [hδ_pos])]; simp [sub_sub_cancel]
      · have h1 := hmod t ht uStar huStar uBdry huBdry δ
          (fun j ↦ by by_cases hj : 1 - δ < uStar j <;> simp [uBdry, hj, (huStar j trivial).2])
          (fun j ↦ by by_cases hj : 1 - δ < uStar j; · simp [uBdry, hj]; linarith
                      · simp [uBdry, hj, hδ_pos.le])
        have h2 := hbdry t ht uBdry huBdry ⟨j₀, by simp [uBdry, hj₀]⟩
        have h3 := hnonneg t ht u
          (fun j _ ↦ ⟨by linarith [(hu j trivial).1, hδ_le], (hu j trivial).2⟩)
        linarith
  obtain ⟨S, hvol, hclose⟩ := hex
  exact (continuousHedge_reward_regret_le_of_subcube (inv_sqrt_step_pos c hc)
    (inv_sqrt_step_antitone hc) r hmeas hIcc hB hδ_pos hvol hclose).trans
    (hedge_inv_sqrt_simplify hn hc)

/-- One-dimensional specialization (`m = 1`) of
`Optimization.continuousHedge_reward_regret_oneSided_of_upperBoundaryZero`. -/
theorem continuousHedge_reward_regret_unitInterval {c L B : ℝ} (hc : 0 < c)
    (r : ℕ → (Fin 1 → ℝ) → ℝ) {a b : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hmeas : ∀ t < n, AEMeasurable (r t) (unitCubeProbMeasure 1))
    (hIcc : ∀ t < n, ∀ u ∈ unitCube 1, r t u ∈ Icc (a t) (b t)) (hB : ∀ t < n, b t - a t ≤ B)
    (hnonneg : ∀ t < n, ∀ u ∈ unitCube 1, 0 ≤ r t u) (hbdry : ∀ t < n, r t (fun _ ↦ 1) = 0)
    (hmod : ∀ t < n, ∀ u ∈ unitCube 1, ∀ v ∈ unitCube 1, ∀ δ : ℝ,
      u 0 ≤ v 0 → v 0 - u 0 ≤ δ → r t u - r t v ≤ L * δ)
    {uStar : Fin 1 → ℝ} (huStar : uStar ∈ unitCube 1) :
    ∑ t ∈ range n, r t uStar - ∑ t ∈ range n, ∫ u, r t u ∂(continuousHedgeWeights
        (unitCubeProbMeasure 1) (fun t ↦ c / Real.sqrt (t + 1 : ℝ)) (fun t u ↦ -r t u) t) ≤
      ((B ^ 2 / 4) * c + (1 / (2 * c)) * Real.log n + L) * Real.sqrt n := by
  simpa using continuousHedge_reward_regret_oneSided_of_upperBoundaryZero hc r hn hmeas hIcc hB
    hnonneg (fun t ht u _ ⟨j, hj⟩ ↦ by
      rw [show u = fun _ ↦ 1 from funext fun k ↦ by rw [Fin.eq_zero k, ← Fin.eq_zero j, hj]]
      exact hbdry t ht)
    (fun t ht u hu v hv δ huv hdiff ↦ hmod t ht u hu v hv δ (huv 0) (hdiff 0)) huStar

/-- One-sided Lipschitz modulus for a product `f * g` of a nonnegative Lipschitz factor `f`
and a coordinatewise nondecreasing factor `g : [0, 1]^m → [0, 1]`. -/
theorem oneSided_modulus_of_lipschitz_mul_monotone {m : ℕ} {L : ℝ} (f g : (Fin m → ℝ) → ℝ)
    (hf_nonneg : ∀ u ∈ unitCube m, 0 ≤ f u) (hf_lip : ∀ u ∈ unitCube m, ∀ v ∈ unitCube m,
      ∀ δ : ℝ, (∀ j, |u j - v j| ≤ δ) → f u - f v ≤ L * δ)
    (hg_Icc : ∀ u ∈ unitCube m, g u ∈ Icc (0 : ℝ) 1)
    (hg_mono : ∀ u ∈ unitCube m, ∀ v ∈ unitCube m, (∀ j, u j ≤ v j) → g u ≤ g v) :
    ∀ u ∈ unitCube m, ∀ v ∈ unitCube m, ∀ δ : ℝ,
      (∀ j, u j ≤ v j) → (∀ j, v j - u j ≤ δ) → f u * g u - f v * g v ≤ L * δ := by
  intro u hu v hv δ huv hdiff
  have h1 := mul_le_mul_of_nonneg_left (hg_mono u hu v hv huv) (hf_nonneg u hu)
  have hfv : f u - f v ≤ L * δ := hf_lip u hu v hv δ fun j ↦ by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (huv j))]; exact hdiff j
  have hLδ : 0 ≤ L * δ := by
    have h0 := hf_lip u hu u hu δ fun j ↦ by
      simp only [sub_self, abs_zero]; linarith [huv j, hdiff j]
    linarith
  linarith [(mul_le_mul_of_nonneg_right hfv (hg_Icc v hv).1).trans
    (mul_le_mul_of_nonneg_left (hg_Icc v hv).2 hLδ)]

end ContinuousHedge

section Witnesses

private lemma ae_const_of_eval_zero_ne_one {m : ℕ} (hm : 0 < m) {f : (Fin m → ℝ) → ℝ} {c : ℝ}
    (h : ∀ u, u ⟨0, hm⟩ ≠ 1 → f u = c) : f =ᵐ[unitCubeProbMeasure m] fun _ ↦ c := by
  change ∀ᵐ u ∂unitCubeProbMeasure m, f u = c; rw [ae_iff]
  refine measure_mono_null (fun u hu ↦ ?_) (by
    rw [unitCubeProbMeasure_def]; exact Measure.pi_eval_preimage_null
      (μ := fun _ : Fin m ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) (i := ⟨0, hm⟩)
      (by rw [Measure.restrict_apply (measurableSet_singleton 1)]
          exact measure_mono_null Set.inter_subset_left Real.volume_singleton))
  change u ⟨0, hm⟩ = 1; by_contra hne; exact hu (h u hne)

/-- Positive continuous Hedge `O(√(n log n))` witness on `[0, 1]` for a discontinuous monotone
reward `r t u = (1 - u 0) * (if 1/2 ≤ u 0 then 1 else 0)`. -/
theorem continuousHedge_unitInterval_piecewise_witness :
    let r : ℕ → (Fin 1 → ℝ) → ℝ := fun _ u ↦ (1 - u 0) * if (1 / 2 : ℝ) ≤ u 0 then 1 else 0
    let uStar : Fin 1 → ℝ := fun _ ↦ 1 / 2
    uStar ∈ unitCube 1 ∧ r 0 uStar = 1 / 2 ∧
      (∀ n : ℕ, 1 ≤ n → ∑ t ∈ range n, r t uStar - ∑ t ∈ range n, ∫ u, r t u ∂
        (continuousHedgeWeights (unitCubeProbMeasure 1) (fun t ↦ 1 / Real.sqrt (t + 1 : ℝ))
          (fun t u ↦ -r t u) t) ≤
        (1 / 4 + (1 / 2) * Real.log n + 1) * Real.sqrt n) := by
  intro r uStar; let f : (Fin 1 → ℝ) → ℝ := fun u ↦ 1 - u 0
  let g : (Fin 1 → ℝ) → ℝ := fun u ↦ if (1 / 2 : ℝ) ≤ u 0 then 1 else 0
  have hr_Icc : ∀ t, ∀ u ∈ unitCube 1, r t u ∈ Icc (0 : ℝ) 1 := fun _ u hu ↦ by
    have hu0 := hu 0 trivial; by_cases h : (1 / 2 : ℝ) ≤ u 0
    · simp only [r, h, ite_true, mul_one, Set.mem_Icc]; constructor <;> linarith [hu0.1, hu0.2]
    · simp only [r, h, ite_false, mul_zero, Set.mem_Icc]; norm_num
  have hmod := oneSided_modulus_of_lipschitz_mul_monotone (m := 1) (L := 1) f g
    (fun u hu ↦ by linarith [(hu 0 trivial).2])
    (fun u _ v _ δ hδ ↦ by
      have h0 := abs_le.mp (hδ 0); change (1 - u 0) - (1 - v 0) ≤ 1 * δ; linarith)
    (fun u _ ↦ by by_cases h : (1 / 2 : ℝ) ≤ u 0 <;> simp only [g, h, ↓reduceIte] <;> norm_num)
    (fun u _ v _ huv ↦ by
      by_cases hu : (1 / 2 : ℝ) ≤ u 0
      · have hv := hu.trans (huv 0); simp only [g, hu, hv, ↓reduceIte, le_rfl]
      · by_cases hv : (1 / 2 : ℝ) ≤ v 0 <;> simp only [g, hu, hv, ↓reduceIte] <;> norm_num)
  have huStar : uStar ∈ unitCube 1 := fun _ _ ↦ by norm_num [uStar]
  refine ⟨huStar, by norm_num [r, uStar], fun n hn ↦ (continuousHedge_reward_regret_unitInterval
    (c := 1) (L := 1) (B := 1) (a := fun _ ↦ 0) (b := fun _ ↦ 1) one_pos r hn
    (fun _ _ ↦ ((measurable_const.sub (measurable_pi_apply 0)).mul (Measurable.ite
      (measurableSet_le measurable_const (measurable_pi_apply 0)) measurable_const
      measurable_const)).aemeasurable) (fun t _ u hu ↦ hr_Icc t u hu)
    (fun _ _ ↦ by norm_num) (fun t _ u hu ↦ (hr_Icc t u hu).1) (fun _ _ ↦ by simp [r])
    (fun _ _ u hu v hv δ huv hdiff ↦ by
      change f u * g u - f v * g v ≤ 1 * δ
      exact hmod u hu v hv δ (fun j ↦ by rw [Fin.eq_zero j]; exact huv)
        (fun j ↦ by rw [Fin.eq_zero j]; exact hdiff)) huStar).trans_eq (by ring)⟩

/-- **Sharpness witness (`m = 2`)**: vanishing only at `(1, 1)` (not all upper-boundary faces)
suffers linear regret `n` against `uStar = (1, 0)`. -/
theorem not_continuousHedge_regret_sublinear_without_upperBoundaryFaces_witness :
    let r : ℕ → (Fin 2 → ℝ) → ℝ := fun _ u ↦ if u 0 = 1 then 1 - u 1 else 0
    let uStar : Fin 2 → ℝ := ![1, 0]
    uStar ∈ unitCube 2 ∧ (∀ t u, u ∈ unitCube 2 → 0 ≤ r t u) ∧
      (∀ t, r t (fun _ ↦ 1) = 0) ∧ (∀ (η : ℕ → ℝ) (n : ℕ), ∑ t ∈ range n, r t uStar -
        ∑ t ∈ range n, ∫ u, r t u ∂(continuousHedgeWeights (unitCubeProbMeasure 2) η
          (fun t u ↦ -r t u) t) = (n : ℝ)) := by
  intro r uStar
  refine ⟨fun j _ ↦ by fin_cases j <;> norm_num [uStar], fun _ u hu ↦ by
    by_cases h : u 0 = 1
    · simp only [r, h, ite_true]; linarith [(hu 1 trivial).2]
    · simp [r, h], fun _ ↦ by simp [r], fun η n ↦ ?_⟩
  have hint_zero : ∀ t, ∫ u, r t u ∂(continuousHedgeWeights (unitCubeProbMeasure 2) η
      (fun t u ↦ -r t u) t) = 0 := fun t ↦ by
    have hac : continuousHedgeWeights (unitCubeProbMeasure 2) η (fun t u ↦ -r t u) t ≪
        unitCubeProbMeasure 2 := by
      rw [continuousHedgeWeights_def]
      exact InformationTheory.expWeightsUpdate_absolutelyContinuous _ _ _
    rw [integral_congr_ae (hac.ae_eq (ae_const_of_eval_zero_ne_one (c := 0) Nat.zero_lt_two
      fun u hu ↦ by simp [r, show u 0 ≠ 1 from fun h ↦ hu (by simpa using h)]))]; simp
  simp [hint_zero, r, uStar]

/-- **Sharpness witness (`m = 1`)**: upper-boundary vanishing `r t 1 = 0` without `0 ≤ r t u`
suffers linear regret `n` against `uStar = 1`. -/
theorem not_continuousHedge_regret_sublinear_without_nonneg_witness :
    let r : ℕ → (Fin 1 → ℝ) → ℝ := fun _ u ↦ if u 0 = 1 then 0 else -1
    let uStar : Fin 1 → ℝ := fun _ ↦ 1
    uStar ∈ unitCube 1 ∧ (∀ t, r t (fun _ ↦ 1) = 0) ∧
      (∀ t, ∀ u ∈ unitCube 1, ∀ v ∈ unitCube 1, u 0 ≤ v 0 → r t u ≤ r t v) ∧
      (∀ (η : ℕ → ℝ) (n : ℕ), ∑ t ∈ range n, r t uStar - ∑ t ∈ range n, ∫ u, r t u ∂
        (continuousHedgeWeights (unitCubeProbMeasure 1) η (fun t u ↦ -r t u) t) = (n : ℝ)) := by
  intro r uStar
  refine ⟨fun _ _ ↦ by norm_num [uStar], fun _ ↦ by simp [r], fun _ u _ v hv huv ↦ by
    by_cases hu0 : u 0 = 1 <;> by_cases hv0 : v 0 = 1 <;> simp only [r, hu0, hv0, ↓reduceIte]
    · norm_num
    · exact absurd (le_antisymm (hv 0 trivial).2 (hu0 ▸ huv)) hv0
    all_goals norm_num, fun η n ↦ ?_⟩
  have hint : ∀ t, ∫ u, r t u ∂(continuousHedgeWeights (unitCubeProbMeasure 1) η
      (fun t u ↦ -r t u) t) = -1 := fun t ↦ by
    have hprob := isProbabilityMeasure_continuousHedgeWeights (μ := unitCubeProbMeasure 1) η
      (ℓ := fun t u ↦ -r t u) (a := fun _ ↦ 0) (b := fun _ ↦ 1) (n := t)
      (fun _ _ ↦ (Measurable.ite ((measurable_pi_apply 0) (measurableSet_singleton 1))
        measurable_const measurable_const).neg.aemeasurable)
      (fun _ _ ↦ ae_of_all _ fun u ↦ by by_cases h : u 0 = 1 <;> simp [r, h]) le_rfl
    have hac : continuousHedgeWeights (unitCubeProbMeasure 1) η (fun t u ↦ -r t u) t ≪
        unitCubeProbMeasure 1 := by
      rw [continuousHedgeWeights_def]
      exact InformationTheory.expWeightsUpdate_absolutelyContinuous _ _ _
    rw [integral_congr_ae (hac.ae_eq (ae_const_of_eval_zero_ne_one (c := -1) one_pos
      fun u hu ↦ by simp [r, show u 0 ≠ 1 from fun h ↦ hu (by simpa using h)])),
      integral_const, smul_eq_mul, measureReal_def, hprob.measure_univ, ENNReal.toReal_one, one_mul]
  simp [hint, r, uStar]

end Witnesses

end Optimization
