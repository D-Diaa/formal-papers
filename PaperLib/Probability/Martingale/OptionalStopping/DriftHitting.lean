/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Process.HittingTime
public import PaperLib.Probability.Martingale.OptionalStopping.DriftWaitingTime

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Hitting-Probability and Quadratic-Drift Waiting-Time Bounds

Discrete-time hitting-probability and quadratic-drift waiting-time bounds for adapted real
processes stopped at extended-natural stopping times, extending `MeasureTheory.minStoppingTime`
under standard Lean axioms.

## Main results

* `PaperLib.MeasureTheory.stoppedProcess_eq_minStoppingTime`,
  `PaperLib.MeasureTheory.stoppedProcess_eq_fun_minStoppingTime`,
  `PaperLib.MeasureTheory.stoppedValue_eq_apply_toNat`,
  `PaperLib.MeasureTheory.stoppedProcess_succ_sub`,
  `PaperLib.MeasureTheory.supermartingale_stoppedProcess_of_step_condExp_le`,
  `PaperLib.MeasureTheory.supermartingale_minStoppingTime_of_step_condExp_le`,
  `PaperLib.MeasureTheory.submartingale_stoppedProcess_of_step_condExp_ge`: stopped identities and
  conditional drift constructors.
* `PaperLib.MeasureTheory.measureReal_stoppedValue_ge_le_of_supermartingale`,
  `PaperLib.MeasureTheory.measureReal_stoppedValue_eq_zero_ge_of_supermartingale`,
  `PaperLib.MeasureTheory.drift_prob_ge`,
  `PaperLib.MeasureTheory.drift_prob_zero`,
  `PaperLib.MeasureTheory.drift_prob_zero_of_const_init`,
  `PaperLib.MeasureTheory.drift_prob_ge_hittingAfter`,
  `PaperLib.MeasureTheory.drift_prob_zero_hittingAfter`: upper- and lower-barrier hitting bounds.
* `PaperLib.MeasureTheory.drift_walk_lintegral_le`,
  `PaperLib.MeasureTheory.drift_walk_ae_lt_top`,
  `PaperLib.MeasureTheory.drift_walk_le`,
  `PaperLib.MeasureTheory.drift_walk_two_lintegral_le`,
  `PaperLib.MeasureTheory.drift_walk_two_ae_lt_top`,
  `PaperLib.MeasureTheory.drift_walk_two_le`: two- and one-barrier quadratic-drift waiting-time
  bounds (`≤ 5 * s^2 / σsq` and `≤ (E[X_τ^2] - s^2) / σsq`).

## References

* D. Williams, *Probability with Martingales*, Cambridge University Press, 1991,
  `doi:10.1017/cbo9780511813658`, ISBN `9780521404556`.
* A. N. Shiryaev, *Probability*, 2nd ed., Springer, 1996,
  `doi:10.1007/978-1-4757-2539-1`, ISBN `9781475725414`.

## Tags

martingale, optional stopping, hitting time, waiting time, quadratic drift
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal MeasureTheory

namespace PaperLib.MeasureTheory

/-! ### Stopped-process helpers and step conditional-expectation constructors -/

section StoppedProcessConstructors

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Pointwise identification of Mathlib's `stoppedProcess` with `minStoppingTime`. -/
theorem stoppedProcess_eq_minStoppingTime {β : Type*} (X : ℕ → Ω → β) (τ : Ω → ℕ∞) (t : ℕ)
    (ω : Ω) : stoppedProcess X τ t ω = X (minStoppingTime τ t ω) ω := by
  dsimp only [stoppedProcess]
  have h : min (t : WithTop ℕ) (τ ω) = ((minStoppingTime τ t ω : ℕ) : WithTop ℕ) := by
    change min (t : ℕ∞) (τ ω) = (minStoppingTime τ t ω : ℕ∞)
    rw [coe_minStoppingTime, min_comm]
  exact congrArg (fun u : WithTop ℕ ↦ X u.untopA ω) h

/-- Function-level identification of `stoppedProcess X τ` with `minStoppingTime`. -/
theorem stoppedProcess_eq_fun_minStoppingTime {β : Type*} (X : ℕ → Ω → β) (τ : Ω → ℕ∞) :
    stoppedProcess X τ = fun t ω ↦ X (minStoppingTime τ t ω) ω :=
  funext₂ fun t ω ↦ stoppedProcess_eq_minStoppingTime X τ t ω

/-- On `{ω | τ ω < ⊤}`, `stoppedValue X τ ω` coincides with `X (τ ω).toNat ω`. -/
theorem stoppedValue_eq_apply_toNat {β : Type*} (X : ℕ → Ω → β) {τ : Ω → ℕ∞} {ω : Ω}
    (hω : τ ω < ⊤) : stoppedValue X τ ω = X (τ ω).toNat ω := by
  dsimp only [stoppedValue]
  have h : τ ω = ((τ ω).toNat : WithTop ℕ) := by
    change τ ω = ((τ ω).toNat : ℕ∞)
    exact (ENat.natCast_toNat hω.ne).symm
  exact congrArg (fun u : WithTop ℕ ↦ X u.untopA ω) h

/-- One-step difference of a stopped real process equals the unstopped increment on `{t < τ}`. -/
theorem stoppedProcess_succ_sub (X : ℕ → Ω → ℝ) (τ : Ω → ℕ∞) (t : ℕ) (ω : Ω) :
    stoppedProcess X τ (t + 1) ω - stoppedProcess X τ t ω =
      {ω' | (t : ℕ∞) < τ ω'}.indicator (fun ω' ↦ X (t + 1) ω' - X t ω') ω := by
  rw [stoppedProcess_eq_minStoppingTime, stoppedProcess_eq_minStoppingTime]
  by_cases hlt : (t : ℕ∞) < τ ω
  · have h1 : ((t + 1 : ℕ) : ℕ∞) ≤ τ ω := by
      cases hτ : τ ω using ENat.recTopCoe with
      | top => simp
      | coe m =>
        rw [hτ, Nat.cast_lt] at hlt
        exact_mod_cast Nat.succ_le_of_lt hlt
    rw [Set.indicator_of_mem hlt, minStoppingTime_of_ge h1, minStoppingTime_of_ge hlt.le]
  · have hle := not_lt.mp hlt
    rw [Set.indicator_of_notMem hlt,
      minStoppingTime_of_le (hle.trans (by exact_mod_cast Nat.le_succ t)),
      minStoppingTime_of_le hle, sub_self]

/-- **Stopped supermartingale constructor from conditional step increments**. -/
theorem supermartingale_stoppedProcess_of_step_condExp_le {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} {τ : Ω → ℕ∞} (hX : StronglyAdapted ℱ X)
    (hint : ∀ t, Integrable (X t) P) (hτ : IsStoppingTime ℱ τ) (hstep : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < τ ω → P[fun ω' ↦ X (t + 1) ω' - X t ω' | ℱ t] ω ≤ 0) :
    Supermartingale (stoppedProcess X τ) ℱ P := by
  have hadp := hX.stoppedProcess_of_discrete hτ
  have hints := fun t ↦ integrable_stoppedProcess hτ hint t
  refine supermartingale_nat hadp hints fun t ↦ ?_
  have hsub_eq : stoppedProcess X τ (t + 1) - stoppedProcess X τ t =
      {ω | (t : ℕ∞) < τ ω}.indicator (fun ω ↦ X (t + 1) ω - X t ω) :=
    funext fun ω ↦ stoppedProcess_succ_sub X τ t ω
  have hce_sub : P[stoppedProcess X τ (t + 1) | ℱ t] - stoppedProcess X τ t =ᵐ[P]
      P[stoppedProcess X τ (t + 1) - stoppedProcess X τ t | ℱ t] :=
    (condExp_of_stronglyMeasurable (ℱ.le t) (hadp t) (hints t) ▸
      condExp_sub (hints (t + 1)) (hints t) (ℱ t)).symm
  have hce_ind : P[stoppedProcess X τ (t + 1) - stoppedProcess X τ t | ℱ t] =ᵐ[P]
      {ω | (t : ℕ∞) < τ ω}.indicator P[fun ω ↦ X (t + 1) ω - X t ω | ℱ t] :=
    hsub_eq ▸ condExp_indicator ((hint (t + 1)).sub (hint t)) (hτ.measurableSet_gt t)
  filter_upwards [hce_sub, hce_ind, hstep t] with ω hsub hind hω
  change P[stoppedProcess X τ (t + 1) | ℱ t] ω ≤ stoppedProcess X τ t ω
  rw [← sub_nonpos]
  change (P[stoppedProcess X τ (t + 1) | ℱ t] - stoppedProcess X τ t) ω ≤ 0
  rw [hsub, hind]
  by_cases hmem : (t : ℕ∞) < τ ω
  · rw [Set.indicator_of_mem (show ω ∈ {ω | (t : ℕ∞) < τ ω} from hmem)]
    exact hω hmem
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | (t : ℕ∞) < τ ω} from hmem)]

/-- Version of `supermartingale_stoppedProcess_of_step_condExp_le` with `minStoppingTime`. -/
theorem supermartingale_minStoppingTime_of_step_condExp_le {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} {τ : Ω → ℕ∞} (hX : StronglyAdapted ℱ X)
    (hint : ∀ t, Integrable (X t) P) (hτ : IsStoppingTime ℱ τ) (hstep : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < τ ω → P[fun ω' ↦ X (t + 1) ω' - X t ω' | ℱ t] ω ≤ 0) :
    Supermartingale (fun t ω ↦ X (minStoppingTime τ t ω) ω) ℱ P :=
  (stoppedProcess_eq_fun_minStoppingTime X τ).symm ▸
    supermartingale_stoppedProcess_of_step_condExp_le hX hint hτ hstep

/-- **Stopped submartingale constructor from conditional step increments**. -/
theorem submartingale_stoppedProcess_of_step_condExp_ge {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} {τ : Ω → ℕ∞} (hX : StronglyAdapted ℱ X)
    (hint : ∀ t, Integrable (X t) P) (hτ : IsStoppingTime ℱ τ) (hstep : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < τ ω → 0 ≤ P[fun ω' ↦ X (t + 1) ω' - X t ω' | ℱ t] ω) :
    Submartingale (stoppedProcess X τ) ℱ P := by
  have hsuper : Supermartingale (stoppedProcess (-X) τ) ℱ P := by
    refine supermartingale_stoppedProcess_of_step_condExp_le hX.neg (fun t ↦ (hint t).neg) hτ
      fun t ↦ ?_
    have hneg_diff : (fun ω' ↦ (-X) (t + 1) ω' - (-X) t ω') =
        -(fun ω' ↦ X (t + 1) ω' - X t ω') := by
      ext ω'
      simp only [Pi.neg_apply]
      ring
    rw [hneg_diff]
    exact (condExp_neg (fun ω' ↦ X (t + 1) ω' - X t ω') (ℱ t) |>.and (hstep t)).mono fun ω
      ⟨hce, hω⟩ hlt ↦ by
      rw [hce]
      simpa only [Pi.neg_apply, neg_nonpos] using hω hlt
  have hsp_neg : -stoppedProcess (-X) τ = stoppedProcess X τ := by
    ext t ω
    simp only [Pi.neg_apply, stoppedProcess, neg_neg]
  exact hsp_neg ▸ hsuper.neg

end StoppedProcessConstructors

/-! ### Hitting-probability bounds -/

section HittingProbability

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private lemma iUnion_stopping_le_and_ge {X : ℕ → Ω → ℝ} {τ : Ω → ℕ∞} {k : ℝ} :
    (⋃ n : ℕ, {ω | τ ω ≤ (n : ℕ∞) ∧ k ≤ stoppedProcess X τ n ω}) =
      {ω | τ ω < ⊤ ∧ k ≤ stoppedValue X τ ω} := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn, hk⟩
    have hlt := hn.trans_lt (ENat.natCast_lt_top n)
    rw [stoppedProcess_eq_minStoppingTime, minStoppingTime_of_le hn] at hk
    exact ⟨hlt, (stoppedValue_eq_apply_toNat X hlt).symm ▸ hk⟩
  · rintro ⟨hlt, hk⟩
    refine ⟨(τ ω).toNat, by rw [ENat.natCast_toNat hlt.ne], ?_⟩
    rw [stoppedProcess_eq_minStoppingTime,
      minStoppingTime_of_le (by rw [ENat.natCast_toNat hlt.ne])]
    exact (stoppedValue_eq_apply_toNat X hlt).symm ▸ hk

private lemma measurableSet_lt_top_and_eq {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    {τ : Ω → ℕ∞} {c : ℝ} (hτ : IsStoppingTime ℱ τ)
    (hS : StronglyAdapted ℱ (stoppedProcess X τ)) :
    MeasurableSet {ω | τ ω < ⊤ ∧ X (τ ω).toNat ω = c} := by
  have heq : {ω | τ ω < ⊤ ∧ X (τ ω).toNat ω = c} =
      ⋃ n : ℕ, ({ω | τ ω = (n : ℕ∞)} ∩ {ω | stoppedProcess X τ n ω = c}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨hlt, hc⟩
      refine ⟨(τ ω).toNat, (ENat.natCast_toNat hlt.ne).symm, ?_⟩
      rw [stoppedProcess_eq_minStoppingTime,
        minStoppingTime_of_le (by rw [ENat.natCast_toNat hlt.ne])]
      exact hc
    · rintro ⟨n, hn, hc⟩
      rw [stoppedProcess_eq_minStoppingTime, minStoppingTime_of_le hn.le] at hc
      exact ⟨hn ▸ ENat.natCast_lt_top n, hc⟩
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦ (ℱ.le n _ (hτ.measurableSet_eq_of_countable n)).inter
    (ℱ.le n _ ((hS n).measurable (measurableSet_singleton c)))

/-- **Unconditional upper-barrier hitting-probability bound** for a stopped supermartingale. -/
theorem measureReal_stoppedValue_ge_le_of_supermartingale {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} {τ : Ω → ℕ∞} {k : ℝ} (hS : Supermartingale
      (stoppedProcess X τ) ℱ P) (hτ : IsStoppingTime ℱ τ) (hk : 0 < k)
    (hnonneg : ∀ n, 0 ≤ᵐ[P] stoppedProcess X τ n) :
    P.real {ω | τ ω < ⊤ ∧ k ≤ stoppedValue X τ ω} ≤ (∫ ω, X 0 ω ∂P) / k := by
  let A : ℕ → Set Ω := fun n ↦ {ω | τ ω ≤ (n : ℕ∞) ∧ k ≤ stoppedProcess X τ n ω}
  have hA_mono : Monotone A := fun m n hmn ω ⟨hm, hkω⟩ ↦ by
    have hn : τ ω ≤ (n : ℕ∞) := hm.trans (by exact_mod_cast hmn)
    rw [stoppedProcess_eq_minStoppingTime, minStoppingTime_of_le hm] at hkω
    exact ⟨hn, by rw [stoppedProcess_eq_minStoppingTime, minStoppingTime_of_le hn]; exact hkω⟩
  have hA_bound : ∀ n, P.real (A n) ≤ (∫ ω, X 0 ω ∂P) / k := fun n ↦ by
    have hAm : MeasurableSet (A n) := (ℱ.le n _ (hτ n)).inter
      (ℱ.le n _ ((hS.stronglyAdapted n).measurable measurableSet_Ici))
    have hk_le : k * P.real (A n) ≤ ∫ ω in A n, stoppedProcess X τ n ω ∂P := by
      have hconst : k * P.real (A n) = ∫ _ in A n, k ∂P := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      exact hconst.trans_le (setIntegral_mono_on (integrable_const k).integrableOn
        (hS.integrable n).integrableOn hAm fun _ hω ↦ hω.2)
    have h_le_all := setIntegral_le_integral (s := A n) (hS.integrable n) (hnonneg n)
    have h_le_zero : ∫ ω, stoppedProcess X τ n ω ∂P ≤ ∫ ω, stoppedProcess X τ 0 ω ∂P := by
      simpa only [setIntegral_univ] using hS.setIntegral_le (Nat.zero_le n) MeasurableSet.univ
    have h0 : stoppedProcess X τ 0 = X 0 := by
      ext ω
      simp only [stoppedProcess_eq_minStoppingTime, minStoppingTime_zero]
    rw [h0] at h_le_zero
    exact (le_div_iff₀ hk).mpr (by linarith)
  rw [← iUnion_stopping_le_and_ge]
  exact le_of_tendsto ((ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
    (tendsto_measure_iUnion_atTop hA_mono)) (Eventually.of_forall hA_bound)

/-- **Lower-barrier hitting-probability bound** for a stopped supermartingale under
`∀ᵐ ω ∂P, τ ω < ⊤`. -/
theorem measureReal_stoppedValue_eq_zero_ge_of_supermartingale {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} {τ : Ω → ℕ∞} {k : ℝ}
    (hS : Supermartingale (stoppedProcess X τ) ℱ P) (hτ : IsStoppingTime ℱ τ) (hk : 0 < k)
    (hnonneg : ∀ n, 0 ≤ᵐ[P] stoppedProcess X τ n)
    (hexit : ∀ᵐ ω ∂P, τ ω < ⊤ → stoppedValue X τ ω = 0 ∨ k ≤ stoppedValue X τ ω)
    (hfin : ∀ᵐ ω ∂P, τ ω < ⊤) :
    1 - (∫ ω, X 0 ω ∂P) / k ≤ P.real {ω | τ ω < ⊤ ∧ stoppedValue X τ ω = 0} := by
  let A₀ : Set Ω := {ω | τ ω < ⊤ ∧ stoppedValue X τ ω = 0}
  let A₁ : Set Ω := {ω | τ ω < ⊤ ∧ k ≤ stoppedValue X τ ω}
  have hcover : ∀ᵐ ω ∂P, ω ∈ A₀ ∪ A₁ :=
    (hfin.and hexit).mono fun ω ⟨hω, hω_ex⟩ ↦ (hω_ex hω).imp (⟨hω, ·⟩) (⟨hω, ·⟩)
  have huniv : (1 : ℝ) ≤ P.real A₀ + P.real A₁ := by
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P A₀,
      measure_ne_top P A₁⟩) ((measure_mono_ae (hcover.mono fun ω hω (_ : ω ∈ Set.univ) ↦
      hω)).trans (measure_union_le A₀ A₁))
    rw [ENNReal.toReal_add (measure_ne_top P A₀) (measure_ne_top P A₁)] at hto
    simpa only [← Measure.real_def, probReal_univ] using hto
  have hA₁ := measureReal_stoppedValue_ge_le_of_supermartingale hS hτ hk hnonneg
  linarith

private lemma ae_stoppedProcess_nonneg_of_le {P : Measure Ω} {X : ℕ → Ω → ℝ} {τ : Ω → ℕ∞}
    (hnonneg : ∀ᵐ ω ∂P, ∀ t : ℕ, (t : ℕ∞) ≤ τ ω → 0 ≤ X t ω) (n : ℕ) :
    0 ≤ᵐ[P] stoppedProcess X τ n :=
  hnonneg.mono fun ω hω ↦ by
    rw [Pi.zero_apply, stoppedProcess_eq_minStoppingTime]
    exact hω _ (coe_minStoppingTime τ n ω ▸ min_le_left _ _)

/-- **Unconditional upper-barrier hitting-probability bound** (step conditional-expectation form).
-/
theorem drift_prob_ge {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    {τ : Ω → ℕ∞} {k : ℝ} (hX : StronglyAdapted ℱ X) (hint : ∀ t, Integrable (X t) P)
    (hτ : IsStoppingTime ℱ τ) (hk : 0 < k) (hnonneg : ∀ᵐ ω ∂P, ∀ t : ℕ, (t : ℕ∞) ≤ τ ω →
      0 ≤ X t ω) (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < τ ω →
      P[fun ω' ↦ X (t + 1) ω' - X t ω' | ℱ t] ω ≤ 0) :
    P.real {ω | τ ω < ⊤ ∧ k ≤ X (τ ω).toNat ω} ≤ (∫ ω, X 0 ω ∂P) / k := by
  have hev : {ω | τ ω < ⊤ ∧ k ≤ X (τ ω).toNat ω} = {ω | τ ω < ⊤ ∧ k ≤ stoppedValue X τ ω} :=
    Set.ext fun ω ↦ and_congr_right fun hlt ↦ by rw [stoppedValue_eq_apply_toNat X hlt]
  rw [hev]
  exact measureReal_stoppedValue_ge_le_of_supermartingale
    (supermartingale_stoppedProcess_of_step_condExp_le hX hint hτ hdrift) hτ hk
    (ae_stoppedProcess_nonneg_of_le hnonneg)

/-- **Lower-barrier hitting-probability bound** under `∀ᵐ ω ∂P, τ ω < ⊤`. -/
theorem drift_prob_zero {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} {τ : Ω → ℕ∞} {k : ℝ} (hX : StronglyAdapted ℱ X)
    (hint : ∀ t, Integrable (X t) P) (hτ : IsStoppingTime ℱ τ) (hk : 0 < k)
    (hnonneg : ∀ᵐ ω ∂P, ∀ t : ℕ, (t : ℕ∞) ≤ τ ω → 0 ≤ X t ω) (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < τ ω → P[fun ω' ↦ X (t + 1) ω' - X t ω' | ℱ t] ω ≤ 0) (hexit : ∀ᵐ ω ∂P,
      τ ω < ⊤ → X (τ ω).toNat ω = 0 ∨ k ≤ X (τ ω).toNat ω) (hfin : ∀ᵐ ω ∂P, τ ω < ⊤) :
    1 - (∫ ω, X 0 ω ∂P) / k ≤ P.real {ω | τ ω < ⊤ ∧ X (τ ω).toNat ω = 0} := by
  have hev : {ω | τ ω < ⊤ ∧ X (τ ω).toNat ω = 0} = {ω | τ ω < ⊤ ∧ stoppedValue X τ ω = 0} :=
    Set.ext fun ω ↦ and_congr_right fun hlt ↦ by rw [stoppedValue_eq_apply_toNat X hlt]
  rw [hev]
  exact measureReal_stoppedValue_eq_zero_ge_of_supermartingale
    (supermartingale_stoppedProcess_of_step_condExp_le hX hint hτ hdrift) hτ hk
    (ae_stoppedProcess_nonneg_of_le hnonneg)
    (hexit.mono fun ω hω hlt ↦ by rw [stoppedValue_eq_apply_toNat X hlt]; exact hω hlt) hfin

/-- Constant-initial-state specialization of `drift_prob_zero`. -/
theorem drift_prob_zero_of_const_init {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} {τ : Ω → ℕ∞} {x0 k : ℝ} (hX : StronglyAdapted ℱ X)
    (hint : ∀ t, Integrable (X t) P) (hτ : IsStoppingTime ℱ τ) (hk : 0 < k)
    (h0 : ∀ᵐ ω ∂P, X 0 ω = x0) (hnonneg : ∀ᵐ ω ∂P, ∀ t : ℕ, (t : ℕ∞) ≤ τ ω → 0 ≤ X t ω)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < τ ω → P[fun ω' ↦ X (t + 1) ω' - X t ω' | ℱ t] ω ≤ 0)
    (hexit : ∀ᵐ ω ∂P, τ ω < ⊤ → X (τ ω).toNat ω = 0 ∨ k ≤ X (τ ω).toNat ω) (hfin : ∀ᵐ ω ∂P,
      τ ω < ⊤) : 1 - x0 / k ≤ P.real {ω | τ ω < ⊤ ∧ X (τ ω).toNat ω = 0} := by
  have hint0 : ∫ ω, X 0 ω ∂P = x0 := by
    rw [integral_congr_ae h0, integral_const, probReal_univ, one_smul]
  exact hint0 ▸ drift_prob_zero hX hint hτ hk hnonneg hdrift hexit hfin

/-- First-exit `hittingAfter` specialization of `drift_prob_ge`. -/
theorem drift_prob_ge_hittingAfter {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} {k : ℝ} (hX : StronglyAdapted ℱ X) (hint : ∀ t, Integrable (X t) P)
    (hk : 0 < k) (hnonneg : ∀ᵐ ω ∂P, ∀ t : ℕ, (t : ℕ∞) ≤ hittingAfter X {x : ℝ | x ≤ 0 ∨ k ≤ x}
      0 ω → 0 ≤ X t ω) (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < hittingAfter X {x : ℝ | x ≤ 0 ∨
      k ≤ x} 0 ω → P[fun ω' ↦ X (t + 1) ω' - X t ω' | ℱ t] ω ≤ 0) :
    let τ : Ω → ℕ∞ := hittingAfter X {x : ℝ | x ≤ 0 ∨ k ≤ x} 0
    P.real {ω | τ ω < ⊤ ∧ k ≤ X (τ ω).toNat ω} ≤ (∫ ω, X 0 ω ∂P) / k :=
  drift_prob_ge hX hint (hX.adapted.isStoppingTime_hittingAfter
    (measurableSet_Iic.union measurableSet_Ici)) hk hnonneg hdrift

/-- First-exit `hittingAfter` specialization of `drift_prob_zero`. -/
theorem drift_prob_zero_hittingAfter {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} {k : ℝ} (hX : StronglyAdapted ℱ X) (hint : ∀ t, Integrable (X t) P)
    (hk : 0 < k) (hnonneg : ∀ᵐ ω ∂P, ∀ t : ℕ, (t : ℕ∞) ≤ hittingAfter X {x : ℝ | x ≤ 0 ∨ k ≤ x}
      0 ω → 0 ≤ X t ω) (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < hittingAfter X {x : ℝ | x ≤ 0 ∨
      k ≤ x} 0 ω → P[fun ω' ↦ X (t + 1) ω' - X t ω' | ℱ t] ω ≤ 0) (hfin : ∀ᵐ ω ∂P,
      (hittingAfter X {x : ℝ | x ≤ 0 ∨ k ≤ x} 0 ω : ℕ∞) < ⊤) :
    let τ : Ω → ℕ∞ := hittingAfter X {x : ℝ | x ≤ 0 ∨ k ≤ x} 0
    1 - (∫ ω, X 0 ω ∂P) / k ≤ P.real {ω | τ ω < ⊤ ∧ X (τ ω).toNat ω = 0} := by
  let τ : Ω → ℕ∞ := hittingAfter X {x : ℝ | x ≤ 0 ∨ k ≤ x} 0
  have hexit : ∀ᵐ ω ∂P, τ ω < ⊤ → X (τ ω).toNat ω = 0 ∨ k ≤ X (τ ω).toNat ω := by
    filter_upwards [hnonneg] with ω hω hlt
    have hmem : X (τ ω).toNat ω ∈ {x : ℝ | x ≤ 0 ∨ k ≤ x} :=
      stoppedValue_eq_apply_toNat X hlt ▸ hittingAfter_mem_set_of_ne_top hlt.ne
    exact hmem.imp (fun h ↦ le_antisymm h (hω _ (ENat.natCast_toNat hlt.ne).le)) id
  exact drift_prob_zero hX hint (hX.adapted.isStoppingTime_hittingAfter
    (measurableSet_Iic.union measurableSet_Ici)) hk hnonneg hdrift hexit hfin

end HittingProbability

/-! ### Shared quadratic-drift submartingale and waiting-time bound infrastructure -/

section QuadraticDriftInfra

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private lemma lintegral_stoppingTime_le_of_min_bound {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ m0} {τ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ) {b : ℕ → ℝ} {B : ℝ}
    (hle : ∀ N, ∫ ω, (minStoppingTime τ N ω : ℝ) ∂P ≤ b N) (htend : Tendsto b atTop (𝓝 B)) :
    ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal B := by
  have hmono : Monotone (fun N ↦ ENNReal.ofReal (∫ ω, (minStoppingTime τ N ω : ℝ) ∂P)) :=
    fun m n hmn ↦ ENNReal.ofReal_le_ofReal (integral_mono (integrable_minStoppingTime hτ m)
      (integrable_minStoppingTime hτ n) fun ω ↦ Nat.cast_le.mpr (minStoppingTime_mono τ ω hmn))
  have htend_lhs : Tendsto (fun N ↦ ENNReal.ofReal (∫ ω, (minStoppingTime τ N ω : ℝ) ∂P))
      atTop (𝓝 (∫⁻ ω, (τ ω : ℝ≥0∞) ∂P)) := by
    rw [lintegral_stoppingTime_eq_iSup hτ]
    exact tendsto_atTop_iSup hmono
  exact le_of_tendsto_of_tendsto htend_lhs ((ENNReal.continuous_ofReal.tendsto B).comp htend)
    (Eventually.of_forall fun N ↦ ENNReal.ofReal_le_ofReal (hle N))

private lemma integrable_sq_minStoppingTime {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} {τ : Ω → ℕ∞} {M : ℝ}
    (hS_adp : StronglyAdapted ℱ (fun t ω ↦ X (minStoppingTime τ t ω) ω))
    (hM : ∀ t : ℕ, ∀ ω, (t : ℕ∞) ≤ τ ω → 0 ≤ X t ω ∧ X t ω ≤ M) (N : ℕ) :
    Integrable (fun ω ↦ X (minStoppingTime τ N ω) ω ^ 2) P :=
  Integrable.of_bound (((hS_adp N).mono (ℱ.le N)).pow 2).aestronglyMeasurable (M ^ 2)
    (Eventually.of_forall fun ω ↦ by
      have hxm := hM _ ω (coe_minStoppingTime τ N ω ▸ min_le_left _ _)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ hxm.1 hxm.2 2)

private lemma tendsto_integral_sq_minStoppingTime {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} {τ : Ω → ℕ∞} {M : ℝ}
    (hS_adp : StronglyAdapted ℱ (fun t ω ↦ X (minStoppingTime τ t ω) ω))
    (hM : ∀ t : ℕ, ∀ ω, (t : ℕ∞) ≤ τ ω → 0 ≤ X t ω ∧ X t ω ≤ M) (hfin : ∀ᵐ ω ∂P, τ ω < ⊤) :
    Tendsto (fun N ↦ ∫ ω, X (minStoppingTime τ N ω) ω ^ 2 ∂P)
      atTop (𝓝 (∫ ω, X (τ ω).toNat ω ^ 2 ∂P)) := by
  have hpt : ∀ᵐ ω ∂P, Tendsto (fun N ↦ X (minStoppingTime τ N ω) ω ^ 2) atTop
      (𝓝 (X (τ ω).toNat ω ^ 2)) := hfin.mono fun ω hω ↦ tendsto_atTop_of_eventually_const
    (i₀ := (τ ω).toNat) fun N hN ↦ by
      rw [minStoppingTime_of_le (by rw [← ENat.natCast_toNat hω.ne]; exact Nat.cast_le.mpr hN)]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ M ^ 2)
    (fun N ↦ (((hS_adp N).mono (ℱ.le N)).pow 2).aestronglyMeasurable) (integrable_const (M ^ 2))
    (fun N ↦ Eventually.of_forall fun ω ↦ ?_) hpt
  have hxm := hM _ ω (coe_minStoppingTime τ N ω ▸ min_le_left _ _)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ hxm.1 hxm.2 2

private lemma quadratic_drift_fin_and_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} {τ : Ω → ℕ∞} {s M c σsq : ℝ}
    (hX : StronglyAdapted ℱ X) (hσ : 0 < σsq) (hc : 0 ≤ c)
    (hM : ∀ t : ℕ, ∀ ω, (t : ℕ∞) ≤ τ ω → 0 ≤ X t ω ∧ X t ω ≤ M) (h0 : ∀ᵐ ω ∂P, X 0 ω = s)
    (hτ : IsStoppingTime ℱ τ) (hsign : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < τ ω →
      0 ≤ (2 * X t ω - c) * P[fun ω' ↦ X (t + 1) ω' - X t ω' | ℱ t] ω)
    (hvar : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < τ ω →
      σsq ≤ P[fun ω' ↦ (X (t + 1) ω' - X t ω') ^ 2 | ℱ t] ω) :
    (∀ᵐ ω ∂P, τ ω < ⊤) ∧
      ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P ≤
        ENNReal.ofReal ((∫ ω, X (τ ω).toNat ω ^ 2 ∂P - (s ^ 2 - c * s)) / σsq) ∧
      0 ≤ (∫ ω, X (τ ω).toNat ω ^ 2 ∂P - (s ^ 2 - c * s)) / σsq := by
  -- Step 1: Adaptedness and integrability of the stopped compensated process `ZS`.
  have hS_adp : StronglyAdapted ℱ (fun t ω ↦ X (minStoppingTime τ t ω) ω) := by
    rw [← stoppedProcess_eq_fun_minStoppingTime]
    exact hX.stoppedProcess_of_discrete hτ
  have hS_bdd := fun N ω ↦ hM _ ω (coe_minStoppingTime τ N ω ▸ min_le_left _ _)
  have hM_nn : 0 ≤ M := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
    exact (hM 0 ω bot_le).1.trans (hM 0 ω bot_le).2
  let Z : ℕ → Ω → ℝ := fun t ω ↦ X t ω ^ 2 - c * X t ω - σsq * (t : ℝ)
  have hZ_adp : StronglyAdapted ℱ Z := fun t ↦
    (((hX t).pow 2).sub ((hX t).const_mul c)).sub stronglyMeasurable_const
  let ZS : ℕ → Ω → ℝ := fun t ω ↦ Z (minStoppingTime τ t ω) ω
  have hZS_adp : StronglyAdapted ℱ ZS := by
    have hZS_eq : ZS = stoppedProcess Z τ := (stoppedProcess_eq_fun_minStoppingTime Z τ).symm
    rw [hZS_eq]
    exact hZ_adp.stoppedProcess_of_discrete hτ
  have hZS_int : ∀ t : ℕ, Integrable (ZS t) P := fun t ↦
    Integrable.of_bound ((hZS_adp t).mono (ℱ.le t)).aestronglyMeasurable
      (M ^ 2 + c * M + σsq * (t : ℝ)) (Eventually.of_forall fun ω ↦ by
        let m := minStoppingTime τ t ω
        have hxm := hM m ω (coe_minStoppingTime τ t ω ▸ min_le_left _ _)
        have h1 : |X m ω ^ 2| ≤ M ^ 2 :=
          (abs_of_nonneg (sq_nonneg (X m ω))).symm ▸ pow_le_pow_left₀ hxm.1 hxm.2 2
        have h2 : |c * X m ω| ≤ c * M :=
          (abs_of_nonneg (mul_nonneg hc hxm.1)).symm ▸ mul_le_mul_of_nonneg_left hxm.2 hc
        have h3 : |σsq * (m : ℝ)| ≤ σsq * (t : ℝ) := (abs_of_nonneg (mul_nonneg hσ.le
          (Nat.cast_nonneg m))).symm ▸ mul_le_mul_of_nonneg_left
          (by exact_mod_cast minStoppingTime_le τ t ω) hσ.le
        dsimp only [ZS, Z]
        rw [Real.norm_eq_abs]
        linarith [abs_sub (X m ω ^ 2 - c * X m ω) (σsq * (m : ℝ)), abs_sub (X m ω ^ 2) (c * X m ω)])
  -- Step 2: `ZS` is a submartingale by decomposing one-step increments on `{t < τ}`.
  have hZS_sub : Submartingale ZS ℱ P := by
    refine submartingale_of_condExp_sub_nonneg_nat hZS_adp hZS_int fun t ↦ ?_
    let E : Set Ω := {ω | (t : ℕ∞) < τ ω}
    have hE : MeasurableSet[ℱ t] E := hτ.measurableSet_gt t
    have hsucc : ∀ ω, ZS (t + 1) ω - ZS t ω =
        E.indicator (fun ω' ↦ Z (t + 1) ω' - Z t ω') ω := fun ω ↦ by
      have hsp := stoppedProcess_succ_sub Z τ t ω
      rwa [stoppedProcess_eq_minStoppingTime, stoppedProcess_eq_minStoppingTime] at hsp
    by_cases hPE : P E = 0
    · have hnotE : ∀ᵐ ω ∂P, ω ∉ E := by
        rw [ae_iff]
        simp only [not_not, Set.ofPred_mem_eq]
        exact hPE
      have hzero : ZS (t + 1) - ZS t =ᵐ[P] 0 :=
        hnotE.mono fun ω hω ↦ by simp [hsucc ω, Set.indicator_of_notMem hω]
      exact (condExp_congr_ae hzero).mono fun ω hω ↦ by
        change 0 ≤ P[ZS (t + 1) - ZS t | ℱ t] ω
        rw [hω, condExp_zero]
        rfl
    · let D : Ω → ℝ := fun ω ↦ X (t + 1) ω - X t ω
      have hD_sq_int : Integrable (fun ω ↦ D ω ^ 2) P := by
        by_contra hnot_int
        have hce0 := condExp_of_not_integrable (m := ℱ t) hnot_int
        have hnotE : ∀ᵐ ω ∂P, ω ∉ E := (hvar t).mono fun ω hω hmem ↦ by
          rw [hce0] at hω
          exact absurd (hω hmem) (not_le_of_gt hσ)
        rw [ae_iff] at hnotE
        simp only [not_not, Set.ofPred_mem_eq] at hnotE
        exact hPE hnotE
      have hD_int : Integrable D P := ((memLp_two_iff_integrable_sq ((((hX (t + 1)).mono
        (ℱ.le (t + 1))).sub ((hX t).mono (ℱ.le t))).aestronglyMeasurable)).mpr
        hD_sq_int).integrable one_le_two
      let a : Ω → ℝ := E.indicator (fun ω ↦ 2 * X t ω - c)
      have ha_sm : StronglyMeasurable[ℱ t] a :=
        (((hX t).const_mul 2).sub stronglyMeasurable_const).indicator hE
      have ha_bdd : ∀ᵐ ω ∂P, ‖a ω‖ ≤ 2 * M + c := Eventually.of_forall fun ω ↦ by
        dsimp only [a]
        by_cases hmem : ω ∈ E
        · have hxm := hM t ω (le_of_lt hmem)
          rw [Set.indicator_of_mem hmem, Real.norm_eq_abs]
          have h1 : |2 * X t ω| ≤ 2 * M := by
            rw [abs_of_nonneg (by linarith [hxm.1])]
            linarith [hxm.2]
          exact (abs_sub (2 * X t ω) c).trans (add_le_add h1 (le_of_eq (abs_of_nonneg hc)))
        · rw [Set.indicator_of_notMem hmem, norm_zero]
          linarith
      have haD_int := hD_int.bdd_mul ((ha_sm.mono (ℱ.le t)).aestronglyMeasurable) ha_bdd
      have hsplit : ZS (t + 1) - ZS t =
          (fun ω ↦ a ω * D ω) + E.indicator (fun ω ↦ D ω ^ 2) - E.indicator (fun _ ↦ σsq) := by
        ext ω
        simp only [Pi.sub_apply, Pi.add_apply, hsucc ω]
        by_cases hmem : ω ∈ E
        · simp only [Set.indicator_of_mem hmem, Z, a, D]
          push_cast
          ring
        · simp [a, Set.indicator_of_notMem hmem]
      have h5 : P[E.indicator (fun _ ↦ σsq) | ℱ t] =ᵐ[P] E.indicator (fun _ ↦ σsq) :=
        (condExp_indicator (integrable_const σsq) hE).trans (by rw [condExp_const (ℱ.le t) σsq])
      filter_upwards [condExp_sub (haD_int.add (hD_sq_int.indicator (ℱ.le t _ hE)))
        ((integrable_const σsq).indicator (ℱ.le t _ hE)) (ℱ t),
        condExp_add haD_int (hD_sq_int.indicator (ℱ.le t _ hE)) (ℱ t),
        condExp_stronglyMeasurable_mul_of_bound (ℱ.le t) ha_sm hD_int (2 * M + c) ha_bdd,
        condExp_indicator hD_sq_int hE, h5, hsign t, hvar t] with ω hω1 hω2 hω3 hω4 hω5 hsg hvr
      change 0 ≤ P[ZS (t + 1) - ZS t | ℱ t] ω
      rw [hsplit]
      change 0 ≤ P[((fun ω ↦ a ω * D ω) + E.indicator fun ω ↦ D ω ^ 2) -
        E.indicator (fun _ ↦ σsq) | ℱ t] ω
      rw [hω1]
      change 0 ≤ P[(fun ω ↦ a ω * D ω) + E.indicator fun ω ↦ D ω ^ 2 | ℱ t] ω -
        P[E.indicator (fun _ ↦ σsq) | ℱ t] ω
      rw [hω2, hω5]
      change 0 ≤ P[fun ω ↦ a ω * D ω | ℱ t] ω + P[E.indicator fun ω ↦ D ω ^ 2 | ℱ t] ω -
        E.indicator (fun _ ↦ σsq) ω
      have hω3' : P[fun ω ↦ a ω * D ω | ℱ t] ω = a ω * P[D | ℱ t] ω := hω3
      rw [hω3', hω4]
      by_cases hmem : ω ∈ E
      · have hsg' := hsg hmem
        have hvr' := hvr hmem
        simp only [a, Set.indicator_of_mem hmem] at *
        linarith
      · simp [a, Set.indicator_of_notMem hmem]
  -- Step 3: Apply finite-horizon optional stopping to derive the `minStoppingTime` bound.
  have hS_int : ∀ N, Integrable (fun ω ↦ X (minStoppingTime τ N ω) ω) P := fun N ↦
    Integrable.of_bound ((hS_adp N).mono (ℱ.le N)).aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ (Real.norm_of_nonneg (hS_bdd N ω).1).symm ▸ (hS_bdd N ω).2)
  have hS_sq_int := integrable_sq_minStoppingTime (P := P) hS_adp hM
  have hstep_ineq : ∀ N : ℕ, ∫ ω, (minStoppingTime τ N ω : ℝ) ∂P ≤
      ((∫ ω, X (minStoppingTime τ N ω) ω ^ 2 ∂P) - (s ^ 2 - c * s)) / σsq := fun N ↦ by
    have host := hZS_sub.setIntegral_le (Nat.zero_le N) MeasurableSet.univ
    simp only [setIntegral_univ] at host
    have hZS0 : ∫ ω, ZS 0 ω ∂P = s ^ 2 - c * s := by
      have hcongr : ZS 0 =ᵐ[P] fun _ ↦ s ^ 2 - c * s :=
        h0.mono fun ω hω ↦ by simp [ZS, Z, minStoppingTime_zero, hω]
      rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
    have hint1 : Integrable (fun ω ↦ X (minStoppingTime τ N ω) ω ^ 2 -
        c * X (minStoppingTime τ N ω) ω) P := (hS_sq_int N).sub ((hS_int N).const_mul c)
    have hZSN : ∫ ω, ZS N ω ∂P = ∫ ω, X (minStoppingTime τ N ω) ω ^ 2 ∂P -
        c * ∫ ω, X (minStoppingTime τ N ω) ω ∂P - σsq * ∫ ω, (minStoppingTime τ N ω : ℝ) ∂P := by
      change ∫ ω, (X (minStoppingTime τ N ω) ω ^ 2 - c * X (minStoppingTime τ N ω) ω -
        σsq * (minStoppingTime τ N ω : ℝ)) ∂P = _
      rw [integral_sub hint1 ((integrable_minStoppingTime hτ N).const_mul σsq),
        integral_sub (hS_sq_int N) ((hS_int N).const_mul c), integral_const_mul, integral_const_mul]
    have hcnn : 0 ≤ c * ∫ ω, X (minStoppingTime τ N ω) ω ∂P :=
      mul_nonneg hc (integral_nonneg fun ω ↦ (hS_bdd N ω).1)
    rw [hZS0, hZSN] at host
    rw [le_div_iff₀ hσ]
    linarith
  -- Step 4: Deduce `τ < ⊤` a.e. from the uniform `M^2` bound and pass to the dominated limit.
  have hrough : ∀ N : ℕ, ∫ ω, (minStoppingTime τ N ω : ℝ) ∂P ≤ (M ^ 2 - (s ^ 2 - c * s)) / σsq :=
    fun N ↦ (hstep_ineq N).trans (div_le_div_of_nonneg_right (by
      have hsq : ∫ ω, X (minStoppingTime τ N ω) ω ^ 2 ∂P ≤ M ^ 2 :=
        (integral_mono (hS_sq_int N) (integrable_const _) fun ω ↦ pow_le_pow_left₀
          (hS_bdd N ω).1 (hS_bdd N ω).2 2).trans_eq
          (by rw [integral_const, probReal_univ, one_smul])
      linarith) hσ.le)
  have hfin : ∀ᵐ ω ∂P, τ ω < ⊤ := (ae_lt_top (measurable_toENNReal_stoppingTime hτ)
    ((lintegral_stoppingTime_le_of_min_bound hτ hrough tendsto_const_nhds).trans_lt
      ENNReal.ofReal_lt_top).ne).mono fun _ hω ↦ ENat.toENNReal_lt_top.mp hω
  have htend_rhs := ((tendsto_integral_sq_minStoppingTime hS_adp hM hfin).sub
    (tendsto_const_nhds (x := s ^ 2 - c * s))).div_const σsq
  exact ⟨hfin, lintegral_stoppingTime_le_of_min_bound hτ hstep_ineq htend_rhs,
    ge_of_tendsto htend_rhs (Eventually.of_forall fun N ↦
      (integral_nonneg fun _ ↦ Nat.cast_nonneg _).trans (hstep_ineq N))⟩

end QuadraticDriftInfra

/-! ### Two-barrier and one-barrier quadratic drift waiting-time bounds -/

section DriftWaitingBounds

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- **Two-barrier quadratic-drift waiting-time bound** (Lebesgue integral form). -/
theorem drift_walk_lintegral_le {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} {τ : Ω → ℕ∞} {s σsq : ℝ} (hX : StronglyAdapted ℱ X) (hs : 0 < s)
    (hσ : 0 < σsq) (hbdd : ∀ t ω, 0 ≤ X t ω ∧ X t ω ≤ 2 * s) (h0 : ∀ᵐ ω ∂P, X 0 ω = s)
    (hτ : IsStoppingTime ℱ τ) (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < τ ω → P[fun ω' ↦
      X (t + 1) ω' - X t ω' | ℱ t] ω ≤ 0) (hvar : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < τ ω →
      σsq ≤ P[fun ω' ↦ (X (t + 1) ω' - X t ω') ^ 2 | ℱ t] ω) (hexit : ∀ᵐ ω ∂P, τ ω < ⊤ →
      X (τ ω).toNat ω = 0 ∨ X (τ ω).toNat ω = 2 * s) :
    ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal (5 * s ^ 2 / σsq) := by
  -- Step 1: Apply the quadratic-drift bound with `M = 2 * s` and `c = 4 * s`.
  have hsign : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < τ ω → 0 ≤ (2 * X t ω - 4 * s) * P[fun ω' ↦
      X (t + 1) ω' - X t ω' | ℱ t] ω := fun t ↦ (hdrift t).mono fun ω hω hlt ↦
    mul_nonneg_of_nonpos_of_nonpos (by linarith [(hbdd t ω).2]) (hω hlt)
  obtain ⟨hfin, hlin, _⟩ := quadratic_drift_fin_and_bound hX hσ (by linarith)
    (fun t ω _ ↦ hbdd t ω) h0 hτ hsign hvar
  -- Step 2: Bound `P.real {X_τ = 2 * s} ≤ 1 / 2` via `drift_prob_zero_of_const_init`.
  have hintX : ∀ t, Integrable (X t) P := fun t ↦
    Integrable.of_bound ((hX t).mono (ℱ.le t)).aestronglyMeasurable (2 * s)
      (Eventually.of_forall fun ω ↦ (Real.norm_of_nonneg (hbdd t ω).1).symm ▸ (hbdd t ω).2)
  have hprob0 : (1 / 2 : ℝ) ≤ P.real {ω | τ ω < ⊤ ∧ X (τ ω).toNat ω = 0} := by
    have hdp := drift_prob_zero_of_const_init hX hintX hτ (by linarith) h0 (Eventually.of_forall fun
      ω t _ ↦ (hbdd t ω).1) hdrift (hexit.mono fun ω hω hlt ↦ (hω hlt).imp id fun h ↦ h.ge) hfin
    have hhalf : 1 - s / (2 * s) = 1 / 2 := by
      field_simp [hs.ne']
      ring
    rwa [hhalf] at hdp
  let A₀ : Set Ω := {ω | τ ω < ⊤ ∧ X (τ ω).toNat ω = 0}
  let A₁ : Set Ω := {ω | τ ω < ⊤ ∧ X (τ ω).toNat ω = 2 * s}
  have hA₁_meas : MeasurableSet A₁ := measurableSet_lt_top_and_eq hτ
    (hX.stoppedProcess_of_discrete hτ)
  have hdisj : Disjoint A₀ A₁ := Set.disjoint_left.mpr fun ω h0ω h1ω ↦ by
    have : (0 : ℝ) = 2 * s := h0ω.2.symm.trans h1ω.2
    linarith
  have hprob1 : P.real A₁ ≤ 1 / 2 := by
    have hsum : P.real A₀ + P.real A₁ = P.real (A₀ ∪ A₁) := by
      simp only [Measure.real, measure_union hdisj hA₁_meas,
        ENNReal.toReal_add (measure_ne_top P A₀) (measure_ne_top P A₁)]
    have hle1 : P.real (A₀ ∪ A₁) ≤ 1 := by
      simpa only [probReal_univ] using
        measureReal_mono (Set.subset_univ (A₀ ∪ A₁)) (measure_ne_top P _)
    linarith
  -- Step 3: Conclude `E[X_τ^2] ≤ 2 * s^2` and substitute into the waiting-time bound.
  have hsq_tau_ae : (fun ω ↦ X (τ ω).toNat ω ^ 2) =ᵐ[P] A₁.indicator (fun _ ↦ 4 * s ^ 2) :=
    (hfin.and hexit).mono fun ω ⟨hω, hωex⟩ ↦ by
      dsimp only
      rcases hωex hω with h0ω | h2sω
      · rw [Set.indicator_of_notMem (fun hmem ↦ by linarith [hmem.2]), h0ω]
        ring
      · rw [Set.indicator_of_mem (show ω ∈ A₁ from ⟨hω, h2sω⟩), h2sω]
        ring
  have hsq_tau_le : ∫ ω, X (τ ω).toNat ω ^ 2 ∂P ≤ 2 * s ^ 2 := by
    rw [integral_congr_ae hsq_tau_ae, integral_indicator hA₁_meas, setIntegral_const, smul_eq_mul]
    nlinarith [sq_nonneg s]
  exact hlin.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by linarith) hσ.le))

/-- **Almost-sure finiteness** for two-barrier quadratic-drift stopping times. -/
theorem drift_walk_ae_lt_top {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} {τ : Ω → ℕ∞} {s σsq : ℝ} (hX : StronglyAdapted ℱ X) (hs : 0 < s)
    (hσ : 0 < σsq) (hbdd : ∀ t ω, 0 ≤ X t ω ∧ X t ω ≤ 2 * s) (h0 : ∀ᵐ ω ∂P, X 0 ω = s)
    (hτ : IsStoppingTime ℱ τ) (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < τ ω → P[fun ω' ↦
      X (t + 1) ω' - X t ω' | ℱ t] ω ≤ 0) (hvar : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < τ ω →
      σsq ≤ P[fun ω' ↦ (X (t + 1) ω' - X t ω') ^ 2 | ℱ t] ω) (hexit : ∀ᵐ ω ∂P, τ ω < ⊤ →
      X (τ ω).toNat ω = 0 ∨ X (τ ω).toNat ω = 2 * s) : ∀ᵐ ω ∂P, τ ω < ⊤ :=
  (ae_lt_top (measurable_toENNReal_stoppingTime hτ) ((drift_walk_lintegral_le hX hs hσ hbdd h0 hτ
    hdrift hvar hexit).trans_lt ENNReal.ofReal_lt_top).ne).mono fun _ h ↦ ENat.toENNReal_lt_top.mp h

/-- **Two-barrier quadratic-drift waiting-time bound** (real expectation form). -/
theorem drift_walk_le {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} {τ : Ω → ℕ∞} {s σsq : ℝ} (hX : StronglyAdapted ℱ X) (hs : 0 < s)
    (hσ : 0 < σsq) (hbdd : ∀ t ω, 0 ≤ X t ω ∧ X t ω ≤ 2 * s) (h0 : ∀ᵐ ω ∂P, X 0 ω = s)
    (hτ : IsStoppingTime ℱ τ) (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < τ ω → P[fun ω' ↦
      X (t + 1) ω' - X t ω' | ℱ t] ω ≤ 0) (hvar : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < τ ω →
      σsq ≤ P[fun ω' ↦ (X (t + 1) ω' - X t ω') ^ 2 | ℱ t] ω) (hexit : ∀ᵐ ω ∂P, τ ω < ⊤ →
      X (τ ω).toNat ω = 0 ∨ X (τ ω).toNat ω = 2 * s) :
    (∫⁻ ω, (τ ω : ℝ≥0∞) ∂P).toReal ≤ 5 * s ^ 2 / σsq := by
  simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 5 * s ^ 2 / σsq)] using ENNReal.toReal_mono
    ENNReal.ofReal_ne_top (drift_walk_lintegral_le hX hs hσ hbdd h0 hτ hdrift hvar hexit)

private lemma drift_walk_two_aux {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} {τ : Ω → ℕ∞} {s M σsq : ℝ} (hX : StronglyAdapted ℱ X) (hσ : 0 < σsq)
    (hM : ∀ t : ℕ, ∀ ω, (t : ℕ∞) ≤ τ ω → 0 ≤ X t ω ∧ X t ω ≤ M) (h0 : ∀ᵐ ω ∂P, X 0 ω = s)
    (hτ : IsStoppingTime ℱ τ) (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < τ ω → 0 ≤ P[fun ω' ↦
      X (t + 1) ω' - X t ω' | ℱ t] ω) (hvar : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < τ ω →
      σsq ≤ P[fun ω' ↦ (X (t + 1) ω' - X t ω') ^ 2 | ℱ t] ω) : (∀ᵐ ω ∂P, τ ω < ⊤) ∧
      ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal (((∫ ω, X (τ ω).toNat ω ^ 2 ∂P) - s ^ 2) / σsq) ∧
      0 ≤ ((∫ ω, X (τ ω).toNat ω ^ 2 ∂P) - s ^ 2) / σsq := by
  have hsign : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < τ ω → 0 ≤ (2 * X t ω - 0) * P[fun ω' ↦
      X (t + 1) ω' - X t ω' | ℱ t] ω := fun t ↦ (hdrift t).mono fun ω hω hlt ↦ by
    rw [sub_zero]
    exact mul_nonneg (by linarith [(hM t ω hlt.le).1]) (hω hlt)
  simpa using quadratic_drift_fin_and_bound hX hσ le_rfl hM h0 hτ hsign hvar

/-- **One-barrier quadratic-drift waiting-time bound** (Lebesgue integral form). -/
theorem drift_walk_two_lintegral_le {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} {τ : Ω → ℕ∞} {s M σsq : ℝ} (hX : StronglyAdapted ℱ X) (hσ : 0 < σsq)
    (hM : ∀ t : ℕ, ∀ ω, (t : ℕ∞) ≤ τ ω → 0 ≤ X t ω ∧ X t ω ≤ M) (h0 : ∀ᵐ ω ∂P, X 0 ω = s)
    (hτ : IsStoppingTime ℱ τ) (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < τ ω → 0 ≤ P[fun ω' ↦
      X (t + 1) ω' - X t ω' | ℱ t] ω) (hvar : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < τ ω →
      σsq ≤ P[fun ω' ↦ (X (t + 1) ω' - X t ω') ^ 2 | ℱ t] ω) :
    ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal (((∫ ω, X (τ ω).toNat ω ^ 2 ∂P) - s ^ 2) / σsq) :=
  (drift_walk_two_aux hX hσ hM h0 hτ hdrift hvar).2.1

/-- **Almost-sure finiteness** for one-barrier quadratic-drift stopping times. -/
theorem drift_walk_two_ae_lt_top {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} {τ : Ω → ℕ∞} {s M σsq : ℝ} (hX : StronglyAdapted ℱ X) (hσ : 0 < σsq)
    (hM : ∀ t : ℕ, ∀ ω, (t : ℕ∞) ≤ τ ω → 0 ≤ X t ω ∧ X t ω ≤ M) (h0 : ∀ᵐ ω ∂P, X 0 ω = s)
    (hτ : IsStoppingTime ℱ τ) (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < τ ω → 0 ≤ P[fun ω' ↦
      X (t + 1) ω' - X t ω' | ℱ t] ω) (hvar : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < τ ω →
      σsq ≤ P[fun ω' ↦ (X (t + 1) ω' - X t ω') ^ 2 | ℱ t] ω) : ∀ᵐ ω ∂P, τ ω < ⊤ :=
  (drift_walk_two_aux hX hσ hM h0 hτ hdrift hvar).1

/-- **One-barrier quadratic-drift waiting-time bound** (real expectation form). -/
theorem drift_walk_two_le {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} {τ : Ω → ℕ∞} {s M σsq : ℝ} (hX : StronglyAdapted ℱ X) (hσ : 0 < σsq)
    (hM : ∀ t : ℕ, ∀ ω, (t : ℕ∞) ≤ τ ω → 0 ≤ X t ω ∧ X t ω ≤ M) (h0 : ∀ᵐ ω ∂P, X 0 ω = s)
    (hτ : IsStoppingTime ℱ τ) (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < τ ω → 0 ≤ P[fun ω' ↦
      X (t + 1) ω' - X t ω' | ℱ t] ω) (hvar : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < τ ω →
      σsq ≤ P[fun ω' ↦ (X (t + 1) ω' - X t ω') ^ 2 | ℱ t] ω) :
    (∫⁻ ω, (τ ω : ℝ≥0∞) ∂P).toReal ≤ ((∫ ω, X (τ ω).toNat ω ^ 2 ∂P) - s ^ 2) / σsq := by
  obtain ⟨_, hlin, hrhs⟩ := drift_walk_two_aux hX hσ hM h0 hτ hdrift hvar
  simpa [ENNReal.toReal_ofReal hrhs] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin

end DriftWaitingBounds

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def fairCoin : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private instance instIsProbabilityMeasureFairCoin : IsProbabilityMeasure fairCoin := by
  dsimp only [fairCoin]
  infer_instance

private noncomputable def fourMeasure : Measure ℕ :=
  (1 / 4 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)

private instance instIsProbabilityMeasureFourMeasure : IsProbabilityMeasure fourMeasure := by
  constructor
  simp only [fourMeasure, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma integrable_fourMeasure (f : ℕ → ℝ) : Integrable f fourMeasure := by
  dsimp only [fourMeasure]
  exact (((((integrable_dirac (a := 0) (by simp)).add_measure (integrable_dirac (a := 1)
    (by simp))).add_measure (integrable_dirac (a := 2) (by simp))).add_measure
    (integrable_dirac (a := 3) (by simp))).smul_measure (by norm_num))

private lemma integral_fourMeasure (f : ℕ → ℝ) :
    ∫ k, f k ∂fourMeasure = (f 0 + f 1 + f 2 + f 3) / 4 := by
  dsimp only [fourMeasure]
  have hi01 := (integrable_dirac (a := 0) (f := f) (by simp)).add_measure
    (integrable_dirac (a := 1) (by simp))
  rw [integral_smul_measure,
    integral_add_measure (hi01.add_measure (integrable_dirac (a := 2) (by simp)))
      (integrable_dirac (a := 3) (by simp)),
    integral_add_measure hi01 (integrable_dirac (a := 2) (by simp)),
    integral_add_measure (integrable_dirac (a := 0) (by simp))
      (integrable_dirac (a := 1) (by simp)),
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private def walkFiltration : Filtration ℕ (inferInstance : MeasurableSpace ℕ) where
  seq | 0 => ⊥ | 1 => MeasurableSpace.comap (fun k : ℕ ↦ min k 2) inferInstance | _ + 2 => ⊤
  mono' i j hij := by
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
      first | rfl | exact bot_le | exact le_top | omega
  le' i := by
    rcases i with _ | _ | i <;>
      first | exact bot_le | exact Measurable.of_discrete.comap_le | exact le_top

private def fairWalk : ℕ → ℕ → ℝ
  | 0, _ => 2 | 1, 0 => 0 | 1, 1 => 4 | 1, _ => 2
  | _ + 2, 0 => 0 | _ + 2, 1 => 4 | _ + 2, 2 => 0 | _ + 2, _ => 4

private noncomputable def fairWalkTime : ℕ → ℕ∞ := hittingAfter fairWalk {x : ℝ | x ≤ 0 ∨ 4 ≤ x} 0

private lemma fairWalkTime_eval (k : ℕ) (hk : k < 4) :
    fairWalkTime k = if k < 2 then (1 : ℕ∞) else (2 : ℕ∞) := by
  have hle : fairWalkTime k ≤ if k < 2 then (1 : ℕ∞) else (2 : ℕ∞) := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      exact hittingAfter_le_of_mem (by decide)
        (by simp only [Set.mem_ofPred_eq, fairWalk]; norm_num)
  have hlt : fairWalkTime k < ⊤ := hle.trans_lt (by split_ifs <;> decide)
  have hmem : fairWalk (fairWalkTime k).toNat k ∈ {x : ℝ | x ≤ 0 ∨ 4 ≤ x} :=
    stoppedValue_eq_apply_toNat fairWalk hlt ▸ hittingAfter_mem_set_of_ne_top hlt.ne
  cases hτ : fairWalkTime k using ENat.recTopCoe with
  | top => simp [hτ] at hlt
  | coe m =>
    have hm_le : m ≤ if k < 2 then 1 else 2 := by
      by_cases hk2 : k < 2 <;> simp only [hτ, hk2, ↓reduceIte] at hle ⊢ <;> exact_mod_cast hle
    have hm_set : fairWalk m k ∈ {x : ℝ | x ≤ 0 ∨ 4 ≤ x} := by simpa [hτ] using hmem
    rcases (by split_ifs at hm_le <;> omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · simp only [fairWalk, Set.mem_ofPred_eq] at hm_set
      norm_num at hm_set
    · by_cases hk2 : k < 2
      · simp [hk2]
      · rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl <;>
          · simp only [fairWalk, Set.mem_ofPred_eq] at hm_set
            norm_num at hm_set
    · by_cases hk2 : k < 2 <;> simp [hk2] at hm_le ⊢

private lemma fairWalk_stronglyAdapted : StronglyAdapted walkFiltration fairWalk := fun i ↦ by
  rcases i with _ | _ | i
  · exact stronglyMeasurable_const
  · let f : ℕ → ℝ | 0 => 0 | 1 => 4 | _ => 2
    have h1 : fairWalk 1 = f ∘ (fun k : ℕ ↦ min k 2) := by
      ext k
      rcases k with _ | _ | k <;> simp [fairWalk, f]
    rw [h1]
    exact (show Measurable f from fun _ _ ↦ by trivial).stronglyMeasurable.comp_measurable
      (Measurable.of_comap_le le_rfl)
  · exact (show Measurable (fairWalk (i + 2)) from fun _ _ ↦ by trivial).stronglyMeasurable

private lemma condExp_walkFiltration_one (g : ℕ → ℝ) :
    fourMeasure[g | walkFiltration 1] =ᵐ[fourMeasure]
      fun k : ℕ ↦ if 2 ≤ k then (g 2 + g 3) / 2 else g k := by
  let q : ℕ → ℕ := fun k ↦ min k 2
  let h : ℕ → ℝ | 0 => g 0 | 1 => g 1 | _ => (g 2 + g 3) / 2
  let G : ℕ → ℝ := h ∘ q
  have hG_meas : StronglyMeasurable[walkFiltration 1] G := (show Measurable h from fun _ _ ↦ by
    trivial).stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  have h_ae : G =ᵐ[fourMeasure] fourMeasure[g | walkFiltration 1] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (walkFiltration.le 1) (integrable_fourMeasure g)
      (fun _ _ _ ↦ (integrable_fourMeasure G).integrableOn) (fun s hs _ ↦ ?_)
      hG_meas.aestronglyMeasurable
    rcases hs with ⟨t, _, rfl⟩
    rw [← integral_indicator (by trivial : MeasurableSet (q ⁻¹' t)),
      ← integral_indicator (by trivial : MeasurableSet (q ⁻¹' t)),
      integral_fourMeasure, integral_fourMeasure]
    by_cases ht0 : 0 ∈ t <;> by_cases ht1 : 1 ∈ t <;> by_cases ht2 : 2 ∈ t <;> simp only [q, h,
      Set.indicator, Set.mem_preimage, G, Function.comp_apply, show min (0 : ℕ) 2 = 0 from rfl,
      show min (1 : ℕ) 2 = 1 from rfl, show min (2 : ℕ) 2 = 2 from rfl,
      show min (3 : ℕ) 2 = 2 from rfl, ht0, ht1, ht2, ↓reduceIte] <;> ring
  exact h_ae.symm.trans (Eventually.of_forall fun k ↦ by rcases k with _ | _ | k <;> simp [G, q, h])

/- Non-vacuity witness for `drift_prob_zero`, `drift_walk_le`, and `drift_walk_two_le` on `ℕ`
with `fourMeasure`, `s = 2 > 0`, `σsq = 2 > 0`, and non-constant `fairWalkTime ∈ {1, 2}`. -/
example :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (τ : Ω → ℕ∞) (s σsq : ℝ),
      0 < s ∧ 0 < σsq ∧ (∃ ω₁ ω₂, τ ω₁ ≠ τ ω₂) ∧
      StronglyAdapted ℱ X ∧ IsStoppingTime ℱ τ ∧
      (∀ t ω, 0 ≤ X t ω ∧ X t ω ≤ 2 * s) ∧ (∀ᵐ ω ∂P, X 0 ω = s) ∧
      (∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < τ ω →
        P[fun ω' ↦ X (t + 1) ω' - X t ω' | ℱ t] ω = 0 ∧
        σsq ≤ P[fun ω' ↦ (X (t + 1) ω' - X t ω') ^ 2 | ℱ t] ω) ∧
      (∀ᵐ ω ∂P, τ ω < ⊤ → X (τ ω).toNat ω = 0 ∨ X (τ ω).toNat ω = 2 * s) ∧
      (∀ᵐ ω ∂P, τ ω < ⊤) ∧
      1 - (∫ ω, X 0 ω ∂P) / (2 * s) ≤ P.real {ω | τ ω < ⊤ ∧ X (τ ω).toNat ω = 0} ∧
      (∫⁻ ω, (τ ω : ℝ≥0∞) ∂P).toReal ≤ 5 * s ^ 2 / σsq ∧
      (∫⁻ ω, (τ ω : ℝ≥0∞) ∂P).toReal ≤ ((∫ ω, X (τ ω).toNat ω ^ 2 ∂P) - s ^ 2) / σsq := by
  -- Step 1: Verify stopping-time, boundedness, and support hypotheses on `fourMeasure`.
  have hτ : IsStoppingTime walkFiltration fairWalkTime :=
    fairWalk_stronglyAdapted.adapted.isStoppingTime_hittingAfter
      (measurableSet_Iic.union measurableSet_Ici)
  have hbdd : ∀ t k, 0 ≤ fairWalk t k ∧ fairWalk t k ≤ 2 * (2 : ℝ) := fun t k ↦ by
    rcases t with _ | _ | t <;> rcases k with _ | _ | _ | _ <;>
      simp only [fairWalk] <;> norm_num
  have h0 : ∀ᵐ k ∂fourMeasure, fairWalk 0 k = (2 : ℝ) := Eventually.of_forall fun _ ↦ rfl
  have hlt4 : ∀ᵐ k ∂fourMeasure, k < 4 := by
    have hdir : ∀ i < 4, Measure.dirac i {k : ℕ | ¬ k < 4} = 0 := fun i hi ↦ by
      rw [Measure.dirac_apply' _ (by trivial)]
      simp [hi]
    rw [ae_iff]
    simp only [fourMeasure, smul_apply, add_apply, hdir 0 (by omega),
      hdir 1 (by omega), hdir 2 (by omega), hdir 3 (by omega), add_zero, smul_zero]
  -- Step 2: Check zero conditional drift and variance `≥ 2` prior to `fairWalkTime`.
  have hcond : ∀ t : ℕ, ∀ᵐ k ∂fourMeasure, (t : ℕ∞) < fairWalkTime k →
      fourMeasure[fun k' ↦ fairWalk (t + 1) k' - fairWalk t k' | walkFiltration t] k = 0 ∧
      (2 : ℝ) ≤ fourMeasure[fun k' ↦ (fairWalk (t + 1) k' - fairWalk t k') ^ 2 |
        walkFiltration t] k := fun t ↦ by
    rcases t with _ | _ | t
    · change ∀ᵐ k ∂fourMeasure, (0 : ℕ∞) < fairWalkTime k →
        fourMeasure[fun k' ↦ fairWalk 1 k' - fairWalk 0 k' | ⊥] k = 0 ∧
        (2 : ℝ) ≤ fourMeasure[fun k' ↦ (fairWalk 1 k' - fairWalk 0 k') ^ 2 | ⊥] k
      rw [condExp_bot, condExp_bot]
      exact Eventually.of_forall fun _ _ ↦ by
        rw [integral_fourMeasure, integral_fourMeasure]
        simp only [fairWalk]
        norm_num
    · filter_upwards [condExp_walkFiltration_one (fun k' ↦ fairWalk 2 k' - fairWalk 1 k'),
        condExp_walkFiltration_one (fun k' ↦ (fairWalk 2 k' - fairWalk 1 k') ^ 2), hlt4]
        with k hce1 hce2 hk4 hlt
      rw [fairWalkTime_eval k hk4] at hlt
      have hk2 : 2 ≤ k := by
        by_contra hlt2
        simp [show k < 2 by omega] at hlt
      rw [hce1, hce2]
      simp only [hk2, ↓reduceIte, fairWalk]
      norm_num
    · filter_upwards [hlt4] with k hk4 hlt
      rw [fairWalkTime_eval k hk4] at hlt
      have hlt2 : ((t + 2 : ℕ) : ℕ∞) < 2 := by
        by_cases hk2 : k < 2 <;> simp only [hk2, ↓reduceIte] at hlt
        exacts [hlt.trans (by decide), hlt]
      exact absurd (by exact_mod_cast hlt2 : t + 2 < 2) (by omega)
  -- Step 3: Verify exit values, finiteness, non-constancy, and invoke the three theorems.
  have hexit : ∀ᵐ k ∂fourMeasure, fairWalkTime k < ⊤ → fairWalk (fairWalkTime k).toNat k = 0 ∨
      fairWalk (fairWalkTime k).toNat k = 2 * (2 : ℝ) := hlt4.mono fun k hk4 _ ↦ by
    rw [fairWalkTime_eval k hk4]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · left
      rfl
    · right
      norm_num [fairWalk]
    · left
      rfl
    · right
      norm_num [fairWalk]
  have hfin : ∀ᵐ k ∂fourMeasure, fairWalkTime k < ⊤ :=
    hlt4.mono fun k hk4 ↦ by rw [fairWalkTime_eval k hk4]; split_ifs <;> decide
  have h02 : fairWalkTime 0 ≠ fairWalkTime 2 := by
    rw [fairWalkTime_eval 0 (by omega), fairWalkTime_eval 2 (by omega)]
    simp
  exact ⟨ℕ, inferInstance, fourMeasure, inferInstance, walkFiltration, fairWalk, fairWalkTime, 2, 2,
    by norm_num, by norm_num, ⟨0, 2, h02⟩, fairWalk_stronglyAdapted, hτ, hbdd, h0, hcond, hexit,
    hfin,
    drift_prob_zero fairWalk_stronglyAdapted (fun _ ↦ integrable_fourMeasure _) hτ (by norm_num)
      (Eventually.of_forall fun k t _ ↦ (hbdd t k).1) (fun t ↦ (hcond t).mono fun _ h hlt ↦
        (h hlt).1.le) (hexit.mono fun k hk hlt ↦ (hk hlt).imp id fun h ↦ h.ge) hfin,
    drift_walk_le fairWalk_stronglyAdapted (by norm_num) (by norm_num) hbdd h0 hτ (fun t ↦
      (hcond t).mono fun _ h hlt ↦ (h hlt).1.le) (fun t ↦ (hcond t).mono fun _ h hlt ↦ (h hlt).2)
      hexit,
    drift_walk_two_le fairWalk_stronglyAdapted (by norm_num) (fun t k _ ↦ hbdd t k) h0 hτ (fun t ↦
      (hcond t).mono fun _ h hlt ↦ (h hlt).1.ge) (fun t ↦ (hcond t).mono fun _ h hlt ↦ (h hlt).2)⟩

/- Sharpness witness for `drift_prob_zero`: `X ≡ 1` on `Bool` with `k = 2` and
`τ = hittingAfter X {x | x ≤ 0 ∨ 2 ≤ x} 0 ≡ ⊤` satisfies every hypothesis of `drift_prob_zero`
except `∀ᵐ ω ∂P, τ ω < ⊤`, yet `1 - (∫ X 0 ∂P) / k ≤ P.real ...` fails (`1 / 2 ≤ 0` is false). -/
example :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (τ : Ω → ℕ∞) (k : ℝ),
      StronglyAdapted ℱ X ∧ (∀ t, Integrable (X t) P) ∧
      τ = hittingAfter X {x : ℝ | x ≤ 0 ∨ k ≤ x} 0 ∧ IsStoppingTime ℱ τ ∧ 0 < k ∧
      (∀ ω, 0 < X 0 ω) ∧
      (∀ᵐ ω ∂P, ∀ t : ℕ, (t : ℕ∞) ≤ τ ω → 0 ≤ X t ω) ∧
      (∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < τ ω → P[fun ω' ↦ X (t + 1) ω' - X t ω' | ℱ t] ω ≤ 0) ∧
      (∀ᵐ ω ∂P, τ ω < ⊤ → X (τ ω).toNat ω = 0 ∨ k ≤ X (τ ω).toNat ω) ∧
      ¬ (∀ᵐ ω ∂P, τ ω < ⊤) ∧
      ¬ (1 - (∫ ω, X 0 ω ∂P) / k ≤ P.real {ω | τ ω < ⊤ ∧ X (τ ω).toNat ω = 0}) := by
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun _ ↦ ⊥, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ bot_le }
  let X : ℕ → Bool → ℝ := fun _ _ ↦ 1
  let τ : Bool → ℕ∞ := hittingAfter X {x | x ≤ 0 ∨ 2 ≤ x} 0
  have hX : StronglyAdapted ℱ X := fun _ ↦ stronglyMeasurable_const
  have hτ_top : ∀ b, τ b = ⊤ := fun b ↦ by
    change hittingAfter X {x : ℝ | x ≤ 0 ∨ 2 ≤ x} 0 b = ⊤
    rw [hittingAfter_eq_top_iff]
    intro j _
    simp only [X, Set.mem_ofPred_eq, not_or, not_le]
    norm_num
  refine ⟨Bool, inferInstance, fairCoin, inferInstance, ℱ, X, τ, 2, hX,
    fun _ ↦ integrable_const 1, rfl,
    hX.adapted.isStoppingTime_hittingAfter (measurableSet_Iic.union measurableSet_Ici),
    by norm_num, fun _ ↦ zero_lt_one, Eventually.of_forall fun _ _ _ ↦ zero_le_one,
    fun _ ↦ Eventually.of_forall fun _ _ ↦ by
      change fairCoin[fun _ ↦ (1 : ℝ) - 1 | ⊥] _ ≤ 0
      simp,
    Eventually.of_forall fun b hlt ↦ absurd hlt (by simp [hτ_top b]),
    fun hfin ↦ by obtain ⟨b, hb⟩ := hfin.exists; simp [hτ_top b] at hb, ?_⟩
  have hint0 : ∫ b, X 0 b ∂fairCoin = 1 := by
    rw [show X 0 = fun _ ↦ (1 : ℝ) from rfl, integral_const, probReal_univ, one_smul]
  have hemp : {b : Bool | τ b < ⊤ ∧ X (τ b).toNat b = 0} = ∅ := by
    ext b
    simp [hτ_top b]
  rw [hint0, hemp, measureReal_empty]
  norm_num

end Witnesses

end PaperLib.MeasureTheory
