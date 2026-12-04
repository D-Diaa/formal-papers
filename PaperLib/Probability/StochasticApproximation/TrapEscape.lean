module

public import PaperLib.Probability.StochasticApproximation.CantelliStopping

import Mathlib.Analysis.PSeries

/-!
# Pemantle–Renlund Unstable-Zero Trap-Escape Theorems

Division-free and `EReal` `limsup = ⊤` formulations of the Pemantle–Renlund signal-to-noise event,
and unstable-zero trap-escape theorems for positive stochastic-approximation-like recurrences under
stopped conditional-variance envelopes, samplewise antitone noise scales, and fractional
power-growth conditional-variance bounds, with `Bool` non-vacuity and sharpness witnesses.

## Main declarations

* `ProbabilityTheory.renlundEscapeEvent`, `ProbabilityTheory.renlundEscapeEvent_def`,
  `ProbabilityTheory.mem_renlundEscapeEvent_iff`,
  `ProbabilityTheory.mem_renlundEscapeEvent_iff_limsup_eq_top`,
  `ProbabilityTheory.renlundRpowEscapeEvent`, `ProbabilityTheory.renlundRpowEscapeEvent_def`,
  `ProbabilityTheory.mem_renlundRpowEscapeEvent_iff`: Pemantle–Renlund signal-to-noise and
  power-decay escape events.
* `ProbabilityTheory.renlund_trap_escape_of_stopped_variance`,
  `ProbabilityTheory.renlund_trap_escape_of_antitone`,
  `ProbabilityTheory.renlund_trap_escape_of_rpow_event`,
  `ProbabilityTheory.renlund_trap_escape_of_rpow_variance`: Pemantle–Renlund unstable-zero
  trap-escape theorems under stopped conditional-variance envelopes, samplewise antitone noise
  scales, and fractional power-growth conditional-variance bounds.
* `ProbabilityTheory.exists_renlund_trap_escape_bool`,
  `ProbabilityTheory.exists_renlundRpowEscapeEvent_witness_bool`,
  `ProbabilityTheory.exists_renlundEscapeEvent_tendsto_zero_of_neg_drift_bool`: non-vacuity and
  hypothesis-sharpness witnesses on `Bool`.
-/

public section

open MeasureTheory Filter Finset Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### Pemantle–Renlund unstable-zero trap-escape theorems -/

section RenlundTrapEscape

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

/-- Division-free Pemantle–Renlund signal-to-noise event: for every threshold `B : ℝ`,
`B * (2 * K_r * √(X n ω) + K_ε * ε n ω) ≤ X n ω * ((n : ℝ) - 1)` holds infinitely often. -/
def renlundEscapeEvent (X ε : ℕ → Ω → ℝ) (K_r K_ε : ℝ) : Set Ω :=
  {ω | ∀ B : ℝ, ∃ᶠ n : ℕ in atTop,
    B * (2 * K_r * Real.sqrt (X n ω) + K_ε * ε n ω) ≤ X n ω * ((n : ℝ) - 1)}

/-- Definitional expansion of `ProbabilityTheory.renlundEscapeEvent`. -/
theorem renlundEscapeEvent_def (X ε : ℕ → Ω → ℝ) (K_r K_ε : ℝ) :
    renlundEscapeEvent X ε K_r K_ε = {ω | ∀ B : ℝ, ∃ᶠ n : ℕ in atTop,
      B * (2 * K_r * Real.sqrt (X n ω) + K_ε * ε n ω) ≤ X n ω * ((n : ℝ) - 1)} := by rfl

/-- Membership characterization for `ProbabilityTheory.renlundEscapeEvent`. -/
theorem mem_renlundEscapeEvent_iff {X ε : ℕ → Ω → ℝ} {K_r K_ε : ℝ} {ω : Ω} :
    ω ∈ renlundEscapeEvent X ε K_r K_ε ↔ ∀ B : ℝ, ∃ᶠ n : ℕ in atTop,
      B * (2 * K_r * Real.sqrt (X n ω) + K_ε * ε n ω) ≤ X n ω * ((n : ℝ) - 1) := by rfl

/-- Equivalence between `renlundEscapeEvent` and the `EReal` `limsup = ⊤` formulation whenever
the denominator `2 * K_r * √(X n ω) + K_ε * ε n ω` is eventually positive. -/
theorem mem_renlundEscapeEvent_iff_limsup_eq_top {X ε : ℕ → Ω → ℝ} {K_r K_ε : ℝ} {ω : Ω}
    (hden : ∀ᶠ n : ℕ in atTop, 0 < 2 * K_r * Real.sqrt (X n ω) + K_ε * ε n ω) :
    ω ∈ renlundEscapeEvent X ε K_r K_ε ↔ limsup (fun n : ℕ ↦
      (((X n ω * ((n : ℝ) - 1)) / (2 * K_r * Real.sqrt (X n ω) + K_ε * ε n ω) : ℝ) : EReal))
        atTop = ⊤ := by
  rw [mem_renlundEscapeEvent_iff, ← top_le_iff, le_limsup_iff']
  refine ⟨fun h y hy ↦ ?_, fun h B ↦ ?_⟩
  · cases y using EReal.rec with
    | bot => exact Eventually.frequently (Eventually.of_forall fun _ ↦ bot_le)
    | top => exact absurd hy (lt_irrefl ⊤)
    | coe b => exact ((h b).and_eventually hden).mono fun n ⟨hn, hpos⟩ ↦
        EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hpos).mpr hn)
  · exact ((h (B : EReal) (EReal.coe_lt_top B)).and_eventually hden).mono fun n ⟨hn, hpos⟩ ↦
      (le_div_iff₀ hpos).mp (EReal.coe_le_coe_iff.mp hn)

/-- Power-decay Pemantle–Renlund escape event: for every `ε > 0`, infinitely many `n ≥ 2` satisfy
`K_r / (√(X n ω) * ((n : ℝ) - 1)) + K_p / ((X n ω) ^ p * ((n : ℝ) - 1) ^ β) ≤ ε`. -/
def renlundRpowEscapeEvent (X : ℕ → Ω → ℝ) (p β K_r K_p : ℝ) : Set Ω :=
  {ω | ∀ ε > 0, ∃ᶠ n : ℕ in atTop, 2 ≤ n ∧
    K_r / (Real.sqrt (X n ω) * ((n : ℝ) - 1)) +
      K_p / ((X n ω) ^ p * ((n : ℝ) - 1) ^ β) ≤ ε}

/-- Definitional expansion of `ProbabilityTheory.renlundRpowEscapeEvent`. -/
theorem renlundRpowEscapeEvent_def (X : ℕ → Ω → ℝ) (p β K_r K_p : ℝ) :
    renlundRpowEscapeEvent X p β K_r K_p = {ω | ∀ ε > 0, ∃ᶠ n : ℕ in atTop, 2 ≤ n ∧
      K_r / (Real.sqrt (X n ω) * ((n : ℝ) - 1)) +
        K_p / ((X n ω) ^ p * ((n : ℝ) - 1) ^ β) ≤ ε} := by rfl

/-- Membership characterization for `ProbabilityTheory.renlundRpowEscapeEvent`. -/
theorem mem_renlundRpowEscapeEvent_iff {X : ℕ → Ω → ℝ} {p β K_r K_p : ℝ} {ω : Ω} :
    ω ∈ renlundRpowEscapeEvent X p β K_r K_p ↔ ∀ ε > 0, ∃ᶠ n : ℕ in atTop, 2 ≤ n ∧
      K_r / (Real.sqrt (X n ω) * ((n : ℝ) - 1)) +
        K_p / ((X n ω) ^ p * ((n : ℝ) - 1) ^ β) ≤ ε := by rfl

private lemma ratio_4k_mono {X_τ X_M e_M K_r K_ε c_a M1 : ℝ} {k : ℕ} (hKr : 0 ≤ K_r)
    (hKε_e : 0 ≤ K_ε * e_M) (hc_a : 0 < c_a) (hM1 : 0 < M1) (hXM : 0 < X_M)
    (h4k_le : (4 : ℝ) ^ k * X_M ≤ X_τ) :
    (2 * K_r * Real.sqrt X_τ + K_ε * e_M) / (c_a * X_τ * M1) ≤
      ((1 / 2 : ℝ) ^ k) * ((2 * K_r * Real.sqrt X_M + K_ε * e_M) / (c_a * X_M * M1)) := by
  have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hXτ_pos : 0 < X_τ := lt_of_lt_of_le (mul_pos h4k_pos hXM) h4k_le
  have hsqrt_4k : Real.sqrt ((4 : ℝ) ^ k * X_M) = (2 : ℝ) ^ k * Real.sqrt X_M := by
    rw [Real.sqrt_mul h4k_pos.le,
      show (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 by rw [sq, ← mul_pow]; norm_num, Real.sqrt_sq h2k_pos.le]
  have hstep_a : (2 * K_r * Real.sqrt X_τ + K_ε * e_M) / (c_a * X_τ * M1) ≤
      (2 * K_r * Real.sqrt ((4 : ℝ) ^ k * X_M) + K_ε * e_M) / (c_a * ((4 : ℝ) ^ k * X_M) * M1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    set sx := Real.sqrt ((4 : ℝ) ^ k * X_M); set sy := Real.sqrt X_τ
    have hsx_sq : sx ^ 2 = (4 : ℝ) ^ k * X_M := Real.sq_sqrt (by positivity)
    have hsy_sq : sy ^ 2 = X_τ := Real.sq_sqrt hXτ_pos.le
    have hxy : sy * ((4 : ℝ) ^ k * X_M) ≤ sx * X_τ := by
      rw [← hsx_sq, ← hsy_sq]; nlinarith [Real.sqrt_le_sqrt h4k_le,
        mul_nonneg (Real.sqrt_nonneg ((4 : ℝ) ^ k * X_M)) (Real.sqrt_nonneg X_τ)]
    nlinarith [mul_nonneg (mul_nonneg hKr (mul_pos hc_a hM1).le) (sub_nonneg.mpr hxy),
      mul_nonneg (mul_nonneg hKε_e (mul_pos hc_a hM1).le) (sub_nonneg.mpr h4k_le)]
  refine hstep_a.trans ?_
  rw [hsqrt_4k, show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num,
    show (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ by rw [one_div, inv_pow],
    show c_a * (((2 : ℝ) ^ k * (2 : ℝ) ^ k) * X_M) * M1 =
      (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (c_a * X_M * M1)) by ring,
    show ((2 : ℝ) ^ k)⁻¹ * ((2 * K_r * Real.sqrt X_M + K_ε * e_M) / (c_a * X_M * M1)) =
      ((2 : ℝ) ^ k * (2 * K_r * Real.sqrt X_M + K_ε * e_M)) /
        ((2 : ℝ) ^ k * ((2 : ℝ) ^ k * (c_a * X_M * M1))) by
      field_simp [h2k_pos.ne', hc_a.ne', hXM.ne', hM1.ne']]
  exact div_le_div_of_nonneg_right
    (by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]) (by positivity)

private lemma rpow_ratio_4k_mono {X_τ X_M p : ℝ} {k : ℕ} (hp0 : 0 < p) (hXM : 0 < X_M)
    (h4k_le : (4 : ℝ) ^ k * X_M ≤ X_τ) :
    X_τ ^ (2 - p) / X_τ ^ 2 ≤ ((4 : ℝ) ^ (-p)) ^ k * X_M ^ (-p) := by
  have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hXτ_pos : 0 < X_τ := lt_of_lt_of_le (mul_pos h4k_pos hXM) h4k_le
  have hlhs : X_τ ^ (2 - p) / X_τ ^ 2 = X_τ ^ (-p) := by
    rw [show X_τ ^ 2 = X_τ ^ ((2 : ℝ)) from (Real.rpow_ofNat X_τ 2).symm,
      ← Real.rpow_sub hXτ_pos]; ring_nf
  have hrhs : ((4 : ℝ) ^ (-p)) ^ k * X_M ^ (-p) = ((4 : ℝ) ^ k * X_M) ^ (-p) := by
    rw [Real.mul_rpow h4k_pos.le hXM.le, ← Real.rpow_natCast (4 : ℝ) k,
      ← Real.rpow_natCast ((4 : ℝ) ^ (-p)) k, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ) (-p)]
  rw [hlhs, hrhs, Real.rpow_neg hXτ_pos.le, Real.rpow_neg (mul_pos h4k_pos hXM).le]
  exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos h4k_pos hXM) p)
    (Real.rpow_le_rpow (mul_pos h4k_pos hXM).le h4k_le hp0.le)

private lemma renlund_stopped_noise_condExp_le [IsProbabilityMeasure μ]
    {X ξ ε_env d : ℕ → Ω → ℝ} {σ_env : ℕ → Ω → WithTop ℕ} {c_u K_r K_ε K_p β p η : ℝ} {M : ℕ}
    {Hk : Set Ω} {τk T_H : Ω → WithTop ℕ} (hX_pos : ∀ n ω, 0 < X n ω) (hKr : 0 ≤ K_r)
    (hKε : 0 ≤ K_ε) (hKp : 0 ≤ K_p) (hε_nn : ∀ n ω, 0 ≤ ε_env n ω) (hβ : 0 < β) (hp2 : 0 ≤ 2 - p)
    (hM2 : 2 ≤ M) (hd_md : IsMartingaleDifference d ℱ μ) (hd_L2 : ∀ j, MemLp (d j) 2 μ)
    (hd_sq_le : ∀ j ≥ M, ∀ ω, (d j ω) ^ 2 ≤ (c_u / (j : ℝ)) ^ 2 * (ξ j ω) ^ 2)
    (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ)
    (hvar : ∀ j ≥ M, ∀ᵐ ω ∂μ, (j : WithTop ℕ) < σ_env M ω → X j ω < η →
      μ[fun ω' ↦ (ξ j ω') ^ 2 | ℱ j] ω ≤ X j ω * (K_r * Real.sqrt (X j ω) + K_ε * ε_env M ω) +
        K_p * ((j : ℝ) ^ (1 - β)) * (X j ω) ^ (2 - p))
    (hτk_st : IsStoppingTime ℱ τk) (hT_H_st : IsStoppingTime ℱ T_H) (hτ_le_TH : τk ≤ T_H)
    (hinterval_props : ∀ (j : ℕ) ω, τk ω ≤ (j : WithTop ℕ) ∧ (j : WithTop ℕ) < T_H ω →
      ω ∈ Hk ∧ M ≤ j ∧ (j : WithTop ℕ) < σ_env M ω ∧ X j ω < min (4 * stoppedValue X τk ω) η)
    {W1 W2 : Ω → ℝ} (hW1_def : W1 = Hk.indicator fun ω ↦
      4 * stoppedValue X τk ω * (2 * K_r * Real.sqrt (stoppedValue X τk ω) + K_ε * ε_env M ω))
    (hW2_def : W2 = Hk.indicator fun ω ↦
      (4 : ℝ) ^ (2 - p) * K_p * (stoppedValue X τk ω) ^ (2 - p))
    (hW1_meas : StronglyMeasurable[hτk_st.measurableSpace] W1)
    (hW2_meas : StronglyMeasurable[hτk_st.measurableSpace] W2)
    (hW1_int : Integrable W1 μ) (hW2_int : Integrable W2 μ) :
    ∃ ΔM : Ω → ℝ, MemLp ΔM 2 μ ∧
      (∀ᵐ ω ∂μ, T_H ω ≠ ⊤ → ΔM ω = ∑ j ∈ Finset.Ico (τk ω).untopA (T_H ω).untopA, d j ω) ∧
      μ[ΔM | hτk_st.measurableSpace] =ᵐ[μ] 0 ∧
      μ[fun ω ↦ (ΔM ω) ^ 2 | hτk_st.measurableSpace] ≤ᵐ[μ] fun ω ↦
        (c_u ^ 2 / ((M : ℝ) - 1)) * W1 ω + (c_u ^ 2 * (1 / β) * ((M : ℝ) - 1) ^ (-β)) * W2 ω := by
  have hM1_nat : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ M)
  have hW1_nn : ∀ ω, 0 ≤ W1 ω := fun ω ↦ by
    rw [hW1_def]; by_cases hω : ω ∈ Hk
    · rw [Set.indicator_of_mem hω]
      have h1 : 0 ≤ stoppedValue X τk ω := (hX_pos _ ω).le; have h2 : 0 ≤ ε_env M ω := hε_nn M ω
      positivity
    · simp [hω]
  have hW2_nn : ∀ ω, 0 ≤ W2 ω := fun ω ↦ by
    rw [hW2_def]; by_cases hω : ω ∈ Hk
    · rw [Set.indicator_of_mem hω]; have h1 : 0 ≤ stoppedValue X τk ω := (hX_pos _ ω).le; positivity
    · simp [hω]
  have hg1_sum : Summable (fun j : ℕ ↦ (c_u / (j : ℝ)) ^ 2) :=
    ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left (c_u ^ 2)).congr fun j ↦ by
      rw [div_pow, div_eq_mul_inv]
  have hg2_sum : Summable (fun j : ℕ ↦ c_u ^ 2 * (j : ℝ) ^ (-(1 + β))) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left (c_u ^ 2)
  have hint_dj : ∀ (A : Set Ω), MeasurableSet[hτk_st.measurableSpace] A → ∀ j : ℕ,
      ∫ ω in A ∩ {ω' | τk ω' ≤ (j : WithTop ℕ) ∧ (j : WithTop ℕ) < T_H ω'}, (d j ω) ^ 2 ∂μ ≤
        (if M ≤ j then (c_u / (j : ℝ)) ^ 2 * ∫ ω in A, W1 ω ∂μ else 0) +
          (if M ≤ j then (c_u ^ 2 * (j : ℝ) ^ (-(1 + β))) * ∫ ω in A, W2 ω ∂μ else 0) := by
    intro A hA j; let J : Set Ω := A ∩ {ω' | τk ω' ≤ (j : WithTop ℕ) ∧ (j : WithTop ℕ) < T_H ω'}
    change ∫ ω in J, (d j ω) ^ 2 ∂μ ≤ _; by_cases hMj : M ≤ j
    · rw [ite_eq_left hMj, ite_eq_left hMj]
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      have hJ_Fj : MeasurableSet[ℱ j] J :=
        (show J = (A ∩ {ω | τk ω ≤ (j : WithTop ℕ)}) ∩ {ω | (j : WithTop ℕ) < T_H ω} by
          ext ω; simp [J, and_assoc]) ▸ (hA.2 j).inter (hT_H_st.measurableSet_gt j)
      have hJ_m0 : MeasurableSet J := ℱ.le j _ hJ_Fj
      have hA_m0 : MeasurableSet A := hτk_st.measurableSpace_le _ hA
      have hstep1 : ∫ ω in J, (d j ω) ^ 2 ∂μ ≤ (c_u / (j : ℝ)) ^ 2 * ∫ ω in J, (ξ j ω) ^ 2 ∂μ := by
        rw [← integral_const_mul]; exact setIntegral_mono_on (hd_L2 j).integrable_sq.integrableOn
          (((hξ_L2 j).integrable_sq.const_mul _).integrableOn) hJ_m0 fun ω _ ↦ hd_sq_le j hMj ω
      have hstep3 : ∫ ω in J, μ[fun ω' ↦ (ξ j ω') ^ 2 | ℱ j] ω ∂μ ≤
          (∫ ω in A, W1 ω ∂μ) + ((j : ℝ) ^ (1 - β)) * ∫ ω in A, W2 ω ∂μ := by
        rw [← integral_const_mul, ← integral_add hW1_int.integrableOn
          (hW2_int.const_mul _).integrableOn, ← integral_indicator hJ_m0,
          ← integral_indicator hA_m0]
        refine integral_mono_ae (integrable_condExp.indicator hJ_m0)
          ((hW1_int.add (hW2_int.const_mul _)).indicator hA_m0) ?_
        filter_upwards [hvar j hMj] with ω hv; by_cases hωJ : ω ∈ J
        · obtain ⟨hωA, hj_int⟩ := hωJ; set Xτ := stoppedValue X τk ω
          obtain ⟨hωH, _, hj_lt_env, hXj_lt⟩ := hinterval_props j ω hj_int
          have hXj_lt_4X : X j ω ≤ 4 * Xτ := (hXj_lt.trans_le (min_le_left _ _)).le
          rw [Set.indicator_of_mem (show ω ∈ J from ⟨hωA, hj_int⟩), Set.indicator_of_mem hωA,
            hW1_def, hW2_def, Set.indicator_of_mem hωH, Set.indicator_of_mem hωH]
          have hXτ_nn : 0 ≤ Xτ := (hX_pos _ ω).le; have hXj_nn : 0 ≤ X j ω := (hX_pos j ω).le
          have hε_nn' : 0 ≤ ε_env M ω := hε_nn M ω
          have hsqrt_le : Real.sqrt (X j ω) ≤ 2 * Real.sqrt Xτ := by
            rw [show (2 : ℝ) * Real.sqrt Xτ = Real.sqrt (4 * Xτ) by
              rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]]; exact Real.sqrt_le_sqrt hXj_lt_4X
          have ht1 : X j ω * (K_r * Real.sqrt (X j ω) + K_ε * ε_env M ω) ≤
              4 * Xτ * (2 * K_r * Real.sqrt Xτ + K_ε * ε_env M ω) :=
            (mul_le_mul_of_nonneg_left (by nlinarith) hXj_nn).trans
              (mul_le_mul_of_nonneg_right hXj_lt_4X (by positivity))
          have hrpow_le : (X j ω) ^ (2 - p) ≤ (4 : ℝ) ^ (2 - p) * Xτ ^ (2 - p) :=
            (Real.rpow_le_rpow hXj_nn hXj_lt_4X hp2).trans_eq (Real.mul_rpow (by norm_num) hXτ_nn)
          exact (hv hj_lt_env (hXj_lt.trans_le (min_le_right _ _))).trans (add_le_add ht1
            ((mul_le_mul_of_nonneg_left hrpow_le (by positivity)).trans_eq (by ring)))
        · rw [Set.indicator_of_notMem hωJ]; by_cases hωA : ω ∈ A
          · rw [Set.indicator_of_mem hωA]
            exact add_nonneg (hW1_nn ω) (mul_nonneg (Real.rpow_nonneg hj_pos.le _) (hW2_nn ω))
          · simp [hωA]
      have hj_exp : (c_u / (j : ℝ)) ^ 2 * ((j : ℝ) ^ (1 - β)) = c_u ^ 2 * (j : ℝ) ^ (-(1 + β)) := by
        rw [div_pow, div_eq_mul_inv, mul_assoc, show ((j : ℝ) ^ 2)⁻¹ = (j : ℝ) ^ (-(2 : ℝ)) by
          rw [Real.rpow_neg hj_pos.le, Real.rpow_ofNat], ← Real.rpow_add hj_pos]; ring_nf
      have hstep2 : (c_u / (j : ℝ)) ^ 2 * ∫ ω in J, (ξ j ω) ^ 2 ∂μ ≤ (c_u / (j : ℝ)) ^ 2 *
          ((∫ ω in A, W1 ω ∂μ) + ((j : ℝ) ^ (1 - β)) * ∫ ω in A, W2 ω ∂μ) := by
        rw [← setIntegral_condExp (ℱ.le j) (hξ_L2 j).integrable_sq hJ_Fj]
        exact mul_le_mul_of_nonneg_left hstep3 (sq_nonneg _)
      exact (hstep1.trans hstep2).trans_eq (by rw [mul_add, ← mul_assoc, hj_exp])
    · rw [ite_eq_right hMj, ite_eq_right hMj, add_zero]
      have hJ_empty : J = ∅ := by
        ext ω; simp only [J, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]; exact fun _ hj1 hj2 ↦ hMj (hinterval_props j ω ⟨hj1, hj2⟩).2.1
      rw [hJ_empty]; simp
  have hsum_dj : Summable (fun j : ℕ ↦
      ∫ ω, {ω' | τk ω' ≤ (j : WithTop ℕ) ∧ (j : WithTop ℕ) < T_H ω'}.indicator
        (fun ω' ↦ (d j ω') ^ 2) ω ∂μ) := by
    refine Summable.of_nonneg_of_le (fun j ↦ integral_nonneg fun ω ↦ by
      by_cases hω : τk ω ≤ (j : WithTop ℕ) ∧ (j : WithTop ℕ) < T_H ω <;> simp [hω, sq_nonneg])
      (fun j ↦ ?_) ((summable_and_tsum_if_ge_mul M hg1_sum (∫ ω in Set.univ, W1 ω ∂μ)).1.add
        (summable_and_tsum_if_ge_mul M hg2_sum (∫ ω in Set.univ, W2 ω ∂μ)).1)
    have hmeas_j : MeasurableSet {ω' | τk ω' ≤ (j : WithTop ℕ) ∧ (j : WithTop ℕ) < T_H ω'} :=
      ℱ.le j _ ((hτk_st j).inter (hT_H_st.measurableSet_gt j))
    rw [integral_indicator hmeas_j, ← Set.univ_inter {ω' | _}]
    exact hint_dj Set.univ MeasurableSet.univ j
  obtain ⟨ΔM, hΔM_L2, hΔM_eq, hΔM_zero, hΔM_var⟩ :=
    exists_stopped_martingaleSum_memLp_two hd_md hd_L2 hτk_st hT_H_st hτ_le_TH hsum_dj
  refine ⟨ΔM, hΔM_L2, hΔM_eq, hΔM_zero, condExp_le_of_forall_setIntegral_le
    hτk_st.measurableSpace_le hΔM_L2.integrable_sq
    ((stronglyMeasurable_const.mul hW1_meas).add (stronglyMeasurable_const.mul hW2_meas))
    ((hW1_int.const_mul _).add (hW2_int.const_mul _)) fun A hA ↦ ?_⟩
  rw [hΔM_var A hA]; have hA_m0 : MeasurableSet A := hτk_st.measurableSpace_le _ hA
  have hW1A_nn : 0 ≤ ∫ ω in A, W1 ω ∂μ := setIntegral_nonneg hA_m0 fun ω _ ↦ hW1_nn ω
  have hW2A_nn : 0 ≤ ∫ ω in A, W2 ω ∂μ := setIntegral_nonneg hA_m0 fun ω _ ↦ hW2_nn ω
  have hsum_lhs : Summable (fun j : ℕ ↦
      ∫ ω in A ∩ {ω' | τk ω' ≤ (j : WithTop ℕ) ∧ (j : WithTop ℕ) < T_H ω'}, (d j ω) ^ 2 ∂μ) := by
    refine Summable.of_nonneg_of_le (fun j ↦ setIntegral_nonneg
      (hA_m0.inter (ℱ.le j _ ((hτk_st j).inter (hT_H_st.measurableSet_gt j))))
      fun _ _ ↦ sq_nonneg _) (fun j ↦ ?_) hsum_dj
    have hmeas_j : MeasurableSet {ω' | τk ω' ≤ (j : WithTop ℕ) ∧ (j : WithTop ℕ) < T_H ω'} :=
      ℱ.le j _ ((hτk_st j).inter (hT_H_st.measurableSet_gt j))
    rw [← integral_indicator (hA_m0.inter hmeas_j)]
    exact integral_mono ((hd_L2 j).integrable_sq.indicator (hA_m0.inter hmeas_j))
      ((hd_L2 j).integrable_sq.indicator hmeas_j)
      (Set.indicator_le_indicator_of_subset Set.inter_subset_right (fun _ ↦ sq_nonneg _))
  obtain ⟨hs1, heq1⟩ := summable_and_tsum_if_ge_mul M hg1_sum (∫ ω in A, W1 ω ∂μ)
  obtain ⟨hs2, heq2⟩ := summable_and_tsum_if_ge_mul M hg2_sum (∫ ω in A, W2 ω ∂μ)
  have h1 := (hsum_lhs.tsum_le_tsum (hint_dj A hA) (hs1.add hs2)).trans_eq (hs1.tsum_add hs2)
  have ht1_le : (∑' j : ℕ, if M ≤ j then (c_u / (j : ℝ)) ^ 2 * ∫ ω in A, W1 ω ∂μ else 0) ≤
      (c_u ^ 2 / ((M : ℝ) - 1)) * ∫ ω in A, W1 ω ∂μ := by
    rw [heq1, show (∑' j : ℕ, (c_u / ((j + M : ℕ) : ℝ)) ^ 2) =
      c_u ^ 2 * ∑' j : ℕ, ((j + M : ℕ) : ℝ)⁻¹ ^ 2 by
        rw [← tsum_mul_left]; exact tsum_congr fun j ↦ by rw [div_pow, div_eq_mul_inv, inv_pow]]
    have htele := tsum_inv_sq_nat_add_le hM2; rw [hM1_nat] at htele
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htele (sq_nonneg _)) hW1A_nn).trans_eq (by ring)
  have ht2_le :
      (∑' j : ℕ, if M ≤ j then (c_u ^ 2 * (j : ℝ) ^ (-(1 + β))) * ∫ ω in A, W2 ω ∂μ else 0) ≤
        (c_u ^ 2 * (1 / β) * ((M : ℝ) - 1) ^ (-β)) * ∫ ω in A, W2 ω ∂μ := by
    rw [heq2, show (∑' j : ℕ, c_u ^ 2 * ((j + M : ℕ) : ℝ) ^ (-(1 + β))) =
      c_u ^ 2 * ∑' j : ℕ, ((M : ℝ) + (j : ℝ)) ^ (-(1 + β)) by
        rw [← tsum_mul_left]; exact tsum_congr fun j ↦ by push_cast; ring_nf]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (tsum_rpow_neg_one_sub_le hM2 hβ) (sq_nonneg _)) hW2A_nn).trans_eq (by ring)
  refine (h1.trans (add_le_add ht1_le ht2_le)).trans_eq ?_
  rw [integral_add (hW1_int.const_mul _).integrableOn (hW2_int.const_mul _).integrableOn,
    integral_const_mul, integral_const_mul]

private lemma renlund_stage_ratio_le {X_τ X_M e_M c_u K_r K_ε K_p β p η q1 q2 : ℝ} {M k : ℕ}
    (hXτ_pos : 0 < X_τ) (hXM_pos : 0 < X_M) (hc_u : 0 < c_u) (hKr : 0 ≤ K_r)
    (hKε_e : 0 ≤ K_ε * e_M) (hKp : 0 ≤ K_p) (hβ : 0 < β) (hp0 : 0 < p) (hM2 : 2 ≤ M)
    (hXτ_lt_η : X_τ < η) (hmin_le : min ((4 : ℝ) ^ k * X_M) η ≤ X_τ)
    (hsnr1 : X_M < η → (2 * K_r * Real.sqrt X_M + K_ε * e_M) ≤
      q1 * ((1 / (16 * c_u ^ 2)) * X_M * ((M : ℝ) - 1)))
    (hsnr2 : (4 : ℝ) ^ (2 - p) * K_p ≤
      q2 * (β * (1 / (4 * c_u ^ 2)) * X_M ^ p * ((M : ℝ) - 1) ^ β)) :
    ((c_u ^ 2 / ((M : ℝ) - 1)) * (4 * X_τ * (2 * K_r * Real.sqrt X_τ + K_ε * e_M)) +
      (c_u ^ 2 * (1 / β) * ((M : ℝ) - 1) ^ (-β)) * ((4 : ℝ) ^ (2 - p) * K_p * X_τ ^ (2 - p))) /
        ((1 / 2 : ℝ) * X_τ) ^ 2 ≤ ((1 / 2 : ℝ) ^ k) * q1 + (((4 : ℝ) ^ (-p)) ^ k) * q2 := by
  let c_a : ℝ := 1 / (16 * c_u ^ 2); have hc_a_pos : 0 < c_a := by positivity
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    linarith
  have h4k_le : (4 : ℝ) ^ k * X_M ≤ X_τ := by
    rcases le_total ((4 : ℝ) ^ k * X_M) η with hle | hge
    · rwa [min_eq_left hle] at hmin_le
    · exfalso; rw [min_eq_right hge] at hmin_le; exact not_lt_of_ge hmin_le hXτ_lt_η
  have hXM_lt_η : X_M < η := by
    have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    exact (show X_M ≤ (4 : ℝ) ^ k * X_M by nlinarith).trans_lt (h4k_le.trans_lt hXτ_lt_η)
  have hM1β_pos : 0 < ((M : ℝ) - 1) ^ β := Real.rpow_pos_of_pos hM1_pos β
  have hratio_eq :
      ((c_u ^ 2 / ((M : ℝ) - 1)) * (4 * X_τ * (2 * K_r * Real.sqrt X_τ + K_ε * e_M)) +
        (c_u ^ 2 * (1 / β) * ((M : ℝ) - 1) ^ (-β)) * ((4 : ℝ) ^ (2 - p) * K_p * X_τ ^ (2 - p))) /
          ((1 / 2 : ℝ) * X_τ) ^ 2 =
        (2 * K_r * Real.sqrt X_τ + K_ε * e_M) / (c_a * X_τ * ((M : ℝ) - 1)) +
          ((4 : ℝ) ^ (2 - p) * K_p / (β * (1 / (4 * c_u ^ 2)) * ((M : ℝ) - 1) ^ β)) *
            (X_τ ^ (2 - p) / X_τ ^ 2) := by
    dsimp only [c_a]; rw [Real.rpow_neg hM1_pos.le]
    field_simp [hc_u.ne', hM1_pos.ne', hXτ_pos.ne', hβ.ne', hM1β_pos.ne']; ring
  have hsnr1_div : (2 * K_r * Real.sqrt X_M + K_ε * e_M) / (c_a * X_M * ((M : ℝ) - 1)) ≤ q1 :=
    (div_le_iff₀ (by positivity)).mpr (hsnr1 hXM_lt_η)
  have hXMp_pos : 0 < X_M ^ p := Real.rpow_pos_of_pos hXM_pos p
  have hsnr2_div : ((4 : ℝ) ^ (2 - p) * K_p /
      (β * (1 / (4 * c_u ^ 2)) * ((M : ℝ) - 1) ^ β)) * X_M ^ (-p) ≤ q2 := by
    rw [Real.rpow_neg hXM_pos.le, ← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity)]
    exact hsnr2.trans_eq (by ring)
  exact hratio_eq.le.trans (add_le_add
    ((ratio_4k_mono hKr hKε_e hc_a_pos hM1_pos hXM_pos h4k_le).trans
      (mul_le_mul_of_nonneg_left hsnr1_div (by positivity)))
    ((mul_le_mul_of_nonneg_left (rpow_ratio_4k_mono hp0 hXM_pos h4k_le) (by positivity)).trans
      ((by ring : _ = (((4 : ℝ) ^ (-p)) ^ k) * _).le.trans
        (mul_le_mul_of_nonneg_left hsnr2_div (by positivity)))))

private lemma renlund_stage_weights_integrable [IsFiniteMeasure μ]
    {X ε_env : ℕ → Ω → ℝ} {c_u K_r K_ε K_p p η q1 : ℝ} {M : ℕ} {G₀ Hk : Set Ω}
    {τk : Ω → WithTop ℕ} (hX_pos : ∀ n ω, 0 < X n ω) (hc_u : 0 < c_u) (hKr : 0 ≤ K_r)
    (hKε : 0 ≤ K_ε) (hKp : 0 ≤ K_p) (hε_nn : ∀ n ω, 0 ≤ ε_env n ω) (hp2 : 0 ≤ 2 - p)
    (hM2 : 2 ≤ M) (hτk_st : IsStoppingTime ℱ τk) (hHk_sub_G₀ : ∀ ω ∈ Hk, ω ∈ G₀)
    (hHk_lt_η : ∀ ω ∈ Hk, stoppedValue X τk ω < η)
    (hXM_le : ∀ ω ∈ Hk, X M ω ≤ stoppedValue X τk ω)
    (hG₀_snr1 : ∀ ω ∈ G₀, X M ω < η → (2 * K_r * Real.sqrt (X M ω) + K_ε * ε_env M ω) ≤
      q1 * ((1 / (16 * c_u ^ 2)) * X M ω * ((M : ℝ) - 1)))
    (hW1_meas : StronglyMeasurable[hτk_st.measurableSpace] (Hk.indicator fun ω ↦
      4 * stoppedValue X τk ω * (2 * K_r * Real.sqrt (stoppedValue X τk ω) + K_ε * ε_env M ω)))
    (hW2_meas : StronglyMeasurable[hτk_st.measurableSpace] (Hk.indicator fun ω ↦
      (4 : ℝ) ^ (2 - p) * K_p * (stoppedValue X τk ω) ^ (2 - p))) :
    Integrable (Hk.indicator fun ω ↦
      4 * stoppedValue X τk ω * (2 * K_r * Real.sqrt (stoppedValue X τk ω) + K_ε * ε_env M ω)) μ ∧
    Integrable (Hk.indicator fun ω ↦
      (4 : ℝ) ^ (2 - p) * K_p * (stoppedValue X τk ω) ^ (2 - p)) μ := by
  let c_a : ℝ := 1 / (16 * c_u ^ 2); have hc_a_pos : 0 < c_a := by positivity
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    linarith
  let η' : ℝ := max η 0; let B1 : ℝ := max q1 0 * (c_a * η' * ((M : ℝ) - 1))
  have hB1_nn : 0 ≤ B1 := by dsimp only [B1, η']; positivity
  refine ⟨(integrable_const (4 * η' * (2 * K_r * Real.sqrt η' + B1))).mono'
      (hW1_meas.mono hτk_st.measurableSpace_le).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_),
    (integrable_const ((4 : ℝ) ^ (2 - p) * K_p * η' ^ (2 - p))).mono'
      (hW2_meas.mono hτk_st.measurableSpace_le).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)⟩
  · by_cases hω : ω ∈ Hk
    · have hXτ_nn : 0 ≤ stoppedValue X τk ω := (hX_pos _ ω).le
      have hε_nn' : 0 ≤ ε_env M ω := hε_nn M ω; have hlt_η := hHk_lt_η ω hω
      have hle_η' : stoppedValue X τk ω ≤ η' := hlt_η.le.trans (le_max_left η 0)
      rw [Set.indicator_of_mem hω, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hXM_lt_η : X M ω < η := (hXM_le ω hω).trans_lt hlt_η
      have hsnr1 := hG₀_snr1 ω (hHk_sub_G₀ ω hω) hXM_lt_η
      have hKε_le : K_ε * ε_env M ω ≤ B1 := by
        have h1 : K_ε * ε_env M ω ≤ q1 * (c_a * X M ω * ((M : ℝ) - 1)) := by
          have hsq : 0 ≤ 2 * K_r * Real.sqrt (X M ω) := by positivity
          change _ ≤ q1 * (c_a * X M ω * ((M : ℝ) - 1)) at hsnr1; linarith
        have hpos_rhs : 0 ≤ c_a * X M ω * ((M : ℝ) - 1) :=
          mul_nonneg (mul_nonneg hc_a_pos.le (hX_pos M ω).le) hM1_pos.le
        exact h1.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) hpos_rhs).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hXM_lt_η.le.trans (le_max_left η 0)) hc_a_pos.le)
            hM1_pos.le) (le_max_right _ _)))
      have hsqrt_le := Real.sqrt_le_sqrt hle_η'
      exact (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by dsimp only [η']; positivity))
    · rw [Set.indicator_of_notMem hω, norm_zero]; dsimp only [η']; positivity
  · by_cases hω : ω ∈ Hk
    · have hXτ_nn : 0 ≤ stoppedValue X τk ω := (hX_pos _ ω).le
      rw [Set.indicator_of_mem hω, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hXτ_nn ((hHk_lt_η ω hω).le.trans (le_max_left _ _)) hp2) (by positivity)
    · rw [Set.indicator_of_notMem hω, norm_zero]; positivity

private lemma renlund_stage_noise_le_neg_half
    {X γ F r d : ℕ → Ω → ℝ} {σ : ℕ → Ω → WithTop ℕ} {η : ℝ} {M : ℕ}
    {Hk : Set Ω} {τk τk1 nextDnk T_H : Ω → WithTop ℕ} {ΔM : Ω → ℝ}
    (hrec_d : ∀ j ≥ M, ∀ ω, X (j + 1) ω - X j ω = γ j ω * (F j ω + r j ω) + d j ω)
    (hγ_nn : ∀ n ω, 0 ≤ γ n ω)
    (hdrift_σ : ∀ j ≥ M, ∀ ω, (j : WithTop ℕ) < σ M ω → X j ω < η → 0 ≤ F j ω + r j ω)
    (hTH_on : ∀ ω ∈ Hk, T_H ω = min (τk1 ω) (nextDnk ω))
    (hτ_le_TH : τk ≤ T_H)
    (hinterval_props : ∀ (j : ℕ) ω, τk ω ≤ (j : WithTop ℕ) ∧ (j : WithTop ℕ) < T_H ω →
      ω ∈ Hk ∧ M ≤ j ∧ (j : WithTop ℕ) < σ M ω ∧ X j ω < min (4 * stoppedValue X τk ω) η)
    (hHk_lt_σ : ∀ ω ∈ Hk, τk ω < σ M ω)
    (hXM_le : ∀ ω ∈ Hk, X M ω ≤ stoppedValue X τk ω)
    (hdn_val : ∀ ω, nextDnk ω < τk1 ω → X (nextDnk ω).untopA ω ≤ (1 / 2 : ℝ) * X M ω)
    (hΔM_eq : ∀ᵐ ω ∂μ, T_H ω ≠ ⊤ →
      ΔM ω = ∑ j ∈ Finset.Ico (τk ω).untopA (T_H ω).untopA, d j ω) :
    ∀ᵐ ω ∂μ, ω ∈ ({ω | τk1 ω ≤ nextDnk ω} ∪ Hkᶜ)ᶜ →
      ΔM ω ≤ -(Hk.indicator (fun ω ↦ (1 / 2 : ℝ) * stoppedValue X τk ω) ω) := by
  filter_upwards [hΔM_eq] with ω hΔM_ω hω_compl
  have hωH : ω ∈ Hk := by by_contra hnot; exact hω_compl (Or.inr hnot)
  have hdn_lt : nextDnk ω < τk1 ω := not_le.mp fun hB ↦ hω_compl (Or.inl hB)
  have hTH_eq : T_H ω = nextDnk ω := (hTH_on ω hωH).trans (min_eq_right hdn_lt.le)
  have hTH_ne : T_H ω ≠ ⊤ := hTH_eq ▸ ne_top_of_lt hdn_lt
  have hk_ne : τk ω ≠ ⊤ := ne_top_of_lt (hHk_lt_σ ω hωH)
  have hTH_coe : ((T_H ω).untopA : WithTop ℕ) = T_H ω :=
    le_antisymm ((WithTop.le_untopA_iff hTH_ne).mp le_rfl)
      ((WithTop.untopA_le_iff hTH_ne).mp le_rfl)
  have hle_untop : (τk ω).untopA ≤ (T_H ω).untopA :=
    (WithTop.untopA_le_iff hk_ne).mpr ((hτ_le_TH ω).trans_eq hTH_coe.symm)
  have htele_X : X (T_H ω).untopA ω - X (τk ω).untopA ω =
      ∑ j ∈ Finset.Ico (τk ω).untopA (T_H ω).untopA, (γ j ω * (F j ω + r j ω) + d j ω) := by
    have h1 : ∑ j ∈ Finset.Ico (τk ω).untopA (T_H ω).untopA, (X (j + 1) ω - X j ω) =
        X (T_H ω).untopA ω - X (τk ω).untopA ω := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hsub := Finset.sum_range_sub (fun i ↦ X ((τk ω).untopA + i) ω)
        ((T_H ω).untopA - (τk ω).untopA)
      rw [Nat.add_zero, Nat.add_sub_of_le hle_untop] at hsub
      exact (Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_assoc]).trans hsub
    rw [← h1]; exact Finset.sum_congr rfl fun j hj ↦ hrec_d j (hinterval_props j ω
      ⟨(WithTop.untopA_le_iff hk_ne).mp (Finset.mem_Ico.mp hj).1,
        (WithTop.lt_untopA_iff hTH_ne).mp (Finset.mem_Ico.mp hj).2⟩).2.1 ω
  have hdrift_ge0 : ∀ j ∈ Finset.Ico (τk ω).untopA (T_H ω).untopA,
      0 ≤ γ j ω * (F j ω + r j ω) := fun j hj ↦ by
    obtain ⟨_, hMj, hj_lt_σ, hXj_lt⟩ := hinterval_props j ω
      ⟨(WithTop.untopA_le_iff hk_ne).mp (Finset.mem_Ico.mp hj).1,
        (WithTop.lt_untopA_iff hTH_ne).mp (Finset.mem_Ico.mp hj).2⟩
    exact mul_nonneg (hγ_nn j ω) (hdrift_σ j hMj ω hj_lt_σ (hXj_lt.trans_le (min_le_right _ _)))
  have hX_ge_ΔM : ΔM ω ≤ X (T_H ω).untopA ω - X (τk ω).untopA ω := by
    rw [htele_X, hΔM_ω hTH_ne, Finset.sum_add_distrib]; linarith [Finset.sum_nonneg hdrift_ge0]
  have hX_TH_le : X (T_H ω).untopA ω ≤ (1 / 2 : ℝ) * X M ω := hTH_eq ▸ hdn_val ω hdn_lt
  have hXM_le_Xτ : X M ω ≤ X (τk ω).untopA ω := hXM_le ω hωH
  rw [Set.indicator_of_mem hωH, stoppedValue]; linarith

private lemma renlund_stage_drop_le [IsProbabilityMeasure μ]
    {X γ F ξ r ε_env d : ℕ → Ω → ℝ} {σ_env σ : ℕ → Ω → WithTop ℕ}
    {c_u K_r K_ε K_p β p η q1 q2 : ℝ} {M k : ℕ} {G₀ Gk : Set Ω} {τk τk1 nextDnk : Ω → WithTop ℕ}
    (hX_adp : StronglyAdapted ℱ X) (hε_adp : StronglyAdapted ℱ ε_env)
    (hrec_d : ∀ j ≥ M, ∀ ω, X (j + 1) ω - X j ω = γ j ω * (F j ω + r j ω) + d j ω)
    (hX_pos : ∀ n ω, 0 < X n ω) (hc_u : 0 < c_u) (hγ_nn : ∀ n ω, 0 ≤ γ n ω)
    (hd_md : IsMartingaleDifference d ℱ μ) (hd_L2 : ∀ j, MemLp (d j) 2 μ)
    (hd_sq_le : ∀ j ≥ M, ∀ ω, (d j ω) ^ 2 ≤ (c_u / (j : ℝ)) ^ 2 * (ξ j ω) ^ 2)
    (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ) (hKr : 0 ≤ K_r) (hKε : 0 ≤ K_ε) (hKp : 0 ≤ K_p)
    (hε_nn : ∀ n ω, 0 ≤ ε_env n ω) (hβ : 0 < β) (hp0 : 0 < p) (hp_half : p < 1 / 2)
    (hσ_st : IsStoppingTime ℱ (σ M)) (hσ_le_env : ∀ ω, σ M ω ≤ σ_env M ω)
    (hdrift_σ : ∀ j ≥ M, ∀ ω, (j : WithTop ℕ) < σ M ω → X j ω < η → 0 ≤ F j ω + r j ω)
    (hvar : ∀ j ≥ M, ∀ᵐ ω ∂μ, (j : WithTop ℕ) < σ_env M ω → X j ω < η →
      μ[fun ω' ↦ (ξ j ω') ^ 2 | ℱ j] ω ≤ X j ω * (K_r * Real.sqrt (X j ω) + K_ε * ε_env M ω) +
        K_p * ((j : ℝ) ^ (1 - β)) * (X j ω) ^ (2 - p)) (hM2 : 2 ≤ M)
    (hG₀_snr1 : ∀ ω ∈ G₀, X M ω < η → (2 * K_r * Real.sqrt (X M ω) + K_ε * ε_env M ω) ≤
      q1 * ((1 / (16 * c_u ^ 2)) * X M ω * ((M : ℝ) - 1)))
    (hG₀_snr2 : ∀ ω ∈ G₀, (4 : ℝ) ^ (2 - p) * K_p ≤
      q2 * (β * (1 / (4 * c_u ^ 2)) * (X M ω) ^ p * ((M : ℝ) - 1) ^ β))
    (hq_nn : 0 ≤ ((1 / 2 : ℝ) ^ k) * q1 + (((4 : ℝ) ^ (-p)) ^ k) * q2)
    (hτk_st : IsStoppingTime ℱ τk) (hτk1_st : IsStoppingTime ℱ τk1)
    (hdn_st : IsStoppingTime ℱ nextDnk) (hτk_mono : τk ≤ τk1) (hdn_ge : τk ≤ nextDnk)
    (hτk_ge_M : ∀ ω, (M : WithTop ℕ) ≤ τk ω) (hτk1_le_σ : ∀ ω, τk1 ω ≤ σ M ω)
    (hGk_st : MeasurableSet[hτk_st.measurableSpace] Gk) (hGk_sub : Gk ⊆ G₀)
    (hgrowth : ∀ ω, τk ω < σ M ω → min ((4 : ℝ) ^ k * X M ω) η ≤ stoppedValue X τk ω)
    (hnot_up_at_τk : ∀ ω, τk ω < σ M ω → nextDnk ω < τk1 ω → stoppedValue X τk ω < η)
    (hbefore_up : ∀ (j : ℕ) ω, τk ω ≤ (j : WithTop ℕ) → (j : WithTop ℕ) < τk1 ω →
      X j ω < min (4 * stoppedValue X τk ω) η)
    (hdn_val : ∀ ω, nextDnk ω < τk1 ω → X (nextDnk ω).untopA ω ≤ (1 / 2 : ℝ) * X M ω) :
    μ.real (Gk \ (Gk ∩ {ω | τk1 ω ≤ nextDnk ω})) ≤
      (((1 / 2 : ℝ) ^ k) * q1 + (((4 : ℝ) ^ (-p)) ^ k) * q2) * μ.real G₀ := by
  classical
  let : TopologicalSpace ℕ := ⊥; have : DiscreteTopology ℕ := ⟨rfl⟩
  have hX_prog : IsStronglyProgressive ℱ X := hX_adp.isStronglyProgressive_of_discrete
  have hp2 : 0 ≤ 2 - p := by linarith
  let Bsucc : Set Ω := {ω | τk1 ω ≤ nextDnk ω}
  have hBsucc_m0 : MeasurableSet Bsucc :=
    hτk1_st.measurableSpace_le _ (hτk1_st.measurableSet_le_stopping_time hdn_st)
  let Hk : Set Ω := Gk ∩ {ω | τk ω < σ M ω} ∩ {ω | stoppedValue X τk ω < η}
  have hHk_st : MeasurableSet[hτk_st.measurableSpace] Hk := by
    have hlt_meas : MeasurableSet[hτk_st.measurableSpace] {ω | τk ω < σ M ω} := by
      rw [show {ω | τk ω < σ M ω} = {ω | σ M ω ≤ τk ω}ᶜ by ext; simp [not_le]]
      exact (hσ_st.measurableSet_stopping_time_le hτk_st).compl
    exact (hGk_st.inter hlt_meas).inter
      (measurableSet_lt (measurable_stoppedValue hX_prog hτk_st) measurable_const)
  have hHk_m0 : MeasurableSet Hk := hτk_st.measurableSpace_le _ hHk_st
  let T_H : Ω → WithTop ℕ := Hk.piecewise (fun ω ↦ min (τk1 ω) (nextDnk ω)) τk
  have hT_H_st : IsStoppingTime ℱ T_H := isStoppingTime_piecewise_hitting hτk_st
    (hτk1_st.min hdn_st) (fun ω ↦ le_min (hτk_mono ω) (hdn_ge ω)) hHk_st
  have hτ_le_TH : τk ≤ T_H := fun ω ↦ by
    by_cases hω : ω ∈ Hk <;> simp [T_H, hω, hτk_mono ω, hdn_ge ω]
  have hinterval_props : ∀ (j : ℕ) ω, τk ω ≤ (j : WithTop ℕ) ∧ (j : WithTop ℕ) < T_H ω →
      ω ∈ Hk ∧ M ≤ j ∧ (j : WithTop ℕ) < σ M ω ∧ X j ω < min (4 * stoppedValue X τk ω) η :=
    fun j ω ⟨hj1, hj2⟩ ↦ by
      have hωH : ω ∈ Hk := by
        by_contra hnot; simp only [T_H, Set.piecewise, hnot, ↓reduceIte] at hj2
        exact not_lt_of_ge hj1 hj2
      simp only [T_H, Set.piecewise, hωH, ↓reduceIte] at hj2
      have hj_lt_τ1 : (j : WithTop ℕ) < τk1 ω := hj2.trans_le (min_le_left _ _)
      exact ⟨hωH, WithTop.coe_le_coe.mp ((hτk_ge_M ω).trans hj1),
        hj_lt_τ1.trans_le (hτk1_le_σ ω), hbefore_up j ω hj1 hj_lt_τ1⟩
  let W1 : Ω → ℝ := Hk.indicator fun ω ↦
    4 * stoppedValue X τk ω * (2 * K_r * Real.sqrt (stoppedValue X τk ω) + K_ε * ε_env M ω)
  let W2 : Ω → ℝ := Hk.indicator fun ω ↦
    (4 : ℝ) ^ (2 - p) * K_p * (stoppedValue X τk ω) ^ (2 - p)
  have hX_sm : StronglyMeasurable[hτk_st.measurableSpace] (stoppedValue X τk) :=
    (measurable_stoppedValue hX_prog hτk_st).stronglyMeasurable
  have hW1_meas : StronglyMeasurable[hτk_st.measurableSpace] W1 :=
    ((stronglyMeasurable_const.mul hX_sm).mul ((stronglyMeasurable_const.mul
      (Real.continuous_sqrt.measurable.comp hX_sm.measurable).stronglyMeasurable).add
      (stronglyMeasurable_const.mul
        ((hε_adp M).mono (hτk_st.le_measurableSpace_of_const_le hτk_ge_M))))).indicator hHk_st
  have hW2_meas : StronglyMeasurable[hτk_st.measurableSpace] W2 :=
    (stronglyMeasurable_const.mul ((Real.continuous_rpow_const hp2).measurable.comp
      hX_sm.measurable).stronglyMeasurable).indicator hHk_st
  have hXM_le_of_Hk : ∀ ω ∈ Hk, X M ω ≤ stoppedValue X τk ω := fun ω hω ↦ by
    have hlt_η : stoppedValue X τk ω < η := hω.2
    have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hXM_le := (min_le_min_right η (by nlinarith [hX_pos M ω])).trans (hgrowth ω hω.1.2)
    rcases le_total (X M ω) η with hle | hge
    · rwa [min_eq_left hle] at hXM_le
    · rw [min_eq_right hge] at hXM_le; linarith
  obtain ⟨hW1_int, hW2_int⟩ := renlund_stage_weights_integrable (μ := μ) (Hk := Hk) hX_pos hc_u hKr
    hKε hKp hε_nn hp2 hM2 hτk_st (fun _ hω ↦ hGk_sub hω.1.1) (fun _ hω ↦ hω.2) hXM_le_of_Hk
    hG₀_snr1 hW1_meas hW2_meas
  obtain ⟨ΔM, hΔM_L2, hΔM_eq, hΔM_zero, hΔM_sq_le⟩ :=
    renlund_stopped_noise_condExp_le hX_pos hKr hKε hKp hε_nn hβ hp2 hM2 hd_md hd_L2 hd_sq_le
      hξ_L2 hvar hτk_st hT_H_st hτ_le_TH (fun j ω hj ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := hinterval_props j ω hj
        exact ⟨h1, h2, h3.trans_le (hσ_le_env ω), h4⟩)
      rfl rfl hW1_meas hW2_meas hW1_int hW2_int
  let Vk : Ω → ℝ := fun ω ↦
    (c_u ^ 2 / ((M : ℝ) - 1)) * W1 ω + (c_u ^ 2 * (1 / β) * ((M : ℝ) - 1) ^ (-β)) * W2 ω
  let B_H : Set Ω := Bsucc ∪ Hkᶜ; have hBH_m0 : MeasurableSet B_H := hBsucc_m0.union hHk_m0.compl
  let bk : Ω → ℝ := Hk.indicator fun ω ↦ (1 / 2 : ℝ) * stoppedValue X τk ω
  have hbk_meas : StronglyMeasurable[hτk_st.measurableSpace] bk :=
    (stronglyMeasurable_const.mul hX_sm).indicator hHk_st
  have hbk_nn : 0 ≤ᵐ[μ] bk := ae_of_all _ fun ω ↦ by
    change 0 ≤ bk ω; dsimp only [bk]; by_cases hω : ω ∈ Hk
    · rw [Set.indicator_of_mem hω, stoppedValue]; linarith [hX_pos (τk ω).untopA ω]
    · simp [hω]
  have hΔM_le_neg : ∀ᵐ ω ∂μ, ω ∈ B_Hᶜ → ΔM ω ≤ -bk ω :=
    renlund_stage_noise_le_neg_half (Hk := Hk) hrec_d hγ_nn hdrift_σ
      (fun ω hω ↦ by simp only [T_H, Set.piecewise, hω, ↓reduceIte]) hτ_le_TH hinterval_props
      (fun _ hω ↦ hω.1.2) hXM_le_of_Hk hdn_val hΔM_eq
  have hcant := condExp_cantelli_escape_ge_of_pos hτk_st.measurableSpace_le
    hΔM_L2 hΔM_zero hbk_meas hbk_nn hBH_m0 hΔM_le_neg
  have hIBc_int : Integrable (B_Hᶜ.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hBH_m0.compl
  have hp_sum : μ[B_H.indicator (1 : Ω → ℝ) | hτk_st.measurableSpace] +
      μ[B_Hᶜ.indicator (1 : Ω → ℝ) | hτk_st.measurableSpace] =ᵐ[μ] 1 := by
    have hIB_int : Integrable (B_H.indicator (1 : Ω → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hBH_m0
    refine (condExp_add hIB_int hIBc_int _).symm.trans ?_
    rw [Set.indicator_self_add_compl B_H (1 : Ω → ℝ)]
    exact EventuallyEq.of_eq (condExp_const hτk_st.measurableSpace_le (1 : ℝ))
  let c_stage : ℝ := ((1 / 2 : ℝ) ^ k) * q1 + (((4 : ℝ) ^ (-p)) ^ k) * q2
  have hcond_Bc_le : ∀ᵐ ω ∂μ, ω ∈ Hk →
      μ[B_Hᶜ.indicator (1 : Ω → ℝ) | hτk_st.measurableSpace] ω ≤ c_stage := by
    filter_upwards [hcant, hΔM_sq_le, hp_sum] with ω hc hv hps hωH
    simp only [Pi.add_apply, Pi.one_apply] at hps
    have hbk_pos : 0 < bk ω := by
      dsimp only [bk]; rw [Set.indicator_of_mem hωH, stoppedValue]
      linarith [hX_pos (τk ω).untopA ω]
    have hq_le_ratio : μ[B_Hᶜ.indicator (1 : Ω → ℝ) | hτk_st.measurableSpace] ω ≤
        Vk ω / bk ω ^ 2 := by
      change _ ≤ Vk ω at hv
      linarith [div_le_div_of_nonneg_right hv (sq_nonneg (bk ω)), (hc hbk_pos).2]
    refine hq_le_ratio.trans ?_; dsimp only [Vk, W1, W2, bk]
    rw [Set.indicator_of_mem hωH, Set.indicator_of_mem hωH, Set.indicator_of_mem hωH]
    exact renlund_stage_ratio_le (hX_pos _ ω) (hX_pos M ω) hc_u hKr
      (mul_nonneg hKε (hε_nn M ω)) hKp hβ hp0 hM2 hωH.2 (hgrowth ω hωH.1.2)
      (hG₀_snr1 ω (hGk_sub hωH.1.1)) (hG₀_snr2 ω (hGk_sub hωH.1.1))
  have hdiff_sub : Gk \ (Gk ∩ Bsucc) ⊆ Hk ∩ B_Hᶜ := fun ω ⟨hGk, hnot⟩ ↦ by
    have hBc : ω ∈ Bsuccᶜ := fun hB ↦ hnot ⟨hGk, hB⟩
    have hdn_lt : nextDnk ω < τk1 ω := not_le.mp hBc
    have hlt_σ : τk ω < σ M ω := (hdn_ge ω).trans_lt (hdn_lt.trans_le (hτk1_le_σ ω))
    have hωH : ω ∈ Hk := ⟨⟨hGk, hlt_σ⟩, hnot_up_at_τk ω hlt_σ hdn_lt⟩
    exact ⟨hωH, fun h3 ↦ h3.elim hBc (fun h4 ↦ h4 hωH)⟩
  have hmeas_int : μ.real (Hk ∩ B_Hᶜ) = ∫ ω in Hk, B_Hᶜ.indicator (1 : Ω → ℝ) ω ∂μ := by
    rw [← integral_indicator hHk_m0, show Hk.indicator (B_Hᶜ.indicator (1 : Ω → ℝ)) =
      (Hk ∩ B_Hᶜ).indicator (fun _ ↦ (1 : ℝ)) by
        ext ω; by_cases h1 : ω ∈ Hk <;> by_cases h2 : ω ∈ B_Hᶜ <;> simp [h1, h2],
      integral_indicator (hHk_m0.inter hBH_m0.compl), setIntegral_one_eq_measureReal]
  calc μ.real (Gk \ (Gk ∩ Bsucc))
      ≤ μ.real (Hk ∩ B_Hᶜ) := measureReal_mono hdiff_sub
    _ = ∫ ω in Hk, μ[B_Hᶜ.indicator (1 : Ω → ℝ) | hτk_st.measurableSpace] ω ∂μ := by
        rw [hmeas_int, ← setIntegral_condExp hτk_st.measurableSpace_le hIBc_int hHk_st]
    _ ≤ ∫ _ in Hk, c_stage ∂μ := by
        rw [← integral_indicator hHk_m0, ← integral_indicator hHk_m0]
        refine integral_mono_ae (integrable_condExp.indicator hHk_m0)
          ((integrable_const _).indicator hHk_m0) ?_
        filter_upwards [hcond_Bc_le] with ω hω; by_cases hH : ω ∈ Hk <;> simp [hH, hω]
    _ ≤ c_stage * μ.real G₀ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left
          (measureReal_mono ((Set.inter_subset_left.trans Set.inter_subset_left).trans hGk_sub))
          hq_nn

private lemma renlund_inter_stay_null {X : ℕ → Ω → ℝ} {σ : ℕ → Ω → WithTop ℕ}
    {η xStar : ℝ} {M : ℕ} {τseq : ℕ → Ω → WithTop ℕ} {Gseq : ℕ → Set Ω}
    (hX_pos : ∀ n ω, 0 < X n ω) (hη_lt : η < xStar)
    (hdich : ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ X n ω) atTop (𝓝 0) ∨ ∀ y < xStar, ∀ᶠ n in atTop, y ≤ X n ω)
    (hτ0 : ∀ ω, τseq 0 ω = (M : WithTop ℕ))
    (hτseq_ge_M : ∀ k ω, (M : WithTop ℕ) ≤ τseq k ω)
    (hτseq_growth : ∀ k ω, τseq k ω < σ M ω →
      min ((4 : ℝ) ^ k * X M ω) η ≤ X (τseq k ω).untopA ω)
    (hG_succ_le : ∀ k ω, ω ∈ ⋂ j : ℕ, Gseq j →
      τseq (k + 1) ω ≤ hittingAfter (τseq k)
        (fun _ j ↦ {ω' | M ≤ j ∧ X j ω' ≤ (1 / 2 : ℝ) * X M ω'}) ω) :
    μ.real ((⋂ k : ℕ, Gseq k) ∩ {ω | σ M ω = ⊤ ∧ ∀ n ≥ M, X n ω < η}) = 0 := by
  let P_dn : ℕ → ℕ → Set Ω := fun _ j ↦ {ω | M ≤ j ∧ X j ω ≤ (1 / 2 : ℝ) * X M ω}
  have hsub_dich : (⋂ k : ℕ, Gseq k) ∩ {ω | σ M ω = ⊤ ∧ ∀ n ≥ M, X n ω < η} ⊆
      {ω | ¬ (Tendsto (fun n ↦ X n ω) atTop (𝓝 0) ∨
        ∀ y < xStar, ∀ᶠ n in atTop, y ≤ X n ω)} := by
    intro ω ⟨hinter, hσ_top, hX_lt_η⟩ hdich_ω
    rcases Classical.em (∃ k : ℕ, τseq k ω = ⊤) with hex_top | hnot_ex
    · let dec_top : DecidablePred (fun k : ℕ ↦ τseq k ω = ⊤) := Classical.decPred _
      let k₀ := @Nat.find _ dec_top hex_top
      have hk₀_top : τseq k₀ ω = ⊤ := @Nat.find_spec _ dec_top hex_top
      have hk₀_pos : 0 < k₀ := by
        by_contra h0
        exact WithTop.coe_ne_top ((hτ0 ω).symm.trans ((show k₀ = 0 by omega) ▸ hk₀_top))
      let k := k₀ - 1
      have hk_ne : τseq k ω ≠ ⊤ := @Nat.find_min _ dec_top hex_top _ (by omega)
      have hdn_top : hittingAfter (τseq k) P_dn ω = ⊤ :=
        top_unique (((show k + 1 = k₀ by omega) ▸ hk₀_top) ▸ hG_succ_le k ω hinter)
      have hM_le_τ : M ≤ (τseq k ω).untopA := (WithTop.le_untopA_iff hk_ne).mpr (hτseq_ge_M k ω)
      have hX_gt_half : ∀ n ≥ (τseq k ω).untopA, (1 / 2 : ℝ) * X M ω < X n ω := fun n hn ↦
        lt_of_not_ge fun hle ↦ notMem_of_lt_hittingAfter (P := P_dn)
          ((WithTop.untopA_le_iff hk_ne).mp hn)
          (by rw [hdn_top]; exact WithTop.coe_lt_top n) ⟨hM_le_τ.trans hn, hle⟩
      rcases hdich_ω with h0 | hxStar
      · obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (h0.eventually
          (Iio_mem_nhds (by linarith [hX_pos M ω] : (0 : ℝ) < (1 / 2 : ℝ) * X M ω)))
        exact lt_irrefl _ ((hX_gt_half (max N₁ (τseq k ω).untopA) (le_max_right _ _)).trans
          (hN₁ _ (le_max_left _ _)))
      · obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hxStar η hη_lt)
        exact not_lt_of_ge (hN₁ (max N₁ M) (le_max_left _ _)) (hX_lt_η _ (le_max_right _ _))
    · have hall_fin : ∀ k : ℕ, τseq k ω ≠ ⊤ := fun k hk ↦ hnot_ex ⟨k, hk⟩
      obtain ⟨K', hK'⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
        (by norm_num : (1 : ℝ) < 4)).eventually_gt_atTop (η / X M ω)).exists
      have hg := hτseq_growth K' ω (by rw [hσ_top]; exact lt_top_iff_ne_top.mpr (hall_fin K'))
      rw [min_eq_right ((div_lt_iff₀ (hX_pos M ω)).mp hK').le] at hg
      exact not_lt_of_ge hg (hX_lt_η _
        ((WithTop.le_untopA_iff (hall_fin K')).mpr (hτseq_ge_M K' ω)))
  simp [Measure.real, measure_mono_null hsub_dich (by rwa [ae_iff] at hdich)]

private lemma renlund_doubling_escape_le [IsProbabilityMeasure μ]
    {X γ F ξ r ε_env d : ℕ → Ω → ℝ} {σ_env σ : ℕ → Ω → WithTop ℕ}
    {c_u K_r K_ε K_p β p η xStar q1 q2 : ℝ} {M : ℕ} {G₀ : Set Ω}
    (hX_adp : StronglyAdapted ℱ X) (hε_adp : StronglyAdapted ℱ ε_env)
    (hrec_d : ∀ j ≥ M, ∀ ω, X (j + 1) ω - X j ω = γ j ω * (F j ω + r j ω) + d j ω)
    (hX_pos : ∀ n ω, 0 < X n ω) (hc_u : 0 < c_u) (hγ_nn : ∀ n ω, 0 ≤ γ n ω)
    (hd_md : IsMartingaleDifference d ℱ μ) (hd_L2 : ∀ k, MemLp (d k) 2 μ)
    (hd_sq_le : ∀ j ≥ M, ∀ ω, (d j ω) ^ 2 ≤ (c_u / (j : ℝ)) ^ 2 * (ξ j ω) ^ 2)
    (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ) (hKr : 0 ≤ K_r) (hKε : 0 ≤ K_ε) (hKp : 0 ≤ K_p)
    (hε_nn : ∀ n ω, 0 ≤ ε_env n ω) (hβ : 0 < β) (hp0 : 0 < p) (hp_half : p < 1 / 2)
    (hη_lt : η < xStar) (hdich : ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ X n ω) atTop (𝓝 0) ∨ ∀ y < xStar, ∀ᶠ n in atTop, y ≤ X n ω)
    (hσ_st : IsStoppingTime ℱ (σ M)) (hσ_ge : ∀ ω, (M : WithTop ℕ) ≤ σ M ω)
    (hσ_le_env : ∀ ω, σ M ω ≤ σ_env M ω)
    (hdrift_σ : ∀ j ≥ M, ∀ ω, (j : WithTop ℕ) < σ M ω → X j ω < η → 0 ≤ F j ω + r j ω)
    (hvar : ∀ k ≥ M, ∀ᵐ ω ∂μ, (k : WithTop ℕ) < σ_env M ω → X k ω < η →
      μ[fun ω' ↦ (ξ k ω') ^ 2 | ℱ k] ω ≤ X k ω * (K_r * Real.sqrt (X k ω) + K_ε * ε_env M ω) +
        K_p * ((k : ℝ) ^ (1 - β)) * (X k ω) ^ (2 - p))
    (hM2 : 2 ≤ M) (hG₀ : MeasurableSet[ℱ M] G₀) (hq1_nn : 0 ≤ q1) (hq2_nn : 0 ≤ q2)
    (hG₀_snr1 : ∀ ω ∈ G₀, X M ω < η → (2 * K_r * Real.sqrt (X M ω) + K_ε * ε_env M ω) ≤
      q1 * ((1 / (16 * c_u ^ 2)) * X M ω * ((M : ℝ) - 1)))
    (hG₀_snr2 : ∀ ω ∈ G₀, (4 : ℝ) ^ (2 - p) * K_p ≤
      q2 * (β * (1 / (4 * c_u ^ 2)) * (X M ω) ^ p * ((M : ℝ) - 1) ^ β)) :
    μ.real (G₀ ∩ {ω | σ M ω = ⊤ ∧ ∀ n ≥ M, X n ω < η}) ≤
      (2 * q1 + (1 - (4 : ℝ) ^ (-p))⁻¹ * q2) * μ.real G₀ := by
  classical
  let P_up : ℕ → ℕ → Set Ω := fun i j ↦ {ω | min (4 * X i ω) η ≤ X j ω}
  let P_dn : ℕ → ℕ → Set Ω := fun _ j ↦ {ω | M ≤ j ∧ X j ω ≤ (1 / 2 : ℝ) * X M ω}
  let nextUp (τ : Ω → WithTop ℕ) : Ω → WithTop ℕ := hittingAfter τ P_up
  let nextDn (τ : Ω → WithTop ℕ) : Ω → WithTop ℕ := hittingAfter τ P_dn
  let τseq : ℕ → Ω → WithTop ℕ :=
    fun k ↦ Nat.rec (fun _ ↦ (M : WithTop ℕ)) (fun _ τ ω ↦ min (nextUp τ ω) (σ M ω)) k
  have hnextUp_st : ∀ τ, IsStoppingTime ℱ τ → IsStoppingTime ℱ (nextUp τ) := fun τ hτ ↦
    isStoppingTime_hittingAfter hτ fun i j hij ↦ measurableSet_le
      (((measurable_const.mul (hX_adp i).measurable).min measurable_const).mono (ℱ.mono hij) le_rfl)
      (hX_adp j).measurable
  have hnextDn_st : ∀ τ, IsStoppingTime ℱ τ → IsStoppingTime ℱ (nextDn τ) := fun τ hτ ↦
    isStoppingTime_hittingAfter hτ fun i j _ ↦ by
      by_cases hMj : M ≤ j
      · rw [show P_dn i j = {ω | X j ω ≤ (1 / 2 : ℝ) * X M ω} by ext; simp [P_dn, hMj]]
        exact measurableSet_le (hX_adp j).measurable
          ((measurable_const.mul (hX_adp M).measurable).mono (ℱ.mono hMj) le_rfl)
      · rw [show P_dn i j = ∅ by ext; simp [P_dn, hMj]]; exact @MeasurableSet.empty _ (ℱ j)
  have hτseq_st : ∀ k, IsStoppingTime ℱ (τseq k) := fun k ↦ by
    induction k with | zero => exact isStoppingTime_const ℱ M | succ k ih =>
      exact (hnextUp_st (τseq k) ih).min hσ_st
  have hτseq_le_σ : ∀ k ω, τseq k ω ≤ σ M ω := fun k ↦ by
    induction k with | zero => exact hσ_ge | succ _ _ => exact fun _ ↦ min_le_right _ _
  have hτseq_mono : ∀ k ω, τseq k ω ≤ τseq (k + 1) ω := fun k ω ↦
    le_min (le_hittingAfter (τseq k) P_up ω) (hτseq_le_σ k ω)
  have hτseq_ge_M : ∀ k ω, (M : WithTop ℕ) ≤ τseq k ω := fun k ↦ by
    induction k with | zero => exact fun _ ↦ le_rfl | succ k ih =>
      exact fun ω ↦ (ih ω).trans (hτseq_mono k ω)
  have hτseq_growth : ∀ k ω, τseq k ω < σ M ω →
      min ((4 : ℝ) ^ k * X M ω) η ≤ X (τseq k ω).untopA ω := fun k ↦ by
    induction k with
    | zero => intro ω _; have hm : ((M : WithTop ℕ)).untopA = M := rfl; simp [τseq, hm]
    | succ k ih =>
      intro ω hlt; have hIH := ih ω ((hτseq_mono k ω).trans_lt hlt)
      have hup_lt : nextUp (τseq k) ω < σ M ω := by
        by_contra hge; exact hlt.ne (min_eq_right (not_lt.mp hge))
      change min ((4 : ℝ) ^ (k + 1) * X M ω) η ≤ X (min (nextUp (τseq k) ω) (σ M ω)).untopA ω
      rw [min_eq_left hup_lt.le]
      obtain ⟨_, _, hj2⟩ := hittingAfter_mem_of_ne_top (ne_top_of_lt hup_lt)
      refine (le_min ?_ (min_le_right _ _)).trans hj2
      rcases le_total ((4 : ℝ) ^ k * X M ω) η with hle | hge
      · rw [min_eq_left hle] at hIH; exact (min_le_left _ _).trans (by rw [pow_succ]; nlinarith)
      · rw [min_eq_right hge] at hIH
        exact (min_le_right _ _).trans (by linarith [hX_pos (τseq k ω).untopA ω])
  let Bsucc (k : ℕ) : Set Ω := {ω | τseq (k + 1) ω ≤ nextDn (τseq k) ω}
  let Gseq : ℕ → Set Ω := fun k ↦ Nat.rec G₀ (fun j Gj ↦ Gj ∩ Bsucc j) k
  have hGseq_st : ∀ k, MeasurableSet[(hτseq_st k).measurableSpace] (Gseq k) := fun k ↦ by
    induction k with
    | zero => rw [IsStoppingTime.measurableSpace_const ℱ M]; exact hG₀
    | succ k ih =>
      exact ((hτseq_st k).measurableSpace_mono (hτseq_st (k + 1)) (hτseq_mono k) _ ih).inter
        ((hτseq_st (k + 1)).measurableSet_le_stopping_time (hnextDn_st _ (hτseq_st k)))
  have hGseq_sub_G₀ : ∀ k, Gseq k ⊆ G₀ := fun k ↦ by
    induction k with | zero => exact Subset.rfl | succ _ ih => exact Set.inter_subset_left.trans ih
  let r_p : ℝ := (4 : ℝ) ^ (-p)
  have hrp_pos : 0 < r_p := Real.rpow_pos_of_pos (by norm_num) _
  have hrp_lt1 : r_p < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hstage_drop : ∀ k : ℕ, μ.real (Gseq k \ Gseq (k + 1)) ≤
      (((1 / 2 : ℝ) ^ k) * q1 + (r_p ^ k) * q2) * μ.real G₀ := fun k ↦
    renlund_stage_drop_le hX_adp hε_adp hrec_d hX_pos hc_u hγ_nn hd_md hd_L2 hd_sq_le hξ_L2
      hKr hKε hKp hε_nn hβ hp0 hp_half hσ_st hσ_le_env hdrift_σ hvar hM2 hG₀_snr1 hG₀_snr2
      (by positivity) (hτseq_st k) (hτseq_st (k + 1)) (hnextDn_st _ (hτseq_st k)) (hτseq_mono k)
      (le_hittingAfter (τseq k) P_dn) (hτseq_ge_M k) (hτseq_le_σ (k + 1))
      (hGseq_st k) (hGseq_sub_G₀ k) (hτseq_growth k)
      (fun ω hlt_σ hdn_lt ↦ by
        by_contra hge_η; have hk_ne : τseq k ω ≠ ⊤ := ne_top_of_lt hlt_σ
        have hk_eq : ((τseq k ω).untopA : WithTop ℕ) = τseq k ω :=
          ((WithTop.le_untopA_iff hk_ne).mp le_rfl).antisymm
            ((WithTop.untopA_le_iff hk_ne).mp le_rfl)
        have hk_lt_up :=
          (le_hittingAfter (τseq k) P_dn ω).trans_lt (hdn_lt.trans_le (min_le_left _ _))
        exact notMem_of_lt_hittingAfter (P := P_up) hk_eq.ge (hk_eq.symm ▸ hk_lt_up)
          ((min_le_right _ _).trans (not_lt.mp hge_η)))
      (fun (j : ℕ) ω hj1 hj2 ↦ not_le.mp
        (notMem_of_lt_hittingAfter (P := P_up) hj1 (hj2.trans_le (min_le_left _ _))))
      (fun ω hdn_lt ↦ (hittingAfter_mem_of_ne_top (ne_top_of_lt hdn_lt)).2.2.2)
  have hinter_null := renlund_inter_stay_null (Gseq := Gseq) hX_pos hη_lt hdich (fun _ ↦ rfl)
    hτseq_ge_M hτseq_growth
    (fun k _ hinter ↦ (Set.mem_iInter.mp hinter (k + 1)).2)
  have hG₀_decomp : ∀ m : ℕ, μ.real (G₀ \ Gseq m) ≤
      ((∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k) * q1 +
        (∑ k ∈ Finset.range m, r_p ^ k) * q2) * μ.real G₀ := fun m ↦ by
    induction m with
    | zero => simp [Gseq]
    | succ m ih =>
      have hsub : G₀ \ Gseq (m + 1) ⊆ (G₀ \ Gseq m) ∪ (Gseq m \ Gseq (m + 1)) := fun ω ⟨h0, h1⟩ ↦
        by_cases (fun hm : ω ∈ Gseq m ↦ Or.inr ⟨hm, h1⟩) (fun hm ↦ Or.inl ⟨h0, hm⟩)
      exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
        ((add_le_add ih (hstage_drop m)).trans_eq (by
          rw [Finset.sum_range_succ, Finset.sum_range_succ]; ring))
  have hgeom_le : ∀ {r : ℝ}, 0 ≤ r → r < 1 → ∀ m : ℕ, ∑ k ∈ Finset.range m, r ^ k ≤ (1 - r)⁻¹ := by
    intro r hr0 hr1 m; have h1 : 0 < 1 - r := by linarith
    have hsum_mul : (∑ k ∈ Finset.range m, r ^ k) * (1 - r) = 1 - r ^ m := by
      have h := geom_sum_mul r m; linarith
    exact ((le_div_iff₀ h1).mpr (by linarith [pow_nonneg hr0 m])).trans_eq (one_div (1 - r))
  have hanti_G : Antitone Gseq := antitone_nat_of_succ_le fun _ ↦ Set.inter_subset_left
  have hlim_diff : Tendsto (fun m : ℕ ↦ μ.real (G₀ \ Gseq m)) atTop
      (𝓝 (μ.real (G₀ \ ⋂ k : ℕ, Gseq k))) := by
    rw [show G₀ \ ⋂ k : ℕ, Gseq k = ⋃ m : ℕ, G₀ \ Gseq m by
      ext ω; simp [Set.mem_sdiff, Set.mem_iInter, not_forall]]
    exact tendsto_measureReal_iUnion fun m n hmn ω ⟨h0, hm⟩ ↦ ⟨h0, fun hn ↦ hm (hanti_G hmn hn)⟩
  have hdiff_inter_le :
      μ.real (G₀ \ ⋂ k : ℕ, Gseq k) ≤ (2 * q1 + (1 - r_p)⁻¹ * q2) * μ.real G₀ :=
    le_of_tendsto hlim_diff (Eventually.of_forall fun m ↦
      (hG₀_decomp m).trans (mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_right ((hgeom_le (by norm_num) (by norm_num) m).trans_eq
          (by norm_num)) hq1_nn)
        (mul_le_mul_of_nonneg_right (hgeom_le hrp_pos.le hrp_lt1 m) hq2_nn)) measureReal_nonneg))
  have htarget_sub : G₀ ∩ {ω | σ M ω = ⊤ ∧ ∀ n ≥ M, X n ω < η} ⊆
      (G₀ \ ⋂ k : ℕ, Gseq k) ∪
        ((⋂ k : ℕ, Gseq k) ∩ {ω | σ M ω = ⊤ ∧ ∀ n ≥ M, X n ω < η}) := fun ω ⟨h0, h1⟩ ↦
    by_cases (fun hi : ω ∈ ⋂ k : ℕ, Gseq k ↦ Or.inr ⟨hi, h1⟩) (fun hi ↦ Or.inl ⟨h0, hi⟩)
  exact ((measureReal_mono htarget_sub).trans (measureReal_union_le _ _)).trans
    ((add_le_add hdiff_inter_le hinter_null.le).trans_eq (add_zero _))

private lemma renlund_combine_stopping_and_noise [IsProbabilityMeasure μ]
    {X γ F ξ r : ℕ → Ω → ℝ} {σ_env : ℕ → Ω → WithTop ℕ} {c_u η : ℝ}
    (hX_adp : StronglyAdapted ℱ X) (hγ_adp : StronglyAdapted ℱ γ)
    (hF_adp : StronglyAdapted ℱ F) (hr_adp : StronglyAdapted ℱ r)
    (hrec : ∀ n ω, X (n + 1) ω - X n ω = γ n ω * (F n ω + ξ n ω + r n ω))
    (hX_pos : ∀ n ω, 0 < X n ω) (hγ_nn : ∀ n ω, 0 ≤ γ n ω)
    (hγ_ub : ∀ n ≥ 1, ∀ ω, γ n ω ≤ c_u / (n : ℝ))
    (hξ_md : IsMartingaleDifference ξ ℱ μ) (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ)
    (hdrift : ∀ᵐ ω ∂μ, ∃ N_0 : ℕ, ∀ n ≥ N_0, X n ω ∈ Set.Ioo 0 η → 0 ≤ F n ω + r n ω)
    (hσ_st : ∀ N : ℕ, IsStoppingTime ℱ (σ_env N)) (hσ_ge : ∀ (N : ℕ) ω, (N : WithTop ℕ) ≤ σ_env N ω)
    (hσ_mono : ∀ ⦃N M : ℕ⦄, N ≤ M → ∀ ω, σ_env N ω = ⊤ → σ_env M ω = ⊤)
    (hσ_prob : Tendsto (fun N : ℕ ↦ μ.real {ω | σ_env N ω ≠ ⊤}) atTop (𝓝 0)) :
    ∃ (σ : ℕ → Ω → WithTop ℕ) (d : ℕ → Ω → ℝ),
      (∀ N : ℕ, IsStoppingTime ℱ (σ N)) ∧ (∀ (N : ℕ) ω, (N : WithTop ℕ) ≤ σ N ω) ∧
      (∀ (N : ℕ) ω, σ N ω ≤ σ_env N ω) ∧ (∀ ⦃N M : ℕ⦄, N ≤ M → ∀ ω, σ N ω = ⊤ → σ M ω = ⊤) ∧
      Tendsto (fun N : ℕ ↦ μ.real {ω | σ N ω ≠ ⊤}) atTop (𝓝 0) ∧
      (∀ (N k : ℕ), N ≤ k → ∀ ω, (k : WithTop ℕ) < σ N ω → X k ω < η → 0 ≤ F k ω + r k ω) ∧
      IsMartingaleDifference d ℱ μ ∧ (∀ k, MemLp (d k) 2 μ) ∧
      (∀ k ≥ 1, ∀ ω, X (k + 1) ω - X k ω = γ k ω * (F k ω + r k ω) + d k ω) ∧
      (∀ k ≥ 1, ∀ ω, (d k ω) ^ 2 ≤ (c_u / (k : ℝ)) ^ 2 * (ξ k ω) ^ 2) := by
  let badDrift : ℕ → Set Ω := fun k ↦ {ω | X k ω < η ∧ F k ω + r k ω < 0}
  have hbad_meas : ∀ k, MeasurableSet[ℱ k] (badDrift k) := fun k ↦
    (measurableSet_lt (hX_adp k).measurable measurable_const).inter
      (measurableSet_lt ((hF_adp k).add (hr_adp k)).measurable measurable_const)
  let σ_dr : ℕ → Ω → WithTop ℕ := fun N ↦
    hittingAfter (fun _ ↦ (N : WithTop ℕ)) (fun _ k ↦ badDrift k)
  have hσ_dr_st : ∀ N, IsStoppingTime ℱ (σ_dr N) := fun N ↦
    isStoppingTime_hittingAfter (isStoppingTime_const ℱ N) fun _ k _ ↦ hbad_meas k
  let σ : ℕ → Ω → WithTop ℕ := fun N ω ↦ min (σ_env N ω) (σ_dr N ω)
  have hσ_dr_mono : ∀ ⦃N M : ℕ⦄, N ≤ M → ∀ ω, σ_dr N ω = ⊤ → σ_dr M ω = ⊤ := by
    intro N M hNM ω htop; by_contra hne; obtain ⟨_, hMk, hbad⟩ := hittingAfter_mem_of_ne_top hne
    have hlt_top : ((σ_dr M ω).untopA : WithTop ℕ) <
        hittingAfter (fun _ ↦ (N : WithTop ℕ)) (fun _ k ↦ badDrift k) ω := by
      change _ < σ_dr N ω; rw [htop]; exact WithTop.coe_lt_top _
    exact notMem_of_lt_hittingAfter (τ := fun _ ↦ (N : WithTop ℕ)) (P := fun _ k ↦ badDrift k)
      (WithTop.coe_le_coe.mpr (hNM.trans hMk)) hlt_top hbad
  have hσ_dr_prob : Tendsto (fun N : ℕ ↦ μ.real {ω | σ_dr N ω ≠ ⊤}) atTop (𝓝 0) := by
    have hanti : Antitone (fun N : ℕ ↦ {ω | σ_dr N ω ≠ ⊤}) := fun N M hNM ω hω htop ↦
      hω (hσ_dr_mono hNM ω htop)
    have hinter_null : μ (⋂ N : ℕ, {ω | σ_dr N ω ≠ ⊤}) = 0 := by
      refine measure_mono_null (t := {ω | ¬ ∃ N_0 : ℕ, ∀ n ≥ N_0,
        X n ω ∈ Set.Ioo 0 η → 0 ≤ F n ω + r n ω}) (fun ω hω ⟨N_0, hN_0⟩ ↦ ?_)
        (by rwa [ae_iff] at hdrift)
      obtain ⟨_, hk, hbad⟩ := hittingAfter_mem_of_ne_top (Set.mem_iInter.mp hω N_0)
      linarith [hN_0 _ hk ⟨hX_pos _ ω, hbad.1⟩, hbad.2]
    have hmeas_compl : ∀ N, NullMeasurableSet {ω | σ_dr N ω ≠ ⊤} μ := fun N ↦
      (measurableSet_stoppingTime_eq_top (hσ_dr_st N)).compl.nullMeasurableSet
    have hlim_enn := tendsto_measure_iInter_atTop hmeas_compl hanti ⟨0, measure_ne_top μ _⟩
    rw [hinter_null] at hlim_enn
    exact ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim_enn).congr fun _ ↦ rfl
  have hσ_comb_prob : Tendsto (fun N : ℕ ↦ μ.real {ω | σ N ω ≠ ⊤}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_)
      (by simpa only [add_zero] using hσ_prob.add hσ_dr_prob)
    have hsub : {ω | σ N ω ≠ ⊤} ⊆ {ω | σ_env N ω ≠ ⊤} ∪ {ω | σ_dr N ω ≠ ⊤} := fun ω hω ↦
      by_cases (fun h1 : σ_env N ω = ⊤ ↦ Or.inr fun h2 ↦ hω (min_eq_top.mpr ⟨h1, h2⟩)) Or.inl
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  let γ' : ℕ → Ω → ℝ := fun k ω ↦ if k = 0 then 0 else γ k ω
  have hγ'_adp : StronglyAdapted ℱ γ' := fun k ↦ by
    by_cases hk : k = 0 <;> simp [γ', hk, stronglyMeasurable_const, hγ_adp k]
  have hγ'_bdd : ∀ k, ∃ C, ∀ ω, |γ' k ω| ≤ C := fun k ↦ by
    by_cases hk : k = 0
    · exact ⟨0, fun ω ↦ by simp [γ', hk]⟩
    · exact ⟨c_u / (k : ℝ), fun ω ↦ by
        simp only [γ', hk, ↓reduceIte, abs_of_nonneg (hγ_nn k ω)]
        exact hγ_ub k (Nat.pos_of_ne_zero hk) ω⟩
  let d : ℕ → Ω → ℝ := fun k ω ↦ γ' k ω • ξ k ω
  have hd_L2 : ∀ k, MemLp (d k) 2 μ := fun k ↦ by
    obtain ⟨C, hC⟩ := hγ'_bdd k
    refine (hξ_L2 k).of_le_mul (c := Real.toNNReal (max C 0))
      (((hγ'_adp k).mono (ℱ.le k)).aestronglyMeasurable.smul (hξ_L2 k).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    dsimp only [d]; rw [Real.coe_toNNReal _ (le_max_right _ _), Real.norm_eq_abs, smul_eq_mul,
      abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hC ω).trans (le_max_left _ _)) (abs_nonneg _)
  refine ⟨σ, d, fun N ↦ (hσ_st N).min (hσ_dr_st N),
    fun N ω ↦ le_min (hσ_ge N ω) (le_hittingAfter (fun _ ↦ (N : WithTop ℕ)) _ ω),
    fun _ _ ↦ min_le_left _ _, fun N M hNM ω htop ↦ min_eq_top.mpr
      ⟨hσ_mono hNM ω (min_eq_top.mp htop).1, hσ_dr_mono hNM ω (min_eq_top.mp htop).2⟩,
    hσ_comb_prob, fun N k hNk ω hk_lt hXk ↦ ?_, hξ_md.smul_adapted_of_bdd hγ'_adp hγ'_bdd,
    hd_L2, fun k hk ω ↦ ?_, fun k hk ω ↦ ?_⟩
  · by_contra hlt
    exact notMem_of_lt_hittingAfter (τ := fun _ ↦ (N : WithTop ℕ)) (P := fun _ k ↦ badDrift k)
      (WithTop.coe_le_coe.mpr hNk) (hk_lt.trans_le (min_le_right _ _)) ⟨hXk, not_le.mp hlt⟩
  · have hk0 : k ≠ 0 := by omega
    simp only [d, γ', hk0, ↓reduceIte, smul_eq_mul]; linarith [hrec k ω]
  · have hk0 : k ≠ 0 := by omega
    simp only [d, γ', hk0, ↓reduceIte, smul_eq_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hγ_nn k ω) (hγ_ub k hk ω) 2) (sq_nonneg _)

private lemma renlund_conclude_from_first_entry [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {σ : ℕ → Ω → WithTop ℕ} {η xStar : ℝ} {𝒜 : Set Ω}
    (hX_adp : StronglyAdapted ℱ X) (hη_pos : 0 < η) (hdich : ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ X n ω) atTop (𝓝 0) ∨ ∀ y < xStar, ∀ᶠ n in atTop, y ≤ X n ω)
    (hσ_st : ∀ N : ℕ, IsStoppingTime ℱ (σ N))
    (hσ_prob : Tendsto (fun N : ℕ ↦ μ.real {ω | σ N ω ≠ ⊤}) atTop (𝓝 0))
    (hS : ∀ δ > 0, ∀ N ≥ 2, ∃ S : ℕ → Set Ω,
      (∀ j, MeasurableSet[ℱ (N + j)] (S j)) ∧ (∀ᵐ ω ∂μ, ω ∈ 𝒜 → ∃ j : ℕ, ω ∈ S j) ∧
      ∀ j : ℕ, ∀ B : Set Ω, MeasurableSet[ℱ (N + j)] B → B ⊆ S j →
        μ.real (B ∩ {ω | σ N ω = ⊤ ∧ ∀ n ≥ N, X n ω < η}) ≤ (δ / 2) * μ.real B) :
    μ (𝒜 ∩ {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)}) = 0 ∧
      μ (𝒜 ∩ {ω | ∀ y < xStar, ∀ᶠ n in atTop, y ≤ X n ω}) = μ 𝒜 := by
  classical
  have hmain_zero : μ (𝒜 ∩ {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)}) = 0 := by
    suffices hreal_zero : ∀ ε > 0, μ.real (𝒜 ∩ {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)}) ≤ ε by
      exact (measureReal_eq_zero_iff (h := measure_ne_top μ _)).mp (le_antisymm
        (le_of_forall_pos_le_add fun ε hε ↦ by simpa using hreal_zero ε hε) measureReal_nonneg)
    intro δ hδ
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hσ_prob.eventually (Iio_mem_nhds (half_pos hδ)))
    have hbound_N : ∀ N ≥ max N₁ 2, μ.real (𝒜 ∩ {ω | ∀ n ≥ N, X n ω < η}) ≤ δ := fun N hN_ge ↦ by
      have hσN_lt : μ.real {ω | σ N ω ≠ ⊤} < δ / 2 := hN₁ N ((le_max_left _ _).trans hN_ge)
      obtain ⟨Sj, hSj_meas, h𝒜_ae, hSj_escape⟩ := hS δ hδ N ((le_max_right _ _).trans hN_ge)
      let Bj (j : ℕ) : Set Ω := Sj j ∩ ⋂ l ∈ Finset.range j, (Sj l)ᶜ
      have hBj_meas : ∀ j, MeasurableSet[ℱ (N + j)] (Bj j) := fun j ↦
        (hSj_meas j).inter (Finset.measurableSet_biInter _ fun l hl ↦
          (ℱ.mono (Nat.add_le_add_left (Finset.mem_range.mp hl).le N) _ (hSj_meas l)).compl)
      have hBj_m0 : ∀ j, MeasurableSet (Bj j) := fun j ↦ ℱ.le (N + j) _ (hBj_meas j)
      have hBj_disj : Pairwise (Function.onFun Disjoint Bj) := fun i j hij ↦ by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact Set.disjoint_left.mpr fun ω hωi hωj ↦
            (Set.mem_iInter₂.mp hωj.2 i (Finset.mem_range.mpr hlt)) hωi.1
        · exact Disjoint.symm (Set.disjoint_left.mpr fun ω hωj hωi ↦
            (Set.mem_iInter₂.mp hωi.2 j (Finset.mem_range.mpr hgt)) hωj.1)
      let Z_bad : Set Ω := {ω | ¬ (ω ∈ 𝒜 → ∃ j : ℕ, ω ∈ Sj j)}
      have hZ_real : μ.real Z_bad = 0 := by
        simp [Measure.real, show μ Z_bad = 0 by rwa [ae_iff] at h𝒜_ae]
      let E_N : Set Ω := {ω | σ N ω = ⊤ ∧ ∀ n ≥ N, X n ω < η}
      have hEN_m0 : MeasurableSet E_N := by
        change MeasurableSet ({ω | σ N ω = ⊤} ∩ {ω | ∀ n ≥ N, X n ω < η})
        refine (measurableSet_stoppingTime_eq_top (hσ_st N)).inter ?_
        rw [show {ω | ∀ n ≥ N, X n ω < η} =
          ⋂ n : ℕ, if N ≤ n then {ω | X n ω < η} else Set.univ by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
            exact ⟨fun h n ↦ by by_cases hNn : N ≤ n <;> simp [hNn, h n],
              fun h n hNn ↦ by simpa [hNn] using h n⟩]
        exact MeasurableSet.iInter fun n ↦ by
          by_cases hNn : N ≤ n
          · simp only [hNn, ↓reduceIte]
            exact ℱ.le n _ (measurableSet_lt (hX_adp n).measurable measurable_const)
          · simp [hNn]
      have hfin_union : ∀ m : ℕ, μ.real ((⋃ j ∈ Finset.range m, Bj j) ∩ E_N) ≤ δ / 2 := fun m ↦ by
        rw [show (⋃ j ∈ Finset.range m, Bj j) ∩ E_N = ⋃ j ∈ Finset.range m, (Bj j ∩ E_N) by
          ext ω; simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_range]
          exact ⟨fun ⟨⟨j, hj, hB⟩, hE⟩ ↦ ⟨j, hj, hB, hE⟩,
            fun ⟨j, hj, hB, hE⟩ ↦ ⟨⟨j, hj, hB⟩, hE⟩⟩]
        have hdisj_EN : Set.PairwiseDisjoint (↑(Finset.range m)) (fun j ↦ Bj j ∩ E_N) :=
          fun i _ j _ hij ↦ (hBj_disj hij).mono Set.inter_subset_left Set.inter_subset_left
        rw [measureReal_biUnion_finset hdisj_EN (fun j _ ↦ (hBj_m0 j).inter hEN_m0)]
        calc ∑ j ∈ Finset.range m, μ.real (Bj j ∩ E_N)
            ≤ ∑ j ∈ Finset.range m, (δ / 2) * μ.real (Bj j) :=
              Finset.sum_le_sum fun j _ ↦ hSj_escape j (Bj j) (hBj_meas j) Set.inter_subset_left
          _ = (δ / 2) * μ.real (⋃ j ∈ Finset.range m, Bj j) := by
              rw [← Finset.mul_sum,
                measureReal_biUnion_finset (fun i _ j _ hij ↦ hBj_disj hij) (fun j _ ↦ hBj_m0 j)]
          _ ≤ δ / 2 := by
              simpa only [mul_one] using mul_le_mul_of_nonneg_left
                ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) (by positivity)
      have hlim_u : Tendsto (fun m : ℕ ↦ μ.real ((⋃ j ∈ Finset.range m, Bj j) ∩ E_N)) atTop
          (𝓝 (μ.real ((⋃ j : ℕ, Bj j) ∩ E_N))) := by
        rw [show (⋃ j : ℕ, Bj j) ∩ E_N = ⋃ m : ℕ, (⋃ j ∈ Finset.range m, Bj j) ∩ E_N by
          ext ω; simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_range]
          exact ⟨fun ⟨⟨j, hj⟩, hE⟩ ↦ ⟨j + 1, ⟨j, Nat.lt_succ_self j, hj⟩, hE⟩,
            fun ⟨_, ⟨j, _, hj⟩, hE⟩ ↦ ⟨⟨j, hj⟩, hE⟩⟩]
        refine tendsto_measureReal_iUnion (μ := μ) fun m n hmn ω ⟨h1, h2⟩ ↦ ?_
        simp only [Set.mem_iUnion, Finset.mem_range] at h1; obtain ⟨j, hj, hωj⟩ := h1
        exact ⟨Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (hj.trans_le hmn), hωj⟩, h2⟩
      have hinf_u : μ.real ((⋃ j : ℕ, Bj j) ∩ E_N) ≤ δ / 2 :=
        le_of_tendsto hlim_u (Eventually.of_forall hfin_union)
      have hsplit : 𝒜 ∩ {ω | ∀ n ≥ N, X n ω < η} ⊆
          (((⋃ j : ℕ, Bj j) ∩ E_N) ∪ {ω | σ N ω ≠ ⊤}) ∪ Z_bad := fun ω ⟨hA, hXlt⟩ ↦ by
        by_cases hZ : ω ∈ Z_bad
        · exact Or.inr hZ
        · have hex : ∃ j : ℕ, ω ∈ Sj j := (not_not.mp hZ) hA
          have hmem_u : ω ∈ ⋃ j : ℕ, Bj j := Set.mem_iUnion.mpr ⟨Nat.find hex, Nat.find_spec hex,
            Set.mem_iInter₂.mpr fun l hl ↦ Nat.find_min hex (Finset.mem_range.mp hl)⟩
          exact Or.inl (by_cases (fun htop : σ N ω = ⊤ ↦ Or.inl ⟨hmem_u, htop, hXlt⟩) Or.inr)
      exact ((measureReal_mono hsplit).trans (measureReal_union_le _ _)).trans
        ((add_le_add ((measureReal_union_le _ _).trans (add_le_add hinf_u hσN_lt.le))
          hZ_real.le).trans_eq (by ring))
    let K₀ := max N₁ 2; let FN (k : ℕ) : Set Ω := 𝒜 ∩ {ω | ∀ n ≥ K₀ + k, X n ω < η}
    have hsub_lim : 𝒜 ∩ {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)} ⊆ ⋃ k : ℕ, FN k := by
      intro ω ⟨hA, h0⟩
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (h0.eventually (Iio_mem_nhds hη_pos))
      exact Set.mem_iUnion.mpr ⟨M₀, hA, fun n hn ↦ hM₀ n (by omega)⟩
    have hlim_FN := tendsto_measureReal_iUnion (μ := μ) (s := FN) fun i j hij ω ⟨hA, hXlt⟩ ↦
      ⟨hA, fun n hn ↦ hXlt n ((Nat.add_le_add_left hij K₀).trans hn)⟩
    exact (measureReal_mono hsub_lim).trans (le_of_tendsto hlim_FN
      (Eventually.of_forall fun k ↦ hbound_N (K₀ + k) (Nat.le_add_right K₀ k)))
  refine ⟨hmain_zero, measure_eq_measure_of_null_sdiff Set.inter_subset_left ?_⟩
  refine measure_mono_null (t := (𝒜 ∩ {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)}) ∪
    {ω | ¬ (Tendsto (fun n ↦ X n ω) atTop (𝓝 0) ∨ ∀ y < xStar, ∀ᶠ n in atTop, y ≤ X n ω)})
    (fun ω ⟨hA, hnot⟩ ↦ ?_) (measure_union_null hmain_zero (by rwa [ae_iff] at hdich))
  by_cases hd_ω : Tendsto (fun n ↦ X n ω) atTop (𝓝 0) ∨ ∀ y < xStar, ∀ᶠ n in atTop, y ≤ X n ω
  · exact hd_ω.elim (fun h0 ↦ Or.inl ⟨hA, h0⟩) (fun hhi ↦ absurd ⟨hA, hhi⟩ hnot)
  · exact Or.inr hd_ω

/-- **Pemantle–Renlund Trap Escape under Stopped Conditional-Variance Envelopes**: for a positive
strongly adapted recurrence `X (n + 1) - X n = γ n * (F n + ξ n + r n)` with `0 ≤ γ n ≤ c_u / n`,
`L²` martingale difference `ξ`, dichotomy toward `0` or `[xStar, ∞)`, eventually nonnegative drift
on `(0, η)`, and stopped conditional-variance envelope `X k * (K_r * √(X k) + K_ε * ε_env N)` up to
stopping times `σ_env N` with `μ.real {σ_env N ≠ ⊤} → 0`, `X` cannot converge to `0` on
`renlundEscapeEvent X ε_env K_r K_ε`. -/
theorem renlund_trap_escape_of_stopped_variance [IsProbabilityMeasure μ]
    {X γ F ξ r ε_env : ℕ → Ω → ℝ} {σ_env : ℕ → Ω → WithTop ℕ} {c_u K_r K_ε η xStar : ℝ}
    (hX_adp : StronglyAdapted ℱ X) (hγ_adp : StronglyAdapted ℱ γ) (hF_adp : StronglyAdapted ℱ F)
    (hr_adp : StronglyAdapted ℱ r) (hε_adp : StronglyAdapted ℱ ε_env)
    (hrec : ∀ n ω, X (n + 1) ω - X n ω = γ n ω * (F n ω + ξ n ω + r n ω))
    (hX_pos : ∀ n ω, 0 < X n ω) (hc_u : 0 < c_u) (hγ_nn : ∀ n ω, 0 ≤ γ n ω)
    (hγ_ub : ∀ n ≥ 1, ∀ ω, γ n ω ≤ c_u / (n : ℝ)) (hξ_md : IsMartingaleDifference ξ ℱ μ)
    (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ) (hKr : 0 ≤ K_r) (hKε : 0 ≤ K_ε) (hε_nn : ∀ n ω, 0 ≤ ε_env n ω)
    (hη_pos : 0 < η) (hη_lt : η < xStar) (hdich : ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ X n ω) atTop (𝓝 0) ∨ ∀ y < xStar, ∀ᶠ n in atTop, y ≤ X n ω)
    (hdrift : ∀ᵐ ω ∂μ, ∃ N_0 : ℕ, ∀ n ≥ N_0, X n ω ∈ Set.Ioo 0 η → 0 ≤ F n ω + r n ω)
    (hσ_st : ∀ N : ℕ, IsStoppingTime ℱ (σ_env N)) (hσ_ge : ∀ (N : ℕ) ω, (N : WithTop ℕ) ≤ σ_env N ω)
    (hσ_mono : ∀ ⦃N M : ℕ⦄, N ≤ M → ∀ ω, σ_env N ω = ⊤ → σ_env M ω = ⊤)
    (hσ_prob : Tendsto (fun N : ℕ ↦ μ.real {ω | σ_env N ω ≠ ⊤}) atTop (𝓝 0))
    (hvar : ∀ (N k : ℕ), N ≤ k → ∀ᵐ ω ∂μ, (k : WithTop ℕ) < σ_env N ω → X k ω < η →
      μ[fun ω' ↦ (ξ k ω') ^ 2 | ℱ k] ω ≤ X k ω * (K_r * Real.sqrt (X k ω) + K_ε * ε_env N ω)) :
    μ (renlundEscapeEvent X ε_env K_r K_ε ∩ {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)}) = 0 ∧
      μ (renlundEscapeEvent X ε_env K_r K_ε ∩ {ω | ∀ y < xStar, ∀ᶠ n in atTop, y ≤ X n ω}) =
        μ (renlundEscapeEvent X ε_env K_r K_ε) := by
  obtain ⟨σ, d, hσ_comb_st, hσ_comb_ge, hσ_le_env, hσ_comb_mono, hσ_comb_prob, hdrift_σ,
    hd_md, hd_L2, hrec_d, hd_sq_le⟩ :=
    renlund_combine_stopping_and_noise hX_adp hγ_adp hF_adp hr_adp hrec hX_pos hγ_nn hγ_ub
      hξ_md hξ_L2 hdrift hσ_st hσ_ge hσ_mono hσ_prob
  let c_a : ℝ := 1 / (16 * c_u ^ 2); have hc_a_pos : 0 < c_a := by positivity
  refine renlund_conclude_from_first_entry hX_adp hη_pos hdich hσ_comb_st hσ_comb_prob
    fun δ hδ N hN2 ↦ ?_
  let Sj (j : ℕ) : Set Ω :=
    {ω | (4 / (c_a * δ)) * (2 * K_r * Real.sqrt (X (N + j) ω) + K_ε * ε_env (N + j) ω) ≤
      X (N + j) ω * (((N + j : ℕ) : ℝ) - 1)}
  have hSj_meas : ∀ j, MeasurableSet[ℱ (N + j)] (Sj j) := fun j ↦ measurableSet_le
    (measurable_const.mul ((measurable_const.mul
      (Real.continuous_sqrt.measurable.comp (hX_adp (N + j)).measurable)).add
      (measurable_const.mul (hε_adp (N + j)).measurable)))
    ((hX_adp (N + j)).measurable.mul measurable_const)
  refine ⟨Sj, hSj_meas, ae_of_all _ fun ω hω ↦ ?_, fun j B hB_meas hB_sub ↦ ?_⟩
  · obtain ⟨n, hn_ge, hn_snr⟩ := (frequently_atTop.mp (hω (4 / (c_a * δ)))) N
    exact ⟨n - N, by dsimp only [Sj]; rw [Nat.add_sub_of_le hn_ge]; exact hn_snr⟩
  · have hsub_j : B ∩ {ω | σ N ω = ⊤ ∧ ∀ n ≥ N, X n ω < η} ⊆
        B ∩ {ω | σ (N + j) ω = ⊤ ∧ ∀ n ≥ N + j, X n ω < η} :=
      fun ω ⟨hB, hσtop, hXlt⟩ ↦ ⟨hB, hσ_comb_mono (Nat.le_add_right N j) ω hσtop,
        fun n hn ↦ hXlt n ((Nat.le_add_right N j).trans hn)⟩
    have hvar_zero : ∀ k ≥ N + j, ∀ᵐ ω ∂μ, (k : WithTop ℕ) < σ_env (N + j) ω → X k ω < η →
        μ[fun ω' ↦ (ξ k ω') ^ 2 | ℱ k] ω ≤
          X k ω * (K_r * Real.sqrt (X k ω) + K_ε * ε_env (N + j) ω) +
            (0 : ℝ) * ((k : ℝ) ^ (1 - (1 / 2 : ℝ))) * (X k ω) ^ (2 - (1 / 4 : ℝ)) := by
      intro k hk; filter_upwards [hvar (N + j) k hk] with ω hv h1 h2
      simpa only [zero_mul, add_zero] using hv h1 h2
    refine (measureReal_mono hsub_j).trans ((renlund_doubling_escape_le (σ_env := σ_env) (σ := σ)
      (M := N + j) (K_p := 0) (β := 1 / 2) (p := 1 / 4) (q1 := δ / 4) (q2 := 0) hX_adp hε_adp
      (fun k hk ↦ hrec_d k (by omega)) hX_pos hc_u hγ_nn hd_md hd_L2
      (fun k hk ↦ hd_sq_le k (by omega)) hξ_L2 hKr hKε le_rfl hε_nn
      (by norm_num) (by norm_num) (by norm_num) hη_lt hdich (hσ_comb_st (N + j))
      (hσ_comb_ge (N + j)) (hσ_le_env (N + j)) (fun k hk ↦ hdrift_σ (N + j) k hk)
      hvar_zero (by omega) hB_meas (by positivity) le_rfl
      (fun ω hω _ ↦ ?_) (fun _ _ ↦ by simp)).trans_eq (by ring))
    have hpos : 0 < c_a * δ := mul_pos hc_a_pos hδ
    have hmul := mul_le_mul_of_nonneg_left (hB_sub hω)
      ((div_pos hpos (by norm_num : (0 : ℝ) < 4)).le)
    rw [show c_a * δ / 4 * (4 / (c_a * δ) *
      (2 * K_r * Real.sqrt (X (N + j) ω) + K_ε * ε_env (N + j) ω)) =
      2 * K_r * Real.sqrt (X (N + j) ω) + K_ε * ε_env (N + j) ω by field_simp [hpos.ne']] at hmul
    exact hmul.trans_eq (by dsimp only [c_a]; ring)

/-- **Pemantle–Renlund Unstable-Zero Trap-Escape Theorem (Antitone Noise-Scale Version)**:
when `ε : ℕ → Ω → ℝ` is nonnegative, `ℱ`-strongly adapted, and samplewise antitone, and
`μ[(ξ n)² | ℱ n] ≤ᵐ[μ] X n * (K_r * √(X n) + K_ε * ε n)` with eventually nonnegative drift on
`(0, η)`, `X` escapes `0` almost everywhere on `renlundEscapeEvent X ε K_r K_ε`. -/
theorem renlund_trap_escape_of_antitone [IsProbabilityMeasure μ]
    {X γ F ξ r ε : ℕ → Ω → ℝ} {c_u K_r K_ε η xStar : ℝ}
    (hX_adp : StronglyAdapted ℱ X) (hγ_adp : StronglyAdapted ℱ γ) (hF_adp : StronglyAdapted ℱ F)
    (hr_adp : StronglyAdapted ℱ r) (hε_adp : StronglyAdapted ℱ ε)
    (hrec : ∀ n ω, X (n + 1) ω - X n ω = γ n ω * (F n ω + ξ n ω + r n ω))
    (hX_pos : ∀ n ω, 0 < X n ω) (hc_u : 0 < c_u) (hγ_nn : ∀ n ω, 0 ≤ γ n ω)
    (hγ_ub : ∀ n ≥ 1, ∀ ω, γ n ω ≤ c_u / (n : ℝ)) (hξ_md : IsMartingaleDifference ξ ℱ μ)
    (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ) (hKr : 0 ≤ K_r) (hKε : 0 ≤ K_ε) (hε_nn : ∀ n ω, 0 ≤ ε n ω)
    (hε_anti : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ ω, ε n ω ≤ ε m ω) (hη_pos : 0 < η) (hη_lt : η < xStar)
    (hdich : ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ X n ω) atTop (𝓝 0) ∨ ∀ y < xStar, ∀ᶠ n in atTop, y ≤ X n ω)
    (hdrift : ∀ᵐ ω ∂μ, ∃ N_0 : ℕ, ∀ n ≥ N_0, X n ω ∈ Set.Ioo 0 η → 0 ≤ F n ω + r n ω)
    (hvar : ∀ n : ℕ, μ[fun ω' ↦ (ξ n ω') ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ X n ω * (K_r * Real.sqrt (X n ω) + K_ε * ε n ω)) :
    μ (renlundEscapeEvent X ε K_r K_ε ∩ {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)}) = 0 ∧
      μ (renlundEscapeEvent X ε K_r K_ε ∩ {ω | ∀ y < xStar, ∀ᶠ n in atTop, y ≤ X n ω}) =
        μ (renlundEscapeEvent X ε K_r K_ε) := by
  refine renlund_trap_escape_of_stopped_variance hX_adp hγ_adp hF_adp hr_adp hε_adp hrec hX_pos
    hc_u hγ_nn hγ_ub hξ_md hξ_L2 hKr hKε hε_nn hη_pos hη_lt hdich hdrift
    (σ_env := fun _ _ ↦ ⊤) (fun _ _ ↦ by simp) (fun _ _ ↦ le_top) (fun _ _ _ _ _ ↦ rfl)
    (by simp) (fun N k hNk ↦ ?_)
  filter_upwards [hvar k] with ω hv _ _
  exact hv.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left (hε_anti hNk ω) hKε) _) (hX_pos k ω).le)

/-- **Pemantle–Renlund Trap Escape under Fractional Power-Growth Conditional Variance
(Event-Localized)**: if on `{k < σ_env N ∧ X k < η}` (`N ≤ k`) we have
`μ[(ξ k)² | ℱ k] ≤ K_r * (X k)^(3/2) + K_p * k^(1 - β) * (X k)^(2 - p)` for `0 < β` and
`0 < p < 1 / 2` with `μ.real {σ_env N ≠ ⊤} → 0`, then `X` escapes `0` almost everywhere on
`renlundRpowEscapeEvent X p β K_r K_p`. -/
theorem renlund_trap_escape_of_rpow_event [IsProbabilityMeasure μ]
    {X γ F ξ r : ℕ → Ω → ℝ} {σ_env : ℕ → Ω → WithTop ℕ} {c_u K_r K_p β p η xStar : ℝ}
    (hX_adp : StronglyAdapted ℱ X) (hγ_adp : StronglyAdapted ℱ γ)
    (hF_adp : StronglyAdapted ℱ F) (hr_adp : StronglyAdapted ℱ r)
    (hrec : ∀ n ω, X (n + 1) ω - X n ω = γ n ω * (F n ω + ξ n ω + r n ω))
    (hX_pos : ∀ n ω, 0 < X n ω) (hc_u : 0 < c_u) (hγ_nn : ∀ n ω, 0 ≤ γ n ω)
    (hγ_ub : ∀ n ≥ 1, ∀ ω, γ n ω ≤ c_u / (n : ℝ)) (hξ_md : IsMartingaleDifference ξ ℱ μ)
    (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ) (hKr : 0 ≤ K_r) (hKp : 0 ≤ K_p)
    (hβ : 0 < β) (hp0 : 0 < p) (hp_half : p < 1 / 2) (hη_pos : 0 < η) (hη_lt : η < xStar)
    (hdich : ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ X n ω) atTop (𝓝 0) ∨ ∀ y < xStar, ∀ᶠ n in atTop, y ≤ X n ω)
    (hdrift : ∀ᵐ ω ∂μ, ∃ N_0 : ℕ, ∀ n ≥ N_0, X n ω ∈ Set.Ioo 0 η → 0 ≤ F n ω + r n ω)
    (hσ_st : ∀ N : ℕ, IsStoppingTime ℱ (σ_env N)) (hσ_ge : ∀ (N : ℕ) ω, (N : WithTop ℕ) ≤ σ_env N ω)
    (hσ_mono : ∀ ⦃N M : ℕ⦄, N ≤ M → ∀ ω, σ_env N ω = ⊤ → σ_env M ω = ⊤)
    (hσ_prob : Tendsto (fun N : ℕ ↦ μ.real {ω | σ_env N ω ≠ ⊤}) atTop (𝓝 0))
    (hvar : ∀ (N k : ℕ), N ≤ k → ∀ᵐ ω ∂μ, (k : WithTop ℕ) < σ_env N ω → X k ω < η →
      μ[fun ω' ↦ (ξ k ω') ^ 2 | ℱ k] ω ≤
        K_r * (X k ω) ^ ((3 : ℝ) / 2) + K_p * ((k : ℝ) ^ (1 - β)) * (X k ω) ^ (2 - p)) :
    μ (renlundRpowEscapeEvent X p β K_r K_p ∩ {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)}) = 0 ∧
      μ (renlundRpowEscapeEvent X p β K_r K_p ∩ {ω | ∀ y < xStar, ∀ᶠ n in atTop, y ≤ X n ω}) =
        μ (renlundRpowEscapeEvent X p β K_r K_p) := by
  obtain ⟨σ, d, hσ_comb_st, hσ_comb_ge, hσ_le_env, hσ_comb_mono, hσ_comb_prob, hdrift_σ,
    hd_md, hd_L2, hrec_d, hd_sq_le⟩ :=
    renlund_combine_stopping_and_noise hX_adp hγ_adp hF_adp hr_adp hrec hX_pos hγ_nn hγ_ub
      hξ_md hξ_L2 hdrift hσ_st hσ_ge hσ_mono hσ_prob
  let c_a : ℝ := 1 / (16 * c_u ^ 2); have hc_a_pos : 0 < c_a := by positivity
  let r_p : ℝ := (4 : ℝ) ^ (-p)
  have hrp_lt1 : r_p < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1_sub_rp : 0 < 1 - r_p := by linarith
  have hvar_std : ∀ (N k : ℕ), N ≤ k → ∀ᵐ ω ∂μ, (k : WithTop ℕ) < σ_env N ω → X k ω < η →
      μ[fun ω' ↦ (ξ k ω') ^ 2 | ℱ k] ω ≤
        X k ω * (K_r * Real.sqrt (X k ω) + (0 : ℝ) * (0 : ℕ → Ω → ℝ) N ω) +
          K_p * ((k : ℝ) ^ (1 - β)) * (X k ω) ^ (2 - p) := by
    intro N k hNk; filter_upwards [hvar N k hNk] with ω hv h1 h2
    refine (hv h1 h2).trans_eq ?_
    rw [show (X k ω) ^ ((3 : ℝ) / 2) = X k ω * Real.sqrt (X k ω) by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
        Real.rpow_add (hX_pos k ω), Real.rpow_one]]
    simp only [Pi.zero_apply, mul_zero, add_zero]; ring
  refine renlund_conclude_from_first_entry (𝒜 := renlundRpowEscapeEvent X p β K_r K_p)
    hX_adp hη_pos hdich hσ_comb_st hσ_comb_prob fun δ hδ N hN2 ↦ ?_
  let q1 : ℝ := δ / 8; let q2 : ℝ := (1 - r_p) * (δ / 4)
  have hq1_pos : 0 < q1 := by positivity
  have hq2_pos : 0 < q2 := mul_pos h1_sub_rp (by positivity)
  let c1 : ℝ := q1 * c_a / 2
  let c2 : ℝ := q2 * (β * (1 / (4 * c_u ^ 2))) / (4 : ℝ) ^ (2 - p)
  have hc1_pos : 0 < c1 := by positivity
  have hc2_pos : 0 < c2 := by positivity
  let ε₀ : ℝ := min c1 c2
  have hε₀_pos : 0 < ε₀ := lt_min hc1_pos hc2_pos
  let Sj (j : ℕ) : Set Ω :=
    {ω | K_r / (Real.sqrt (X (N + j) ω) * (((N + j : ℕ) : ℝ) - 1)) ≤ c1 ∧
      K_p / ((X (N + j) ω) ^ p * (((N + j : ℕ) : ℝ) - 1) ^ β) ≤ c2}
  have hSj_meas : ∀ j, MeasurableSet[ℱ (N + j)] (Sj j) := fun j ↦
    (measurableSet_le
      (measurable_const.div
        (((Real.continuous_sqrt.measurable.comp (hX_adp (N + j)).measurable)).mul measurable_const))
      measurable_const).inter
      (measurableSet_le
        (measurable_const.div
          (((Real.continuous_rpow_const hp0.le).measurable.comp (hX_adp (N + j)).measurable).mul
            measurable_const))
        measurable_const)
  refine ⟨Sj, hSj_meas, ae_of_all _ fun ω hω ↦ ?_, fun j B hB_meas hB_sub ↦ ?_⟩
  · obtain ⟨n, hn_ge, _, hsum_le⟩ := frequently_atTop.mp (hω ε₀ hε₀_pos) N
    have hn2 : 2 ≤ n := hN2.trans hn_ge
    have hn1_pos : 0 < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
      linarith
    have hd1_nn : 0 ≤ K_r / (Real.sqrt (X n ω) * ((n : ℝ) - 1)) :=
      div_nonneg hKr (mul_nonneg (Real.sqrt_nonneg _) hn1_pos.le)
    have hd2_nn : 0 ≤ K_p / ((X n ω) ^ p * ((n : ℝ) - 1) ^ β) :=
      div_nonneg hKp (mul_nonneg (Real.rpow_nonneg (hX_pos n ω).le p)
        (Real.rpow_nonneg hn1_pos.le β))
    exact ⟨n - N, by
      dsimp only [Sj]; rw [Nat.add_sub_of_le hn_ge]
      exact ⟨by linarith [min_le_left c1 c2], by linarith [min_le_right c1 c2]⟩⟩
  · have hsub_j : B ∩ {ω | σ N ω = ⊤ ∧ ∀ n ≥ N, X n ω < η} ⊆
        B ∩ {ω | σ (N + j) ω = ⊤ ∧ ∀ n ≥ N + j, X n ω < η} :=
      fun ω ⟨hB, hσtop, hXlt⟩ ↦ ⟨hB, hσ_comb_mono (Nat.le_add_right N j) ω hσtop,
        fun n hn ↦ hXlt n ((Nat.le_add_right N j).trans hn)⟩
    refine (measureReal_mono hsub_j).trans ((renlund_doubling_escape_le (σ_env := σ_env) (σ := σ)
      (M := N + j) (ε_env := 0) (K_ε := 0) (q1 := q1) (q2 := q2)
      hX_adp (fun _ ↦ stronglyMeasurable_zero) (fun k hk ↦ hrec_d k (by omega)) hX_pos hc_u
      hγ_nn hd_md hd_L2 (fun k hk ↦ hd_sq_le k (by omega)) hξ_L2 hKr le_rfl hKp
      (fun _ _ ↦ le_rfl) hβ hp0 hp_half hη_lt hdich (hσ_comb_st (N + j))
      (hσ_comb_ge (N + j)) (hσ_le_env (N + j)) (fun k hk ↦ hdrift_σ (N + j) k hk)
      (fun k hk ↦ hvar_std (N + j) k hk) (by omega) hB_meas hq1_pos.le hq2_pos.le
      (fun ω hω _ ↦ ?_) (fun ω hω ↦ ?_)).trans_eq ?_)
    · have hXpos : 0 < X (N + j) ω := hX_pos (N + j) ω
      have hm1_pos : 0 < ((N + j : ℕ) : ℝ) - 1 := by
        have : (2 : ℝ) ≤ ((N + j : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
        linarith
      have hden1_pos : 0 < Real.sqrt (X (N + j) ω) * (((N + j : ℕ) : ℝ) - 1) :=
        mul_pos (Real.sqrt_pos.mpr hXpos) hm1_pos
      have hKr_le := (div_le_iff₀ hden1_pos).mp (hB_sub hω).1
      have hmul :=
        mul_le_mul_of_nonneg_left hKr_le (mul_pos zero_lt_two (Real.sqrt_pos.mpr hXpos)).le
      simp only [Pi.zero_apply, mul_zero, add_zero]
      refine (by ring_nf; exact le_rfl : 2 * K_r * Real.sqrt (X (N + j) ω) ≤
        2 * Real.sqrt (X (N + j) ω) * K_r).trans (hmul.trans_eq ?_)
      dsimp only [c1]
      rw [show 2 * Real.sqrt (X (N + j) ω) *
          (q1 * c_a / 2 * (Real.sqrt (X (N + j) ω) * (((N + j : ℕ) : ℝ) - 1))) =
        q1 * (c_a * (Real.sqrt (X (N + j) ω) ^ 2) * (((N + j : ℕ) : ℝ) - 1)) by ring,
        Real.sq_sqrt hXpos.le]
    · have hXpos : 0 < X (N + j) ω := hX_pos (N + j) ω
      have hm1_pos : 0 < ((N + j : ℕ) : ℝ) - 1 := by
        have : (2 : ℝ) ≤ ((N + j : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
        linarith
      have hden2_pos : 0 < (X (N + j) ω) ^ p * (((N + j : ℕ) : ℝ) - 1) ^ β :=
        mul_pos (Real.rpow_pos_of_pos hXpos p) (Real.rpow_pos_of_pos hm1_pos β)
      have hKp_le := (div_le_iff₀ hden2_pos).mp (hB_sub hω).2
      have h4_pos : 0 < (4 : ℝ) ^ (2 - p) := Real.rpow_pos_of_pos (by norm_num) _
      have hmul := mul_le_mul_of_nonneg_left hKp_le h4_pos.le
      refine hmul.trans_eq ?_
      dsimp only [c2]; field_simp [h4_pos.ne']
    · dsimp only [q1, q2]; rw [← mul_assoc, inv_mul_cancel₀ h1_sub_rp.ne', one_mul]; ring

/-- **Pemantle–Renlund Trap Escape under Fractional Power-Growth Conditional Variance**: if on
`{k < σ_env N ∧ X k < η}` (`N ≤ k`) we have `μ[(ξ k)² | ℱ k] ≤ K_r * (X k)^(3/2) +
K_p * k^(1 - β) * (X k)^(2 - p)` for `0 < β` and `0 < p < 1 / 2` with `μ.real {σ_env N ≠ ⊤} → 0`,
and almost surely both `√(X n) * (n - 1) → ∞` and `(X n)^p * (n - 1)^β → ∞`, then `μ {X → 0} = 0`
and almost surely `liminf X ≥ xStar`. -/
theorem renlund_trap_escape_of_rpow_variance [IsProbabilityMeasure μ]
    {X γ F ξ r : ℕ → Ω → ℝ} {σ_env : ℕ → Ω → WithTop ℕ} {c_u K_r K_p β p η xStar : ℝ}
    (hX_adp : StronglyAdapted ℱ X) (hγ_adp : StronglyAdapted ℱ γ)
    (hF_adp : StronglyAdapted ℱ F) (hr_adp : StronglyAdapted ℱ r)
    (hrec : ∀ n ω, X (n + 1) ω - X n ω = γ n ω * (F n ω + ξ n ω + r n ω))
    (hX_pos : ∀ n ω, 0 < X n ω) (hc_u : 0 < c_u) (hγ_nn : ∀ n ω, 0 ≤ γ n ω)
    (hγ_ub : ∀ n ≥ 1, ∀ ω, γ n ω ≤ c_u / (n : ℝ)) (hξ_md : IsMartingaleDifference ξ ℱ μ)
    (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ) (hKr : 0 ≤ K_r) (hKp : 0 ≤ K_p)
    (hβ : 0 < β) (hp0 : 0 < p) (hp_half : p < 1 / 2) (hη_pos : 0 < η) (hη_lt : η < xStar)
    (hdich : ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ X n ω) atTop (𝓝 0) ∨ ∀ y < xStar, ∀ᶠ n in atTop, y ≤ X n ω)
    (hdrift : ∀ᵐ ω ∂μ, ∃ N_0 : ℕ, ∀ n ≥ N_0, X n ω ∈ Set.Ioo 0 η → 0 ≤ F n ω + r n ω)
    (hσ_st : ∀ N : ℕ, IsStoppingTime ℱ (σ_env N)) (hσ_ge : ∀ (N : ℕ) ω, (N : WithTop ℕ) ≤ σ_env N ω)
    (hσ_mono : ∀ ⦃N M : ℕ⦄, N ≤ M → ∀ ω, σ_env N ω = ⊤ → σ_env M ω = ⊤)
    (hσ_prob : Tendsto (fun N : ℕ ↦ μ.real {ω | σ_env N ω ≠ ⊤}) atTop (𝓝 0))
    (hvar : ∀ (N k : ℕ), N ≤ k → ∀ᵐ ω ∂μ, (k : WithTop ℕ) < σ_env N ω → X k ω < η →
      μ[fun ω' ↦ (ξ k ω') ^ 2 | ℱ k] ω ≤
        K_r * (X k ω) ^ ((3 : ℝ) / 2) + K_p * ((k : ℝ) ^ (1 - β)) * (X k ω) ^ (2 - p))
    (hsnr_sqrt : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ Real.sqrt (X n ω) * ((n : ℝ) - 1)) atTop atTop)
    (hsnr_rpow : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ (X n ω) ^ p * ((n : ℝ) - 1) ^ β) atTop atTop) :
    μ {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)} = 0 ∧
      ∀ᵐ ω ∂μ, ∀ y < xStar, ∀ᶠ n in atTop, y ≤ X n ω := by
  have hev := renlund_trap_escape_of_rpow_event hX_adp hγ_adp hF_adp hr_adp hrec hX_pos hc_u
    hγ_nn hγ_ub hξ_md hξ_L2 hKr hKp hβ hp0 hp_half hη_pos hη_lt hdich hdrift
    hσ_st hσ_ge hσ_mono hσ_prob hvar
  have hae_mem : ∀ᵐ ω ∂μ, ω ∈ renlundRpowEscapeEvent X p β K_r K_p := by
    filter_upwards [hsnr_sqrt, hsnr_rpow] with ω h1 h2
    rw [mem_renlundRpowEscapeEvent_iff]; intro ε hε
    have ht1 : Tendsto (fun n : ℕ ↦ K_r / (Real.sqrt (X n ω) * ((n : ℝ) - 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.div_atTop h1
    have ht2 : Tendsto (fun n : ℕ ↦ K_p / ((X n ω) ^ p * ((n : ℝ) - 1) ^ β)) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.div_atTop h2
    have ht : Tendsto (fun n : ℕ ↦ K_r / (Real.sqrt (X n ω) * ((n : ℝ) - 1)) +
        K_p / ((X n ω) ^ p * ((n : ℝ) - 1) ^ β)) atTop (𝓝 0) := by
      simpa only [add_zero] using ht1.add ht2
    exact (((eventually_ge_atTop 2).and (ht.eventually (Iic_mem_nhds hε))).frequently)
  have h0 : μ {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)} = 0 := by
    refine measure_mono_null (t := (renlundRpowEscapeEvent X p β K_r K_p ∩
      {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)}) ∪ (renlundRpowEscapeEvent X p β K_r K_p)ᶜ)
      (fun ω hω ↦ by_cases (fun hm : ω ∈ renlundRpowEscapeEvent X p β K_r K_p ↦ Or.inl ⟨hm, hω⟩)
        Or.inr) (measure_union_null hev.1 (ae_iff.mp hae_mem))
  have hnot0_ae : ∀ᵐ ω ∂μ, ¬ Tendsto (fun n ↦ X n ω) atTop (𝓝 0) :=
    ae_iff.mpr (by simpa only [Set.compl_ofPred, not_not] using h0)
  refine ⟨h0, ?_⟩
  filter_upwards [hdich, hnot0_ae] with ω hd hnot0 using hd.resolve_left hnot0

end RenlundTrapEscape

/-! ### Non-vacuity and sharpness witnesses on `Bool` -/

section Witnesses

/-- Non-vacuity witness on `Bool` for `renlund_trap_escape_of_antitone`: a positive equilibrium
process `X ≡ 1` satisfies all hypotheses with `renlundEscapeEvent = Set.univ` and full measure `1`
on `{∀ y < 1, ∀ᶠ n, y ≤ X n}`. -/
theorem exists_renlund_trap_escape_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X γ F ξ r ε : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ (∀ n ω, 0 < X n ω) ∧
      (∀ n ω, X (n + 1) ω - X n ω = γ n ω * (F n ω + ξ n ω + r n ω)) ∧
      (∀ n ω, 0 ≤ γ n ω) ∧ (∀ n ≥ 1, ∀ ω, γ n ω ≤ 1 / (n : ℝ)) ∧
      IsMartingaleDifference ξ ℱ μ ∧ (∀ n, MemLp (ξ n) 2 μ) ∧
      renlundEscapeEvent X ε 1 0 = Set.univ ∧
      μ (renlundEscapeEvent X ε 1 0 ∩ {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)}) = 0 ∧
      μ (renlundEscapeEvent X ε 1 0 ∩ {ω | ∀ y < (1 : ℝ), ∀ᶠ n in atTop, y ≤ X n ω}) = 1 := by
  let : IsProbabilityMeasure cantelliFairCoinMeasure := isProbabilityMeasure_cantelliFairCoinMeasure
  let X : ℕ → Bool → ℝ := fun _ _ ↦ 1; let γ : ℕ → Bool → ℝ := fun n _ ↦ ((n : ℝ) + 1)⁻¹
  let z : ℕ → Bool → ℝ := 0
  have hγ_ub : ∀ n ≥ 1, ∀ ω, γ n ω ≤ 1 / (n : ℝ) := fun n hn _ ↦ by
    dsimp only [γ]; rw [one_div]; exact inv_anti₀ (Nat.cast_pos.mpr hn) (by linarith)
  have hesc : renlundEscapeEvent X z 1 0 = Set.univ := by
    ext ω; simp only [mem_renlundEscapeEvent_iff, Set.mem_univ, iff_true, X, z, Pi.zero_apply,
      Real.sqrt_one, mul_one, mul_zero, add_zero, one_mul]
    intro B; refine frequently_atTop.mpr fun N ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_ge (max (2 * B + 1) (N : ℝ))
    exact ⟨m, Nat.cast_le.mp ((le_max_right _ _).trans hm),
      by linarith [(le_max_left _ _).trans hm]⟩
  have hres := renlund_trap_escape_of_antitone (ℱ := cantelliFairCoinFiltration)
    (μ := cantelliFairCoinMeasure) (X := X) (γ := γ) (F := z) (ξ := z) (r := z) (ε := z)
    (c_u := 1) (K_r := 1) (K_ε := 0) (η := 1 / 2) (xStar := 1)
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ stronglyMeasurable_zero) (fun _ ↦ stronglyMeasurable_zero)
    (fun _ ↦ stronglyMeasurable_zero) (fun _ _ ↦ by simp [X, z]) (fun _ _ ↦ zero_lt_one)
    zero_lt_one (fun n _ ↦ by positivity) hγ_ub
    (isMartingaleDifference_zero _ _) (fun _ ↦ memLp_const 0) zero_le_one le_rfl
    (fun _ _ ↦ le_rfl) (fun _ _ _ _ ↦ le_rfl) (by norm_num) (by norm_num)
    (ae_of_all _ fun _ ↦ Or.inr fun y hy ↦ Eventually.of_forall fun _ ↦ hy.le)
    (ae_of_all _ fun _ ↦ ⟨0, fun _ _ _ ↦ by simp [z]⟩) (fun n ↦ by
      rw [show (fun ω' : Bool ↦ (z n ω') ^ 2) = 0 by ext; simp [z], condExp_zero]
      exact ae_of_all _ fun _ ↦ by simp [X, z])
  refine ⟨cantelliFairCoinMeasure, cantelliFairCoinFiltration, X, γ, z, z, z, z,
    isProbabilityMeasure_cantelliFairCoinMeasure, fun _ _ ↦ zero_lt_one, fun _ _ ↦ by simp [X, z],
    fun n _ ↦ by positivity, hγ_ub, isMartingaleDifference_zero _ _, fun _ ↦ memLp_const 0,
    hesc, hres.1, ?_⟩
  rw [hres.2, hesc, measure_univ]

/-- Positive and negative `[Nontrivial]` witnesses on `Bool` for `renlundRpowEscapeEvent` and
`renlund_trap_escape_of_rpow_event`: for `X_pos ≡ 1` we have
`renlundRpowEscapeEvent X_pos (1 / 4) 1 1 1 = Set.univ` with full escape measure `1`, whereas for
`X_neg n = (n + 1)⁻⁴` we have `renlundRpowEscapeEvent X_neg (1 / 4) 1 1 1 = ∅`. -/
theorem exists_renlundRpowEscapeEvent_witness_bool :
    ∃ (μ : Measure Bool) (X_pos X_neg : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      renlundRpowEscapeEvent X_pos (1 / 4) 1 1 1 = Set.univ ∧
      renlundRpowEscapeEvent X_neg (1 / 4) 1 1 1 = ∅ ∧
      μ (renlundRpowEscapeEvent X_pos (1 / 4) 1 1 1 ∩
        {ω | Tendsto (fun n ↦ X_pos n ω) atTop (𝓝 0)}) = 0 ∧
      μ (renlundRpowEscapeEvent X_pos (1 / 4) 1 1 1 ∩
        {ω | ∀ y < (1 : ℝ), ∀ᶠ n in atTop, y ≤ X_pos n ω}) = 1 := by
  let : IsProbabilityMeasure cantelliFairCoinMeasure := isProbabilityMeasure_cantelliFairCoinMeasure
  let X_pos : ℕ → Bool → ℝ := fun _ _ ↦ 1
  let X_neg : ℕ → Bool → ℝ := fun n _ ↦ (((n : ℝ) + 1) ^ 4)⁻¹
  let γ : ℕ → Bool → ℝ := fun n _ ↦ ((n : ℝ) + 1)⁻¹
  let z : ℕ → Bool → ℝ := 0
  have hpos_eq : renlundRpowEscapeEvent X_pos (1 / 4) 1 1 1 = Set.univ := by
    ext ω; simp only [mem_renlundRpowEscapeEvent_iff, Set.mem_univ, iff_true, X_pos,
      Real.sqrt_one, Real.one_rpow, one_mul, Real.rpow_one]
    intro ε hε; refine frequently_atTop.mpr fun N ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_ge (max (2 / ε + 2) (max (N : ℝ) 2))
    have hmN : N ≤ m := Nat.cast_le.mp ((le_max_left (N : ℝ) 2).trans ((le_max_right _ _).trans hm))
    have hm2 : 2 ≤ m :=
      Nat.ofNat_le_cast.mp ((le_max_right (N : ℝ) 2).trans ((le_max_right _ _).trans hm))
    have hm_ge : 2 / ε + 2 ≤ (m : ℝ) := (le_max_left _ _).trans hm
    have hm1_pos : 0 < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm2
      linarith
    refine ⟨m, hmN, hm2, ?_⟩
    rw [← add_div, div_le_iff₀ hm1_pos]
    have hmul := (div_le_iff₀ hε).mp (by linarith : 2 / ε ≤ (m : ℝ) - 1)
    linarith
  have hneg_eq : renlundRpowEscapeEvent X_neg (1 / 4) 1 1 1 = ∅ := by
    ext ω
    simp only [mem_renlundRpowEscapeEvent_iff, Set.mem_empty_iff_false, iff_false, not_forall]
    refine ⟨1 / 4, by norm_num, ?_⟩
    rw [Filter.not_frequently]; refine (eventually_ge_atTop 2).mono fun n hn2 ⟨_, hle⟩ ↦ ?_
    have hn1_pos : 0 < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
      linarith
    have hn_pos : 0 < (n : ℝ) + 1 := by linarith
    have hrpow : (X_neg n ω) ^ (1 / 4 : ℝ) = ((n : ℝ) + 1)⁻¹ := by
      dsimp only [X_neg]
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast ((n : ℝ) + 1) 4,
        ← Real.rpow_mul hn_pos.le]
      norm_num
    have hterm1 : 0 ≤ 1 / (Real.sqrt (X_neg n ω) * ((n : ℝ) - 1)) := by
      dsimp only [X_neg]; positivity
    have hterm2 : 1 ≤ 1 / ((X_neg n ω) ^ (1 / 4 : ℝ) * ((n : ℝ) - 1) ^ (1 : ℝ)) := by
      rw [hrpow, Real.rpow_one, le_div_iff₀ (mul_pos (inv_pos.mpr hn_pos) hn1_pos), one_mul,
        inv_mul_le_iff₀ hn_pos]; linarith
    linarith
  have hγ_ub : ∀ n ≥ 1, ∀ ω, γ n ω ≤ 1 / (n : ℝ) := fun n hn _ ↦ by
    dsimp only [γ]; rw [one_div]; exact inv_anti₀ (Nat.cast_pos.mpr hn) (by linarith)
  have hres := renlund_trap_escape_of_rpow_event (ℱ := cantelliFairCoinFiltration)
    (μ := cantelliFairCoinMeasure) (X := X_pos) (γ := γ) (F := z) (ξ := z) (r := z)
    (σ_env := fun _ _ ↦ ⊤) (c_u := 1) (K_r := 1) (K_p := 1) (β := 1) (p := 1 / 4)
    (η := 1 / 2) (xStar := 1)
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ stronglyMeasurable_zero) (fun _ ↦ stronglyMeasurable_zero)
    (fun _ _ ↦ by simp [X_pos, z]) (fun _ _ ↦ zero_lt_one) zero_lt_one (fun n _ ↦ by positivity)
    hγ_ub (isMartingaleDifference_zero _ _) (fun _ ↦ memLp_const 0) zero_le_one zero_le_one
    zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (ae_of_all _ fun _ ↦ Or.inr fun y hy ↦ Eventually.of_forall fun _ ↦ hy.le)
    (ae_of_all _ fun _ ↦ ⟨0, fun _ _ _ ↦ by simp [z]⟩)
    (fun _ _ ↦ by simp) (fun _ _ ↦ le_top) (fun _ _ _ _ _ ↦ rfl) (by simp)
    (fun _ k _ ↦ by
      rw [show (fun ω' : Bool ↦ (z k ω') ^ 2) = 0 by ext; simp [z], condExp_zero]
      exact ae_of_all _ fun _ _ _ ↦ by dsimp only [X_pos]; positivity)
  refine ⟨cantelliFairCoinMeasure, X_pos, X_neg, isProbabilityMeasure_cantelliFairCoinMeasure,
    hpos_eq, hneg_eq, hres.1, ?_⟩
  rw [hres.2, hpos_eq, measure_univ]

/-- Hypothesis-sharpness counterexample on `Bool`: without eventually nonnegative drift on `(0, η)`,
a positive process `X n = (n + 2)⁻¹` can satisfy all other hypotheses of
`renlund_trap_escape_of_antitone` with `renlundEscapeEvent = Set.univ`, yet converge to `0`. -/
theorem exists_renlundEscapeEvent_tendsto_zero_of_neg_drift_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X γ F ξ r ε : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ (∀ n ω, 0 < X n ω) ∧
      (∀ n ω, X (n + 1) ω - X n ω = γ n ω * (F n ω + ξ n ω + r n ω)) ∧
      (∀ n ω, 0 ≤ γ n ω) ∧ (∀ n ≥ 1, ∀ ω, γ n ω ≤ 1 / (n : ℝ)) ∧
      IsMartingaleDifference ξ ℱ μ ∧ (∀ n, MemLp (ξ n) 2 μ) ∧
      (∀ n : ℕ, μ[fun ω' ↦ (ξ n ω') ^ 2 | ℱ n] ≤ᵐ[μ]
        fun ω ↦ X n ω * (1 * Real.sqrt (X n ω) + 0 * ε n ω)) ∧
      renlundEscapeEvent X ε 1 0 = Set.univ ∧
      μ (renlundEscapeEvent X ε 1 0 ∩ {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)}) = 1 := by
  let : IsProbabilityMeasure cantelliFairCoinMeasure := isProbabilityMeasure_cantelliFairCoinMeasure
  let X : ℕ → Bool → ℝ := fun n _ ↦ ((n : ℝ) + 2)⁻¹
  let γ : ℕ → Bool → ℝ := fun n _ ↦ ((n : ℝ) + 1)⁻¹
  let F : ℕ → Bool → ℝ := fun n _ ↦ -((n : ℝ) + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 3))
  let z : ℕ → Bool → ℝ := 0
  have hrec : ∀ n ω, X (n + 1) ω - X n ω = γ n ω * (F n ω + z n ω + z n ω) := fun n _ ↦ by
    dsimp only [X, γ, F, z]; simp only [Pi.zero_apply]; push_cast
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    field_simp [h1.ne', h2.ne', h3.ne']; ring
  have hesc : renlundEscapeEvent X z 1 0 = Set.univ := by
    ext ω; simp only [mem_renlundEscapeEvent_iff, Set.mem_univ, iff_true, z, Pi.zero_apply,
      mul_zero, add_zero]
    intro B; refine frequently_atTop.mpr fun N ↦ ?_
    let B' := max B 1; have hB' : 1 ≤ B' := le_max_right B 1
    obtain ⟨m, hm⟩ := exists_nat_ge (max (16 * B' ^ 2 + 2) (N : ℝ))
    refine ⟨m, Nat.cast_le.mp ((le_max_right _ _).trans hm), ?_⟩
    have hm_ge : 16 * B' ^ 2 + 2 ≤ (m : ℝ) := (le_max_left _ _).trans hm
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    dsimp only [X]; rw [mul_one]
    refine (mul_le_mul_of_nonneg_right (show B ≤ B' from le_max_left B 1) (by positivity)).trans ?_
    rw [Real.sqrt_inv, ← mul_assoc, ← div_eq_mul_inv, ← div_eq_inv_mul,
      div_le_div_iff₀ (Real.sqrt_pos.mpr hm2_pos) hm2_pos]
    have hsq_le : (B' * 2 * ((m : ℝ) + 2)) ^ 2 ≤
        (((m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 2)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hm2_pos.le]
      have hm_ge18 : (18 : ℝ) ≤ (m : ℝ) := by nlinarith
      have h4B : 4 * B' ^ 2 ≤ (m : ℝ) / 2 := by linarith
      exact (by nlinarith [sq_nonneg ((m : ℝ) + 2)] :
        B' ^ 2 * 2 ^ 2 * ((m : ℝ) + 2) ^ 2 ≤ ((m : ℝ) / 2) * ((m : ℝ) + 2) ^ 2).trans
        (by nlinarith [show (m : ℝ) * ((m : ℝ) + 2) ≤ 2 * ((m : ℝ) - 1) ^ 2 by nlinarith])
    have hrhs_nn : 0 ≤ ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 2) :=
      mul_nonneg (by nlinarith) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg (B' * 2 * ((m : ℝ) + 2) - ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 2))]
  have htend : ∀ ω, Tendsto (fun n ↦ X n ω) atTop (𝓝 0) := fun _ ↦
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨cantelliFairCoinMeasure, cantelliFairCoinFiltration, X, γ, F, z, z, z,
    isProbabilityMeasure_cantelliFairCoinMeasure, fun n _ ↦ by dsimp only [X]; positivity, hrec,
    fun n _ ↦ by dsimp only [γ]; positivity, fun n hn _ ↦ by
      dsimp only [γ]; rw [one_div]; exact inv_anti₀ (Nat.cast_pos.mpr hn) (by linarith),
    isMartingaleDifference_zero _ _, fun _ ↦ memLp_const 0,
    fun n ↦ by
      rw [show (fun ω' : Bool ↦ (z n ω') ^ 2) = 0 by ext; simp [z], condExp_zero]
      exact ae_of_all _ fun ω ↦ by
        change (0 : ℝ) ≤ X n ω * (1 * Real.sqrt (X n ω) + 0 * z n ω)
        simp only [z, Pi.zero_apply, mul_zero, add_zero, one_mul]; dsimp only [X]; positivity,
    hesc, ?_⟩
  rw [hesc, show {ω : Bool | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)} = Set.univ by
    ext ω; simp [htend ω], Set.univ_inter, measure_univ]

end Witnesses

end ProbabilityTheory
