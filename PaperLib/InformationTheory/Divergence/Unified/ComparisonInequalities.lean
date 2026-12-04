module

public import PaperLib.InformationTheory.Divergence.Unified.HellingerChiSq
public import PaperLib.InformationTheory.Divergence.Unified.TotalVariation
public import PaperLib.InformationTheory.Renyi.Divergence
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.Renyi.Hellinger
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Unified Comparison Inequalities Between Statistical Divergences

This module establishes the fundamental comparison inequalities connecting normalized total
variation distance `tvDistMeasure`, squared Hellinger distances `hellingerSqUnit` and
`hellingerSqTwo`, Hellinger affinity `hellingerAffinity`, Rényi divergences
`InformationTheory.renyiDiv` of orders `1/2` and `2`, Kullback–Leibler divergence
`InformationTheory.klDiv`, and Pearson `χ²`-divergence `chiSqDivMeasure`, together with the
Neyman–Pearson testing affinity identity and Le Cam's two-point minimax lower bound.

## Main declarations

- `InformationTheory.UnifiedDiv.hellingerSqUnit_le_tvDistMeasure`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_sq_le_one_sub_sq_hellingerAffinity`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_sq_le_hellingerSqUnit_mul`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_le_sqrt_hellingerSqUnit_mul`,
  `InformationTheory.UnifiedDiv.sqrt_hellingerSqUnit_mul_le_sqrt_two_mul_sqrt`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_le_sqrt_two_mul_sqrt_hellingerSqUnit`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_le_sqrt_hellingerSqTwo`,
  `InformationTheory.UnifiedDiv.le_cam_tv_hellinger_chain`,
  `InformationTheory.UnifiedDiv.one_sub_pow_hellingerAffinity_le_tvDistMeasure_pi_const`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_pi_const_le_sqrt_one_sub_pow`:
  Le Cam's two-sided total variation–Hellinger inequalities and their `n`-fold product corollaries.
- `InformationTheory.UnifiedDiv.ofReal_two_mul_hellingerSqUnit_le_klDiv`,
  `InformationTheory.UnifiedDiv.two_mul_hellingerSqUnit_le_toReal_klDiv`,
  `InformationTheory.UnifiedDiv.ofReal_hellingerSqTwo_le_klDiv`,
  `InformationTheory.UnifiedDiv.ofReal_neg_two_mul_log_hellingerAffinity_le_klDiv`,
  `InformationTheory.UnifiedDiv.klDiv_le_ofReal_log_one_add_chiSqDiv`,
  `InformationTheory.UnifiedDiv.toReal_klDiv_le_log_one_add_toReal_chiSqDiv`,
  `InformationTheory.UnifiedDiv.klDiv_le_chiSqDivMeasure`,
  `InformationTheory.UnifiedDiv.ofReal_four_mul_tvDistMeasure_sq_le_chiSqDivMeasure`,
  `InformationTheory.UnifiedDiv.two_mul_tvDistMeasure_le_sqrt_toReal_chiSqDiv`,
  `InformationTheory.UnifiedDiv.hellinger_kl_chiSq_chain`,
  `InformationTheory.UnifiedDiv.renyiDiv_half_eq_ofReal_neg_two_mul_log_hellingerAffinity`,
  `InformationTheory.UnifiedDiv.renyiDiv_two_eq_ofReal_log_one_add_chiSqDiv`,
  `InformationTheory.UnifiedDiv.hellinger_renyi_kl_chiSq_ennreal_chain`:
  the Hellinger–Rényi–KL–`χ²` sandwich chain in both `ℝ` and `ℝ≥0∞`.
- `InformationTheory.UnifiedDiv.pinsker_tv_le_kl`,
  `InformationTheory.UnifiedDiv.pinsker_tv_le_toReal_kl`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_le_sqrt_half_toReal_klDiv`,
  `InformationTheory.UnifiedDiv.pinsker_tv_le_min_kl`:
  sharp Pinsker inequalities in the normalized total variation convention.
- `InformationTheory.UnifiedDiv.bretagnolle_huber_sq`,
  `InformationTheory.UnifiedDiv.bretagnolle_huber`,
  `InformationTheory.UnifiedDiv.half_exp_neg_toReal_klDiv_le_one_sub_tvDistMeasure`,
  `InformationTheory.UnifiedDiv.ofReal_neg_log_one_sub_tvDistMeasure_sq_le_klDiv`,
  `InformationTheory.UnifiedDiv.tvDistMeasure_le_min_pinsker_bretagnolle_huber`:
  Bretagnolle–Huber high-KL bounds and the combined Pinsker/Bretagnolle–Huber minimum bound.
- `InformationTheory.UnifiedDiv.one_sub_tvDistMeasure_le_measureReal_add_compl`,
  `InformationTheory.UnifiedDiv.exists_measurableSet_measureReal_add_compl_eq`,
  `InformationTheory.UnifiedDiv.neyman_pearson_event_inf`,
  `InformationTheory.UnifiedDiv.neyman_pearson_binary_test_inf`,
  `InformationTheory.UnifiedDiv.one_sub_tvDistMeasure_le_randomized_test_error`,
  `InformationTheory.UnifiedDiv.neyman_pearson_testing_affinity`:
  Neyman–Pearson testing affinity identities over events, binary tests, and randomized tests.
- `InformationTheory.UnifiedDiv.le_cam_two_point_sum`,
  `InformationTheory.UnifiedDiv.le_cam_two_point`,
  `InformationTheory.UnifiedDiv.le_cam_two_point_expectation`,
  `InformationTheory.UnifiedDiv.le_cam_two_point_pinsker`,
  `InformationTheory.UnifiedDiv.le_cam_two_point_bretagnolle_huber`,
  `InformationTheory.UnifiedDiv.le_cam_two_point_hellinger`,
  `InformationTheory.UnifiedDiv.le_cam_two_point_chiSq`,
  `InformationTheory.UnifiedDiv.le_cam_two_point_minimax`:
  Le Cam's two-point minimax lower bounds in probability, expectation, divergence-based, and
  parameter-family forms.
- `InformationTheory.UnifiedDiv.exists_gaussian_comparison_chain_witness`:
  concrete equal-variance Gaussian witness verifying strict positivity, finiteness, and strict
  ordering along the unified divergence comparison chain.
-/

public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal BigOperators

namespace InformationTheory.UnifiedDiv

/-! ### Section 1: Le Cam's Two-Sided TV–Hellinger Inequality -/

section LeCamTVHellinger

variable {X : Type*} [MeasurableSpace X]

/-- Lower bound in Le Cam's inequality: the unit-normalized squared Hellinger distance is bounded
above by the normalized total variation distance. -/
theorem hellingerSqUnit_le_tvDistMeasure (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    hellingerSqUnit P Q ≤ tvDistMeasure P Q := by
  rw [hellingerSqUnit_def, hellingerSqTwo_def, tvDistMeasure_eq_half_tvDist]
  have h := InformationTheory.hellingerSq_le_tvDist (μ := P) (ν := Q)
  linarith

/-- Squared normalized total variation distance is bounded above by `1 - B(P, Q)²`, where
`B(P, Q) = hellingerAffinity P Q` is the Hellinger affinity. -/
theorem tvDistMeasure_sq_le_one_sub_sq_hellingerAffinity (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tvDistMeasure P Q ^ 2 ≤ 1 - hellingerAffinity P Q ^ 2 := by
  rw [tvDistMeasure_eq_half_tvDist, hellingerAffinity_def]
  have h := InformationTheory.tvDist_sq_le_four_mul_one_sub_sq_hellingerAffinity (μ := P) (ν := Q)
  nlinarith

/-- Squared normalized total variation distance is bounded above by `H²(P, Q) * (2 - H²(P, Q))`
in the unit-normalized squared Hellinger convention. -/
theorem tvDistMeasure_sq_le_hellingerSqUnit_mul (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tvDistMeasure P Q ^ 2 ≤ hellingerSqUnit P Q * (2 - hellingerSqUnit P Q) := by
  have hsq := tvDistMeasure_sq_le_one_sub_sq_hellingerAffinity P Q
  have hrel := hellingerSqUnit_eq_one_sub_hellingerAffinity P Q
  rw [hrel]
  nlinarith

/-- Sharp upper bound in Le Cam's TV–Hellinger inequality:
`d_TV(P, Q) ≤ √(H²(P, Q) * (2 - H²(P, Q)))`. -/
theorem tvDistMeasure_le_sqrt_hellingerSqUnit_mul (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tvDistMeasure P Q ≤ Real.sqrt (hellingerSqUnit P Q * (2 - hellingerSqUnit P Q)) :=
  Real.le_sqrt_of_sq_le (tvDistMeasure_sq_le_hellingerSqUnit_mul P Q)

/-- Elementary relaxation `√(H²(P, Q) * (2 - H²(P, Q))) ≤ √2 * √(H²(P, Q))`. -/
theorem sqrt_hellingerSqUnit_mul_le_sqrt_two_mul_sqrt (P Q : Measure X) :
    Real.sqrt (hellingerSqUnit P Q * (2 - hellingerSqUnit P Q)) ≤
      Real.sqrt 2 * Real.sqrt (hellingerSqUnit P Q) := by
  have hnn : 0 ≤ hellingerSqUnit P Q := hellingerSqUnit_nonneg P Q
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  refine Real.sqrt_le_sqrt ?_
  nlinarith

/-- Relaxed upper bound in Le Cam's TV–Hellinger inequality:
`d_TV(P, Q) ≤ √2 * √(H²(P, Q))`. -/
theorem tvDistMeasure_le_sqrt_two_mul_sqrt_hellingerSqUnit (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tvDistMeasure P Q ≤ Real.sqrt 2 * Real.sqrt (hellingerSqUnit P Q) :=
  (tvDistMeasure_le_sqrt_hellingerSqUnit_mul P Q).trans
    (sqrt_hellingerSqUnit_mul_le_sqrt_two_mul_sqrt P Q)

/-- Upper bound in Le Cam's TV–Hellinger inequality in the `[0, 2]` squared Hellinger convention:
`d_TV(P, Q) ≤ √(H₂²(P, Q))`. -/
theorem tvDistMeasure_le_sqrt_hellingerSqTwo (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tvDistMeasure P Q ≤ Real.sqrt (hellingerSqTwo P Q) := by
  rw [hellingerSqTwo_eq_two_mul_hellingerSqUnit, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact tvDistMeasure_le_sqrt_two_mul_sqrt_hellingerSqUnit P Q

/-- Combined Le Cam two-sided TV–Hellinger inequality chain. -/
theorem le_cam_tv_hellinger_chain (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    hellingerSqUnit P Q ≤ tvDistMeasure P Q ∧
      tvDistMeasure P Q ≤ Real.sqrt (hellingerSqUnit P Q * (2 - hellingerSqUnit P Q)) ∧
      Real.sqrt (hellingerSqUnit P Q * (2 - hellingerSqUnit P Q)) ≤
        Real.sqrt 2 * Real.sqrt (hellingerSqUnit P Q) :=
  ⟨hellingerSqUnit_le_tvDistMeasure P Q,
    tvDistMeasure_le_sqrt_hellingerSqUnit_mul P Q,
    sqrt_hellingerSqUnit_mul_le_sqrt_two_mul_sqrt P Q⟩

/-- Product lower bound for `n`-fold i.i.d. product measures via Hellinger affinity
tensorization: `1 - B(P, Q)^n ≤ d_TV(P^⊗n, Q^⊗n)`. -/
theorem one_sub_pow_hellingerAffinity_le_tvDistMeasure_pi_const (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (n : ℕ) :
    1 - hellingerAffinity P Q ^ n ≤
      tvDistMeasure (Measure.pi fun _ : Fin n ↦ P) (Measure.pi fun _ : Fin n ↦ Q) := by
  have hpi := one_sub_hellingerSqUnit_pi_const P Q n
  have hrel := hellingerSqUnit_eq_one_sub_hellingerAffinity P Q
  have hrel_pi := hellingerSqUnit_eq_one_sub_hellingerAffinity
    (Measure.pi fun _ : Fin n ↦ P) (Measure.pi fun _ : Fin n ↦ Q)
  rw [hrel, hrel_pi, sub_sub_cancel, sub_sub_cancel] at hpi
  have hle := hellingerSqUnit_le_tvDistMeasure
    (Measure.pi fun _ : Fin n ↦ P) (Measure.pi fun _ : Fin n ↦ Q)
  linarith

/-- Product upper bound for `n`-fold i.i.d. product measures via Hellinger affinity
tensorization: `d_TV(P^⊗n, Q^⊗n) ≤ √(1 - B(P, Q)^(2n))`. -/
theorem tvDistMeasure_pi_const_le_sqrt_one_sub_pow (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (n : ℕ) :
    tvDistMeasure (Measure.pi fun _ : Fin n ↦ P) (Measure.pi fun _ : Fin n ↦ Q) ≤
      Real.sqrt (1 - hellingerAffinity P Q ^ (2 * n)) := by
  have hpi := one_sub_hellingerSqUnit_pi_const P Q n
  have hrel := hellingerSqUnit_eq_one_sub_hellingerAffinity P Q
  have hrel_pi := hellingerSqUnit_eq_one_sub_hellingerAffinity
    (Measure.pi fun _ : Fin n ↦ P) (Measure.pi fun _ : Fin n ↦ Q)
  rw [hrel, hrel_pi, sub_sub_cancel, sub_sub_cancel] at hpi
  have hsq := tvDistMeasure_sq_le_one_sub_sq_hellingerAffinity
    (Measure.pi fun _ : Fin n ↦ P) (Measure.pi fun _ : Fin n ↦ Q)
  rw [hpi, ← pow_mul, mul_comm n 2] at hsq
  exact Real.le_sqrt_of_sq_le hsq

end LeCamTVHellinger

/-! ### Section 2: Hellinger–Rényi–KL–`χ²` Sandwich Chain -/

section HellingerRenyiKLChiSq

variable {X : Type*} [MeasurableSpace X]

/-- Twice the unit-normalized squared Hellinger distance is bounded above by KL divergence in
`ℝ≥0∞`. -/
theorem ofReal_two_mul_hellingerSqUnit_le_klDiv (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ENNReal.ofReal (2 * hellingerSqUnit P Q) ≤ InformationTheory.klDiv P Q := by
  rw [← hellingerSqTwo_eq_two_mul_hellingerSqUnit, hellingerSqTwo_def]
  exact InformationTheory.ofReal_hellingerSq_le_klDiv (μ := P) (ν := Q)

/-- Real-valued bound `2 H²(P, Q) ≤ D_KL(P ‖ Q)` when KL divergence is finite. -/
theorem two_mul_hellingerSqUnit_le_toReal_klDiv {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : InformationTheory.klDiv P Q ≠ ⊤) :
    2 * hellingerSqUnit P Q ≤ (InformationTheory.klDiv P Q).toReal := by
  have h := ENNReal.toReal_mono hfin (ofReal_two_mul_hellingerSqUnit_le_klDiv P Q)
  rwa [ENNReal.toReal_ofReal (by linarith [hellingerSqUnit_nonneg P Q])] at h

/-- The `[0, 2]`-normalized squared Hellinger distance is bounded above by KL divergence in
`ℝ≥0∞`. -/
theorem ofReal_hellingerSqTwo_le_klDiv (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ENNReal.ofReal (hellingerSqTwo P Q) ≤ InformationTheory.klDiv P Q := by
  rw [hellingerSqTwo_eq_two_mul_hellingerSqUnit]
  exact ofReal_two_mul_hellingerSqUnit_le_klDiv P Q

/-- Logarithmic Hellinger lower bound `-2 log B(P, Q) ≤ D_KL(P ‖ Q)` in `ℝ≥0∞` when KL divergence
is finite. -/
theorem ofReal_neg_two_mul_log_hellingerAffinity_le_klDiv {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : InformationTheory.klDiv P Q ≠ ⊤) :
    ENNReal.ofReal (-2 * Real.log (hellingerAffinity P Q)) ≤ InformationTheory.klDiv P Q := by
  rw [hellingerAffinity_def]
  exact InformationTheory.ofReal_neg_two_mul_log_hellingerAffinity_le_klDiv hfin

/-- Logarithmic `χ²` upper bound `D_KL(P ‖ Q) ≤ log(1 + χ²(P ‖ Q))` in `ℝ≥0∞` when `χ²(P ‖ Q)`
is finite. -/
theorem klDiv_le_ofReal_log_one_add_chiSqDiv {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hχ : chiSqDivMeasure P Q ≠ ⊤) :
    InformationTheory.klDiv P Q ≤ ENNReal.ofReal (Real.log (1 + (chiSqDivMeasure P Q).toReal)) := by
  rw [chiSqDivMeasure_def] at hχ ⊢
  exact InformationTheory.klDiv_le_ofReal_log_one_add_toReal_chiSqDiv hχ

/-- Real-valued logarithmic `χ²` upper bound `D_KL(P ‖ Q) ≤ log(1 + χ²(P ‖ Q))` when `χ²(P ‖ Q)`
is finite. -/
theorem toReal_klDiv_le_log_one_add_toReal_chiSqDiv {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hχ : chiSqDivMeasure P Q ≠ ⊤) :
    (InformationTheory.klDiv P Q).toReal ≤ Real.log (1 + (chiSqDivMeasure P Q).toReal) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (klDiv_le_ofReal_log_one_add_chiSqDiv hχ)
  have hlog : 0 ≤ Real.log (1 + (chiSqDivMeasure P Q).toReal) :=
    Real.log_nonneg (by linarith [ENNReal.toReal_nonneg (a := chiSqDivMeasure P Q)])
  rwa [ENNReal.toReal_ofReal hlog] at h

/-- Linear `χ²` upper bound `D_KL(P ‖ Q) ≤ χ²(P ‖ Q)` in `ℝ≥0∞`. -/
theorem klDiv_le_chiSqDivMeasure (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    InformationTheory.klDiv P Q ≤ chiSqDivMeasure P Q := by
  rw [chiSqDivMeasure_def]
  exact InformationTheory.klDiv_le_chiSqDiv (μ := P) (ν := Q)

/-- Private helper expressing `MeasureTheory.etvDist P Q` as `ENNReal.ofReal (2 * d_TV(P, Q))`. -/
private lemma etvDist_eq_ofReal_two_mul_tvDistMeasure (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    MeasureTheory.etvDist P Q = ENNReal.ofReal (2 * tvDistMeasure P Q) := by
  have h := ofReal_tvDistMeasure_eq_half_etvDist P Q
  have h2 : ENNReal.ofReal (2 * tvDistMeasure P Q) = 2 * ENNReal.ofReal (tvDistMeasure P Q) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  rw [h2, h, mul_comm, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]

/-- Comparison between normalized total variation and Pearson `χ²`-divergence:
`4 d_TV(P, Q)² ≤ χ²(P ‖ Q)` in `ℝ≥0∞`. -/
theorem ofReal_four_mul_tvDistMeasure_sq_le_chiSqDivMeasure (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ENNReal.ofReal (4 * tvDistMeasure P Q ^ 2) ≤ chiSqDivMeasure P Q := by
  have hnn : 0 ≤ tvDistMeasure P Q := tvDistMeasure_nonneg P Q
  have hsq : ENNReal.ofReal (4 * tvDistMeasure P Q ^ 2) = MeasureTheory.etvDist P Q ^ 2 := by
    rw [etvDist_eq_ofReal_two_mul_tvDistMeasure P Q, ← ENNReal.ofReal_pow (by positivity)]
    congr 1; ring
  rw [hsq, chiSqDivMeasure_def]
  exact InformationTheory.etvDist_sq_le_chiSqDiv

/-- Real-valued bound `2 d_TV(P, Q) ≤ √(χ²(P ‖ Q))` when `χ²(P ‖ Q)` is finite. -/
theorem two_mul_tvDistMeasure_le_sqrt_toReal_chiSqDiv {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hχ : chiSqDivMeasure P Q ≠ ⊤) :
    2 * tvDistMeasure P Q ≤ Real.sqrt (chiSqDivMeasure P Q).toReal := by
  have h := ENNReal.toReal_mono hχ (ofReal_four_mul_tvDistMeasure_sq_le_chiSqDivMeasure P Q)
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Combined real-valued Hellinger–KL–`χ²` sandwich chain when `χ²(P ‖ Q)` is finite:
`2 H²(P, Q) ≤ D_KL(P ‖ Q) ≤ log(1 + χ²(P ‖ Q)) ≤ χ²(P ‖ Q)`. -/
theorem hellinger_kl_chiSq_chain {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hχ : chiSqDivMeasure P Q ≠ ⊤) :
    2 * hellingerSqUnit P Q ≤ (InformationTheory.klDiv P Q).toReal ∧
      (InformationTheory.klDiv P Q).toReal ≤ Real.log (1 + (chiSqDivMeasure P Q).toReal) ∧
      Real.log (1 + (chiSqDivMeasure P Q).toReal) ≤ (chiSqDivMeasure P Q).toReal := by
  have hkl_ne : InformationTheory.klDiv P Q ≠ ⊤ :=
    ne_top_of_le_ne_top hχ (klDiv_le_chiSqDivMeasure P Q)
  refine ⟨two_mul_hellingerSqUnit_le_toReal_klDiv hkl_ne,
    toReal_klDiv_le_log_one_add_toReal_chiSqDiv hχ, ?_⟩
  have hpos : 0 < 1 + (chiSqDivMeasure P Q).toReal := by
    linarith [ENNReal.toReal_nonneg (a := chiSqDivMeasure P Q)]
  have hlog := Real.log_le_sub_one_of_pos hpos
  linarith

/-- Bridge identifying the Rényi divergence of order `1/2` with `-2 log B(P, Q)` when the
Hellinger affinity `B(P, Q)` is strictly positive. -/
theorem renyiDiv_half_eq_ofReal_neg_two_mul_log_hellingerAffinity {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hpos : 0 < hellingerAffinity P Q) :
    InformationTheory.renyiDiv (1 / 2) P Q =
      ENNReal.ofReal (-2 * Real.log (hellingerAffinity P Q)) := by
  rw [InformationTheory.renyiDiv_half, ← ofReal_hellingerAffinity_eq_ehellingerAffinity]
  have hlog : ENNReal.log (ENNReal.ofReal (hellingerAffinity P Q)) =
      (Real.log (hellingerAffinity P Q) : EReal) :=
    ENNReal.log_ofReal_of_pos hpos
  rw [hlog]
  have hto : (-((Real.log (hellingerAffinity P Q) : ℝ) : EReal)).toENNReal =
      ENNReal.ofReal (-Real.log (hellingerAffinity P Q)) := by
    change ((-Real.log (hellingerAffinity P Q) : ℝ) : EReal).toENNReal = _
    simp
  rw [hto, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; ring

/-- Bridge identifying the Rényi divergence of order `2` with `log(1 + χ²(P ‖ Q))` when
`χ²(P ‖ Q)` is finite. -/
theorem renyiDiv_two_eq_ofReal_log_one_add_chiSqDiv {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hχ : chiSqDivMeasure P Q ≠ ⊤) :
    InformationTheory.renyiDiv 2 P Q =
      ENNReal.ofReal (Real.log (1 + (chiSqDivMeasure P Q).toReal)) := by
  rw [InformationTheory.renyiDiv_two, ← chiSqDivMeasure_def]
  have hadd : chiSqDivMeasure P Q + 1 = ENNReal.ofReal (1 + (chiSqDivMeasure P Q).toReal) := by
    rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hχ, add_comm]
  have hpos : 0 < 1 + (chiSqDivMeasure P Q).toReal := by
    linarith [ENNReal.toReal_nonneg (a := chiSqDivMeasure P Q)]
  rw [hadd, ENNReal.log_ofReal_of_pos hpos]
  simp

/-- Unconditional extended-nonnegative Hellinger–Rényi–KL–`χ²` sandwich chain:
`2 H²(P, Q) ≤ D_{1/2}(P ‖ Q) ≤ D_KL(P ‖ Q) ≤ D_2(P ‖ Q) ≤ χ²(P ‖ Q)`. -/
theorem hellinger_renyi_kl_chiSq_ennreal_chain (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ENNReal.ofReal (2 * hellingerSqUnit P Q) ≤ InformationTheory.renyiDiv (1 / 2) P Q ∧
      InformationTheory.renyiDiv (1 / 2) P Q ≤ InformationTheory.klDiv P Q ∧
      InformationTheory.klDiv P Q ≤ InformationTheory.renyiDiv 2 P Q ∧
      InformationTheory.renyiDiv 2 P Q ≤ chiSqDivMeasure P Q := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hzero : hellingerAffinity P Q = 0
    · have hsing : P ⟂ₘ Q := (hellingerAffinity_eq_zero_iff (μ := P) (ν := Q)).mp hzero
      have htop : InformationTheory.renyiDiv (1 / 2) P Q = ⊤ :=
        (InformationTheory.renyiDiv_eq_top_iff_mutuallySingular
          (show (1 / 2 : ℝ≥0∞) < 1 by norm_num)).mpr hsing
      rw [htop]; exact le_top
    · have hpos : 0 < hellingerAffinity P Q :=
        lt_of_le_of_ne (hellingerAffinity_nonneg P Q) (Ne.symm hzero)
      rw [renyiDiv_half_eq_ofReal_neg_two_mul_log_hellingerAffinity hpos]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hellingerSqUnit_eq_one_sub_hellingerAffinity]
      have hlog := Real.log_le_sub_one_of_pos hpos
      linarith
  · by_cases hfin : InformationTheory.klDiv P Q = ⊤
    · rw [hfin]; exact le_top
    · have hpos : 0 < hellingerAffinity P Q := by
        rw [hellingerAffinity_def]
        exact InformationTheory.hellingerAffinity_pos_of_klDiv_ne_top hfin
      rw [renyiDiv_half_eq_ofReal_neg_two_mul_log_hellingerAffinity hpos]
      exact ofReal_neg_two_mul_log_hellingerAffinity_le_klDiv hfin
  · by_cases hχ : chiSqDivMeasure P Q = ⊤
    · have htop : InformationTheory.renyiDiv 2 P Q = ⊤ := by
        rw [InformationTheory.renyiDiv_two, ← chiSqDivMeasure_def, hχ, top_add,
          ENNReal.log_top, EReal.toENNReal_top]
      rw [htop]; exact le_top
    · rw [renyiDiv_two_eq_ofReal_log_one_add_chiSqDiv hχ]
      exact klDiv_le_ofReal_log_one_add_chiSqDiv hχ
  · by_cases hχ : chiSqDivMeasure P Q = ⊤
    · rw [hχ]; exact le_top
    · calc
        InformationTheory.renyiDiv 2 P Q
            = ENNReal.ofReal (Real.log (1 + (chiSqDivMeasure P Q).toReal)) :=
              renyiDiv_two_eq_ofReal_log_one_add_chiSqDiv hχ
        _ ≤ ENNReal.ofReal (chiSqDivMeasure P Q).toReal := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hpos : 0 < 1 + (chiSqDivMeasure P Q).toReal := by
                linarith [ENNReal.toReal_nonneg (a := chiSqDivMeasure P Q)]
              have hlog := Real.log_le_sub_one_of_pos hpos
              linarith
        _ = chiSqDivMeasure P Q := ENNReal.ofReal_toReal hχ

end HellingerRenyiKLChiSq

/-! ### Section 3: Sharp Pinsker Inequality -/

section Pinsker

variable {X : Type*} [MeasurableSpace X]

/-- Sharp Pinsker inequality in the normalized total variation convention:
`2 d_TV(P, Q)² ≤ D_KL(P ‖ Q)` in `ℝ≥0∞`. -/
theorem pinsker_tv_le_kl (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ENNReal.ofReal (2 * tvDistMeasure P Q ^ 2) ≤ InformationTheory.klDiv P Q := by
  have htau : MeasureTheory.etvDist P Q ^ 2 ≤ 2 * InformationTheory.klDiv P Q :=
    TauCeti.etvDist_sq_le_two_mul_klDiv
  have hnn : 0 ≤ tvDistMeasure P Q := tvDistMeasure_nonneg P Q
  have hsq : MeasureTheory.etvDist P Q ^ 2 = 2 * ENNReal.ofReal (2 * tvDistMeasure P Q ^ 2) := by
    rw [etvDist_eq_ofReal_two_mul_tvDistMeasure P Q, ← ENNReal.ofReal_pow (by positivity),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  rw [hsq] at htau
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp htau

/-- Real-valued sharp Pinsker inequality `2 d_TV(P, Q)² ≤ D_KL(P ‖ Q)` when KL divergence is
finite. -/
theorem pinsker_tv_le_toReal_kl {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : InformationTheory.klDiv P Q ≠ ⊤) :
    2 * tvDistMeasure P Q ^ 2 ≤ (InformationTheory.klDiv P Q).toReal := by
  have h := ENNReal.toReal_mono hfin (pinsker_tv_le_kl P Q)
  rwa [ENNReal.toReal_ofReal (by positivity)] at h

/-- Square-root form of Pinsker's inequality: `d_TV(P, Q) ≤ √(D_KL(P ‖ Q) / 2)` when KL
divergence is finite. -/
theorem tvDistMeasure_le_sqrt_half_toReal_klDiv {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : InformationTheory.klDiv P Q ≠ ⊤) :
    tvDistMeasure P Q ≤ Real.sqrt ((InformationTheory.klDiv P Q).toReal / 2) := by
  have h := pinsker_tv_le_toReal_kl hfin
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Symmetrized Pinsker inequality: `2 d_TV(P, Q)² ≤ min(D_KL(P ‖ Q), D_KL(Q ‖ P))` in `ℝ≥0∞`. -/
theorem pinsker_tv_le_min_kl (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ENNReal.ofReal (2 * tvDistMeasure P Q ^ 2) ≤
      min (InformationTheory.klDiv P Q) (InformationTheory.klDiv Q P) := by
  refine le_min (pinsker_tv_le_kl P Q) ?_
  rw [tvDistMeasure_comm]
  exact pinsker_tv_le_kl Q P

end Pinsker

/-! ### Section 4: Bretagnolle–Huber High-KL Bound -/

section BretagnolleHuber

variable {X : Type*} [MeasurableSpace X]

/-- Squared Bretagnolle–Huber inequality:
`d_TV(P, Q)² ≤ 1 - exp(-D_KL(P ‖ Q))` when KL divergence is finite. -/
theorem bretagnolle_huber_sq {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : InformationTheory.klDiv P Q ≠ ⊤) :
    tvDistMeasure P Q ^ 2 ≤ 1 - Real.exp (-(InformationTheory.klDiv P Q).toReal) := by
  rw [tvDistMeasure_eq_half_tvDist]
  have h := InformationTheory.tvDist_sq_le_four_mul_one_sub_exp_neg_toReal_klDiv hfin
  nlinarith

/-- Bretagnolle–Huber high-KL bound:
`d_TV(P, Q) ≤ √(1 - exp(-D_KL(P ‖ Q)))` when KL divergence is finite. -/
theorem bretagnolle_huber {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : InformationTheory.klDiv P Q ≠ ⊤) :
    tvDistMeasure P Q ≤ Real.sqrt (1 - Real.exp (-(InformationTheory.klDiv P Q).toReal)) :=
  Real.le_sqrt_of_sq_le (bretagnolle_huber_sq hfin)

/-- Exponential lower bound on the testing affinity `1 - d_TV(P, Q)`:
`(1/2) exp(-D_KL(P ‖ Q)) ≤ 1 - d_TV(P, Q)` when KL divergence is finite. -/
theorem half_exp_neg_toReal_klDiv_le_one_sub_tvDistMeasure {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : InformationTheory.klDiv P Q ≠ ⊤) :
    (1 / 2 : ℝ) * Real.exp (-(InformationTheory.klDiv P Q).toReal) ≤ 1 - tvDistMeasure P Q := by
  have hsq := bretagnolle_huber_sq hfin
  have hle : tvDistMeasure P Q ≤ 1 := tvDistMeasure_le_one P Q
  have hnn : 0 ≤ tvDistMeasure P Q := tvDistMeasure_nonneg P Q
  nlinarith

/-- Unconditional inverse Bretagnolle–Huber bound in `ℝ≥0∞`:
`-log(1 - d_TV(P, Q)²) ≤ D_KL(P ‖ Q)` whenever `d_TV(P, Q) < 1`. -/
theorem ofReal_neg_log_one_sub_tvDistMeasure_sq_le_klDiv {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (htv : tvDistMeasure P Q < 1) :
    ENNReal.ofReal (-Real.log (1 - tvDistMeasure P Q ^ 2)) ≤ InformationTheory.klDiv P Q := by
  rw [tvDistMeasure_eq_half_tvDist] at htv ⊢
  have hlt : MeasureTheory.tvDist P Q < 2 := by linarith
  have h := InformationTheory.ofReal_neg_log_one_sub_tvDist_sq_div_four_le_klDiv hlt
  have heq : ((1 / 2 : ℝ) * MeasureTheory.tvDist P Q) ^ 2 = MeasureTheory.tvDist P Q ^ 2 / 4 := by
    ring
  rw [heq]
  exact h

/-- Combined Pinsker and Bretagnolle–Huber upper bound on normalized total variation distance. -/
theorem tvDistMeasure_le_min_pinsker_bretagnolle_huber {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : InformationTheory.klDiv P Q ≠ ⊤) :
    tvDistMeasure P Q ≤
      min (Real.sqrt ((InformationTheory.klDiv P Q).toReal / 2))
        (Real.sqrt (1 - Real.exp (-(InformationTheory.klDiv P Q).toReal))) :=
  le_min (tvDistMeasure_le_sqrt_half_toReal_klDiv hfin) (bretagnolle_huber hfin)

end BretagnolleHuber

/-! ### Section 5: Neyman–Pearson Testing Affinity Identity -/

section NeymanPearson

variable {X : Type*} [MeasurableSpace X]

/-- Lower bound on the sum of Type I and Type II errors for any measurable rejection region `A`:
`1 - d_TV(P, Q) ≤ P(A) + Q(Aᶜ)`. -/
theorem one_sub_tvDistMeasure_le_measureReal_add_compl (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Set X} (hA : MeasurableSet A) :
    1 - tvDistMeasure P Q ≤ P.real A + Q.real Aᶜ := by
  have hcompl : Q.real Aᶜ = 1 - Q.real A := probReal_compl_eq_one_sub hA
  have htv : |P.real A - Q.real A| ≤ tvDistMeasure P Q :=
    abs_measureReal_sub_le_tvDistMeasure hA
  have hdiff : Q.real A - P.real A ≤ tvDistMeasure P Q := by
    have h1 := neg_le_abs (P.real A - Q.real A)
    linarith
  linarith

/-- Attainment of the Neyman–Pearson testing affinity by a measurable event `A`:
`∃ A, MeasurableSet A ∧ P(A) + Q(Aᶜ) = 1 - d_TV(P, Q)`. -/
theorem exists_measurableSet_measureReal_add_compl_eq (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∃ A : Set X, MeasurableSet A ∧ P.real A + Q.real Aᶜ = 1 - tvDistMeasure P Q := by
  obtain ⟨A, hA, hdiff⟩ := exists_measurableSet_measureReal_sub_eq_tvDistMeasure Q P
  refine ⟨A, hA, ?_⟩
  have hcompl : Q.real Aᶜ = 1 - Q.real A := probReal_compl_eq_one_sub hA
  rw [tvDistMeasure_comm] at hdiff
  linarith

/-- Neyman–Pearson testing affinity identity over measurable rejection regions:
`inf_{A} (P(A) + Q(Aᶜ)) = 1 - d_TV(P, Q)`. -/
theorem neyman_pearson_event_inf (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    sInf {r : ℝ | ∃ A : Set X, MeasurableSet A ∧ r = P.real A + Q.real Aᶜ} =
      1 - tvDistMeasure P Q := by
  obtain ⟨A₀, hA₀, hEq₀⟩ := exists_measurableSet_measureReal_add_compl_eq P Q
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨1 - tvDistMeasure P Q, ?_⟩ ⟨A₀, hA₀, hEq₀.symm⟩
    rintro r ⟨A, hA, rfl⟩
    exact one_sub_tvDistMeasure_le_measureReal_add_compl P Q hA
  · refine le_csInf ⟨P.real A₀ + Q.real A₀ᶜ, A₀, hA₀, rfl⟩ ?_
    rintro r ⟨A, hA, rfl⟩
    exact one_sub_tvDistMeasure_le_measureReal_add_compl P Q hA

/-- Private helper: measurable binary test `ψ : X → Bool` corresponds to a measurable event. -/
private lemma measurableSet_bool_eq_true {ψ : X → Bool} (hψ : Measurable ψ) :
    MeasurableSet {x : X | ψ x = true} :=
  hψ (measurableSet_singleton true)

/-- Private helper: indicator of a measurable set as a measurable `Bool`-valued test. -/
private lemma measurable_decide_mem {A : Set X} (hA : MeasurableSet A) :
    Measurable (fun x : X ↦ by classical exact decide (x ∈ A)) := by
  classical
  intro s _
  have hset : (fun x : X ↦ decide (x ∈ A)) ⁻¹' s =
      (if true ∈ s then A else ∅) ∪ (if false ∈ s then Aᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [hset]
  refine MeasurableSet.union ?_ ?_
  · split_ifs
    · exact hA
    · exact MeasurableSet.empty
  · split_ifs
    · exact hA.compl
    · exact MeasurableSet.empty

/-- Neyman–Pearson testing affinity identity over deterministic binary tests `ψ : X → Bool`,
where `ψ x = true` rejects `P` and `ψ x = false` rejects `Q`. -/
theorem neyman_pearson_binary_test_inf (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    sInf {r : ℝ | ∃ ψ : X → Bool, Measurable ψ ∧
        r = P.real {x | ψ x = true} + Q.real {x | ψ x = false}} =
      1 - tvDistMeasure P Q := by
  have hset :
      {r : ℝ | ∃ ψ : X → Bool, Measurable ψ ∧
        r = P.real {x | ψ x = true} + Q.real {x | ψ x = false}} =
      {r : ℝ | ∃ A : Set X, MeasurableSet A ∧ r = P.real A + Q.real Aᶜ} := by
    ext r
    constructor
    · rintro ⟨ψ, hψ, rfl⟩
      refine ⟨{x | ψ x = true}, measurableSet_bool_eq_true hψ, ?_⟩
      have hcompl : {x : X | ψ x = false} = {x : X | ψ x = true}ᶜ := by
        ext x; cases ψ x <;> simp
      rw [hcompl]
    · rintro ⟨A, hA, rfl⟩
      classical
      refine ⟨fun x ↦ decide (x ∈ A), measurable_decide_mem hA, ?_⟩
      have ht : {x : X | decide (x ∈ A) = true} = A := by ext x; simp
      have hf : {x : X | decide (x ∈ A) = false} = Aᶜ := by ext x; simp
      rw [ht, hf]
  rw [hset]
  exact neyman_pearson_event_inf P Q

/-- Lower bound on the sum of Type I and Type II errors for any measurable randomized test
`ψ : X → [0, 1]`: `1 - d_TV(P, Q) ≤ ∫ ψ dP + ∫ (1 - ψ) dQ`. -/
theorem one_sub_tvDistMeasure_le_randomized_test_error (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ψ : X → ℝ} (hψ : Measurable ψ) (hIcc : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) :
    1 - tvDistMeasure P Q ≤ (∫ x, ψ x ∂P) + ∫ x, (1 - ψ x) ∂Q := by
  have hIntQ : Integrable ψ Q :=
    Integrable.of_bound hψ.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hIcc x).1]
      exact (hIcc x).2)
  have hsub : ∫ x, (1 - ψ x) ∂Q = 1 - ∫ x, ψ x ∂Q := by
    rw [integral_sub (integrable_const (1 : ℝ)) hIntQ, integral_const, smul_eq_mul,
      mul_one, probReal_univ]
  have htv : |∫ x, ψ x ∂P - ∫ x, ψ x ∂Q| ≤ tvDistMeasure P Q :=
    abs_integral_sub_le_tvDistMeasure_of_mem_Icc hψ hIcc
  have hdiff : (∫ x, ψ x ∂Q) - ∫ x, ψ x ∂P ≤ tvDistMeasure P Q := by
    have h1 := neg_le_abs ((∫ x, ψ x ∂P) - ∫ x, ψ x ∂Q)
    linarith
  linarith

/-- Neyman–Pearson testing affinity identity over measurable randomized tests `ψ : X → [0, 1]`:
`inf_{ψ} (∫ ψ dP + ∫ (1 - ψ) dQ) = 1 - d_TV(P, Q)`. -/
theorem neyman_pearson_testing_affinity (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    sInf {r : ℝ | ∃ ψ : X → ℝ, Measurable ψ ∧ (∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) ∧
        r = (∫ x, ψ x ∂P) + ∫ x, (1 - ψ x) ∂Q} =
      1 - tvDistMeasure P Q := by
  obtain ⟨A₀, hA₀, hEq₀⟩ := exists_measurableSet_measureReal_add_compl_eq P Q
  let ψ₀ : X → ℝ := A₀.indicator (fun _ ↦ (1 : ℝ))
  have hψ₀_meas : Measurable ψ₀ := measurable_const.indicator hA₀
  have hψ₀_Icc : ∀ x, ψ₀ x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    by_cases hx : x ∈ A₀
    · simp [ψ₀, hx]
    · simp [ψ₀, hx]
  have hψ₀_intP : ∫ x, ψ₀ x ∂P = P.real A₀ := integral_indicator_one hA₀
  have hψ₀_intQ : ∫ x, (1 - ψ₀ x) ∂Q = Q.real A₀ᶜ := by
    have hpt : ∀ x : X, 1 - ψ₀ x = A₀ᶜ.indicator (1 : X → ℝ) x := by
      intro x
      by_cases hx : x ∈ A₀ <;> simp [ψ₀, hx]
    simp_rw [hpt]
    exact integral_indicator_one hA₀.compl
  have hmem : 1 - tvDistMeasure P Q ∈
      {r : ℝ | ∃ ψ : X → ℝ, Measurable ψ ∧ (∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) ∧
        r = (∫ x, ψ x ∂P) + ∫ x, (1 - ψ x) ∂Q} :=
    ⟨ψ₀, hψ₀_meas, hψ₀_Icc, by rw [hψ₀_intP, hψ₀_intQ, hEq₀]⟩
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨1 - tvDistMeasure P Q, ?_⟩ hmem
    rintro r ⟨ψ, hψ, hIcc, rfl⟩
    exact one_sub_tvDistMeasure_le_randomized_test_error P Q hψ hIcc
  · refine le_csInf ⟨1 - tvDistMeasure P Q, hmem⟩ ?_
    rintro r ⟨ψ, hψ, hIcc, rfl⟩
    exact one_sub_tvDistMeasure_le_randomized_test_error P Q hψ hIcc

end NeymanPearson

/-! ### Section 6: Le Cam's Two-Point Minimax Lower Bound -/

section LeCamTwoPoint

variable {X : Type*} [MeasurableSpace X] {E : Type*} [PseudoMetricSpace E]

omit [MeasurableSpace X] in
/-- Private geometric separation helper: if `2 s ≤ dist θ₀ θ₁`, then the complement of
`{x | s ≤ dist (θhat x) θ₀}` is contained in `{x | s ≤ dist (θhat x) θ₁}`. -/
private lemma compl_le_dist_subset {θ₀ θ₁ : E} {s : ℝ} {θhat : X → E}
    (hsep : 2 * s ≤ dist θ₀ θ₁) :
    {x : X | s ≤ dist (θhat x) θ₀}ᶜ ⊆ {x : X | s ≤ dist (θhat x) θ₁} := by
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
  simp only [Set.mem_ofPred_eq]
  have htri : dist θ₀ θ₁ ≤ dist θ₀ (θhat x) + dist (θhat x) θ₁ :=
    dist_triangle θ₀ (θhat x) θ₁
  rw [dist_comm θ₀ (θhat x)] at htri
  linarith

/-- Sum form of Le Cam's two-point lower bound: for parameters separated by `2 s ≤ dist θ₀ θ₁`,
`1 - d_TV(P₀, P₁) ≤ P₀(dist(θhat, θ₀) ≥ s) + P₁(dist(θhat, θ₁) ≥ s)`. -/
theorem le_cam_two_point_sum (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {θ₀ θ₁ : E} {s : ℝ} {θhat : X → E}
    (hsep : 2 * s ≤ dist θ₀ θ₁)
    (hmeas : MeasurableSet {x : X | s ≤ dist (θhat x) θ₀}) :
    1 - tvDistMeasure P₀ P₁ ≤
      P₀.real {x | s ≤ dist (θhat x) θ₀} + P₁.real {x | s ≤ dist (θhat x) θ₁} := by
  have hnp := one_sub_tvDistMeasure_le_measureReal_add_compl P₀ P₁ hmeas
  have hmono : P₁.real {x : X | s ≤ dist (θhat x) θ₀}ᶜ ≤
      P₁.real {x : X | s ≤ dist (θhat x) θ₁} :=
    measureReal_mono (compl_le_dist_subset hsep)
  linarith

/-- Le Cam's two-point minimax lower bound in probability form:
`(1 - d_TV(P₀, P₁)) / 2 ≤ max (P₀(dist(θhat, θ₀) ≥ s)) (P₁(dist(θhat, θ₁) ≥ s))`. -/
theorem le_cam_two_point (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {θ₀ θ₁ : E} {s : ℝ} {θhat : X → E}
    (hsep : 2 * s ≤ dist θ₀ θ₁)
    (hmeas : MeasurableSet {x : X | s ≤ dist (θhat x) θ₀}) :
    (1 - tvDistMeasure P₀ P₁) / 2 ≤
      max (P₀.real {x | s ≤ dist (θhat x) θ₀}) (P₁.real {x | s ≤ dist (θhat x) θ₁}) := by
  have hsum := le_cam_two_point_sum P₀ P₁ hsep hmeas
  have h0 : P₀.real {x | s ≤ dist (θhat x) θ₀} ≤
      max (P₀.real {x | s ≤ dist (θhat x) θ₀}) (P₁.real {x | s ≤ dist (θhat x) θ₁}) :=
    le_max_left _ _
  have h1 : P₁.real {x | s ≤ dist (θhat x) θ₁} ≤
      max (P₀.real {x | s ≤ dist (θhat x) θ₀}) (P₁.real {x | s ≤ dist (θhat x) θ₁}) :=
    le_max_right _ _
  linarith

/-- Le Cam's two-point lower bound in expected-loss (Markov) form:
`(s / 2) * (1 - d_TV(P₀, P₁)) ≤ max (∫ dist(θhat, θ₀) dP₀) (∫ dist(θhat, θ₁) dP₁)`. -/
theorem le_cam_two_point_expectation {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {θ₀ θ₁ : E} {s : ℝ} {θhat : X → E}
    (hs : 0 ≤ s) (hsep : 2 * s ≤ dist θ₀ θ₁)
    (hmeas : MeasurableSet {x : X | s ≤ dist (θhat x) θ₀})
    (hInt₀ : Integrable (fun x ↦ dist (θhat x) θ₀) P₀)
    (hInt₁ : Integrable (fun x ↦ dist (θhat x) θ₁) P₁) :
    (s / 2) * (1 - tvDistMeasure P₀ P₁) ≤
      max (∫ x, dist (θhat x) θ₀ ∂P₀) (∫ x, dist (θhat x) θ₁ ∂P₁) := by
  set A : Set X := {x : X | s ≤ dist (θhat x) θ₀}
  have hmarkov₀ : s * P₀.real A ≤ ∫ x, dist (θhat x) θ₀ ∂P₀ := by
    calc
      s * P₀.real A = ∫ _ in A, s ∂P₀ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in A, dist (θhat x) θ₀ ∂P₀ :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P₀ A)) hInt₀.integrableOn
          hmeas (fun x hx ↦ hx)
      _ ≤ ∫ x, dist (θhat x) θ₀ ∂P₀ :=
        setIntegral_le_integral hInt₀ (Filter.Eventually.of_forall fun _ ↦ dist_nonneg)
  have hmarkov₁ : s * P₁.real Aᶜ ≤ ∫ x, dist (θhat x) θ₁ ∂P₁ := by
    have hsub := compl_le_dist_subset (θhat := θhat) hsep
    calc
      s * P₁.real Aᶜ = ∫ _ in Aᶜ, s ∂P₁ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in Aᶜ, dist (θhat x) θ₁ ∂P₁ :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P₁ Aᶜ)) hInt₁.integrableOn
          hmeas.compl (fun x hx ↦ hsub hx)
      _ ≤ ∫ x, dist (θhat x) θ₁ ∂P₁ :=
        setIntegral_le_integral hInt₁ (Filter.Eventually.of_forall fun _ ↦ dist_nonneg)
  have hnp := one_sub_tvDistMeasure_le_measureReal_add_compl P₀ P₁ hmeas
  have hmul : s * (1 - tvDistMeasure P₀ P₁) ≤ s * (P₀.real A + P₁.real Aᶜ) :=
    mul_le_mul_of_nonneg_left hnp hs
  have h0 : ∫ x, dist (θhat x) θ₀ ∂P₀ ≤
      max (∫ x, dist (θhat x) θ₀ ∂P₀) (∫ x, dist (θhat x) θ₁ ∂P₁) := le_max_left _ _
  have h1 : ∫ x, dist (θhat x) θ₁ ∂P₁ ≤
      max (∫ x, dist (θhat x) θ₀ ∂P₀) (∫ x, dist (θhat x) θ₁ ∂P₁) := le_max_right _ _
  linarith

/-- Pinsker corollary of Le Cam's two-point lower bound. -/
theorem le_cam_two_point_pinsker {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {θ₀ θ₁ : E} {s : ℝ} {θhat : X → E}
    (hfin : InformationTheory.klDiv P₁ P₀ ≠ ⊤)
    (hsep : 2 * s ≤ dist θ₀ θ₁)
    (hmeas : MeasurableSet {x : X | s ≤ dist (θhat x) θ₀}) :
    (1 - Real.sqrt ((InformationTheory.klDiv P₁ P₀).toReal / 2)) / 2 ≤
      max (P₀.real {x | s ≤ dist (θhat x) θ₀}) (P₁.real {x | s ≤ dist (θhat x) θ₁}) := by
  have hlc := le_cam_two_point P₀ P₁ hsep hmeas
  have hp : tvDistMeasure P₀ P₁ ≤ Real.sqrt ((InformationTheory.klDiv P₁ P₀).toReal / 2) := by
    rw [tvDistMeasure_comm]
    exact tvDistMeasure_le_sqrt_half_toReal_klDiv hfin
  linarith

/-- Bretagnolle–Huber corollary of Le Cam's two-point lower bound, remaining nontrivial in the
high-KL regime. -/
theorem le_cam_two_point_bretagnolle_huber {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {θ₀ θ₁ : E} {s : ℝ} {θhat : X → E}
    (hfin : InformationTheory.klDiv P₁ P₀ ≠ ⊤)
    (hsep : 2 * s ≤ dist θ₀ θ₁)
    (hmeas : MeasurableSet {x : X | s ≤ dist (θhat x) θ₀}) :
    (1 / 4 : ℝ) * Real.exp (-(InformationTheory.klDiv P₁ P₀).toReal) ≤
      max (P₀.real {x | s ≤ dist (θhat x) θ₀}) (P₁.real {x | s ≤ dist (θhat x) θ₁}) := by
  have hlc := le_cam_two_point P₀ P₁ hsep hmeas
  have hbh := half_exp_neg_toReal_klDiv_le_one_sub_tvDistMeasure hfin
  rw [tvDistMeasure_comm] at hbh
  linarith

/-- Hellinger corollary of Le Cam's two-point lower bound. -/
theorem le_cam_two_point_hellinger (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {θ₀ θ₁ : E} {s : ℝ} {θhat : X → E}
    (hsep : 2 * s ≤ dist θ₀ θ₁)
    (hmeas : MeasurableSet {x : X | s ≤ dist (θhat x) θ₀}) :
    (1 - Real.sqrt (hellingerSqUnit P₀ P₁ * (2 - hellingerSqUnit P₀ P₁))) / 2 ≤
      max (P₀.real {x | s ≤ dist (θhat x) θ₀}) (P₁.real {x | s ≤ dist (θhat x) θ₁}) := by
  have hlc := le_cam_two_point P₀ P₁ hsep hmeas
  have hH := tvDistMeasure_le_sqrt_hellingerSqUnit_mul P₀ P₁
  linarith

/-- Pearson `χ²`-divergence corollary of Le Cam's two-point lower bound. -/
theorem le_cam_two_point_chiSq {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {θ₀ θ₁ : E} {s : ℝ} {θhat : X → E}
    (hχ : chiSqDivMeasure P₁ P₀ ≠ ⊤)
    (hsep : 2 * s ≤ dist θ₀ θ₁)
    (hmeas : MeasurableSet {x : X | s ≤ dist (θhat x) θ₀}) :
    (1 - Real.sqrt (chiSqDivMeasure P₁ P₀).toReal / 2) / 2 ≤
      max (P₀.real {x | s ≤ dist (θhat x) θ₀}) (P₁.real {x | s ≤ dist (θhat x) θ₁}) := by
  have hlc := le_cam_two_point P₀ P₁ hsep hmeas
  have hchi := two_mul_tvDistMeasure_le_sqrt_toReal_chiSqDiv hχ
  rw [tvDistMeasure_comm] at hchi
  linarith

/-- Minimax risk lower bound over a statistical model `{P θ | θ ∈ Θ}` and an estimator class
`Estim`: any two parameters `θ₀, θ₁ ∈ Θ` with `2 s ≤ dist (T θ₀) (T θ₁)` force the minimax
exceedance probability to be at least `(1 - d_TV(P θ₀, P θ₁)) / 2`. -/
theorem le_cam_two_point_minimax {β : Type*}
    {Θ : Set β} (P : β → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    {T : β → E} {Estim : Set (X → E)} {θ₀ θ₁ : β} {s : ℝ}
    (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ)
    (hsep : 2 * s ≤ dist (T θ₀) (T θ₁))
    (hEstim : Estim.Nonempty)
    (hmeas : ∀ θhat ∈ Estim, MeasurableSet {x : X | s ≤ dist (θhat x) (T θ₀)}) :
    (1 - tvDistMeasure (P θ₀) (P θ₁)) / 2 ≤
      sInf {r : ℝ | ∃ θhat ∈ Estim,
        r = sSup {q : ℝ | ∃ θ ∈ Θ, q = (P θ).real {x | s ≤ dist (θhat x) (T θ)}}} := by
  obtain ⟨θhat₀, hθhat₀⟩ := hEstim
  refine le_csInf ⟨_, θhat₀, hθhat₀, rfl⟩ ?_
  rintro r ⟨θhat, hθhat, rfl⟩
  have hbdd : BddAbove {q : ℝ | ∃ θ ∈ Θ, q = (P θ).real {x | s ≤ dist (θhat x) (T θ)}} := by
    refine ⟨1, ?_⟩
    rintro q ⟨θ, _, rfl⟩
    exact measureReal_le_one
  have h0 : (P θ₀).real {x | s ≤ dist (θhat x) (T θ₀)} ≤
      sSup {q : ℝ | ∃ θ ∈ Θ, q = (P θ).real {x | s ≤ dist (θhat x) (T θ)}} :=
    le_csSup hbdd ⟨θ₀, hθ₀, rfl⟩
  have h1 : (P θ₁).real {x | s ≤ dist (θhat x) (T θ₁)} ≤
      sSup {q : ℝ | ∃ θ ∈ Θ, q = (P θ).real {x | s ≤ dist (θhat x) (T θ)}} :=
    le_csSup hbdd ⟨θ₁, hθ₁, rfl⟩
  exact (le_cam_two_point (P θ₀) (P θ₁) hsep (hmeas θhat hθhat)).trans (max_le h0 h1)

end LeCamTwoPoint

/-! ### Section 7: Concrete Non-Vacuity & Sharpness Witnesses -/

section Witness

/-- Concrete equal-variance Gaussian witness (`N(0, 1)` vs `N(1, 1)`) verifying strict
positivity, finiteness, and strict ordering across the entire unified divergence comparison
chain: `0 < 2 H²(P, Q) < D_KL(P ‖ Q) < log(1 + χ²(P ‖ Q)) < χ²(P ‖ Q) < ∞`, together with
`0 < d_TV(P, Q) < 1` and `0 < D_{1/2}(P ‖ Q), D_2(P ‖ Q) < ∞`. -/
theorem exists_gaussian_comparison_chain_witness :
    ∃ P Q : Measure ℝ,
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      0 < hellingerSqUnit P Q ∧
      0 < tvDistMeasure P Q ∧ tvDistMeasure P Q < 1 ∧
      0 < InformationTheory.renyiDiv (1 / 2) P Q ∧
      InformationTheory.renyiDiv (1 / 2) P Q < ⊤ ∧
      0 < InformationTheory.klDiv P Q ∧
      InformationTheory.klDiv P Q < ⊤ ∧
      0 < InformationTheory.renyiDiv 2 P Q ∧
      InformationTheory.renyiDiv 2 P Q < ⊤ ∧
      0 < chiSqDivMeasure P Q ∧
      chiSqDivMeasure P Q < ⊤ ∧
      2 * hellingerSqUnit P Q < (InformationTheory.klDiv P Q).toReal ∧
      (InformationTheory.klDiv P Q).toReal < Real.log (1 + (chiSqDivMeasure P Q).toReal) ∧
      Real.log (1 + (chiSqDivMeasure P Q).toReal) < (chiSqDivMeasure P Q).toReal := by
  let P : Measure ℝ := gaussianReal 0 1
  let Q : Measure ℝ := gaussianReal 1 1
  have hv : (1 : ℝ≥0) ≠ 0 := by norm_num
  have haff : hellingerAffinity P Q = Real.exp (-(1 / 8 : ℝ)) := by
    simpa [P, Q] using hellingerAffinity_gaussianReal_same_var (0 : ℝ) 1 hv
  have hH : hellingerSqUnit P Q = 1 - Real.exp (-(1 / 8 : ℝ)) := by
    rw [hellingerSqUnit_eq_one_sub_hellingerAffinity, haff]
  have hH_pos : 0 < hellingerSqUnit P Q := by
    rw [hH]
    have hlt : Real.exp (-(1 / 8 : ℝ)) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
    linarith
  have hkl : InformationTheory.klDiv P Q = ENNReal.ofReal (1 / 2 : ℝ) := by
    have h := InformationTheory.klDiv_gaussianReal_same_var (0 : ℝ) 1 hv
    have hval : ((0 : ℝ) - 1) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) = 1 / 2 := by norm_num
    simpa [P, Q, hval] using h
  have hkl_toReal : (InformationTheory.klDiv P Q).toReal = 1 / 2 := by
    rw [hkl, ENNReal.toReal_ofReal (by norm_num)]
  have hkl_ne_top : InformationTheory.klDiv P Q ≠ ⊤ := by
    rw [hkl]; exact ENNReal.ofReal_ne_top
  have hchi : chiSqDivMeasure P Q = ENNReal.ofReal (Real.exp 1 - 1) := by
    have h := chiSqDivMeasure_gaussianReal_same_var (0 : ℝ) 1 hv
    have hval : ((0 : ℝ) - 1) ^ 2 / ((1 : ℝ≥0) : ℝ) = 1 := by norm_num
    simpa [P, Q, hval] using h
  have hexp1_gt : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have hchi_toReal : (chiSqDivMeasure P Q).toReal = Real.exp 1 - 1 := by
    rw [hchi, ENNReal.toReal_ofReal (by linarith)]
  have hchi_ne_top : chiSqDivMeasure P Q ≠ ⊤ := by
    rw [hchi]; exact ENNReal.ofReal_ne_top
  have hrenyi_half : InformationTheory.renyiDiv (1 / 2) P Q = ENNReal.ofReal (1 / 4 : ℝ) := by
    have hpos : 0 < hellingerAffinity P Q := by rw [haff]; exact Real.exp_pos _
    rw [renyiDiv_half_eq_ofReal_neg_two_mul_log_hellingerAffinity hpos, haff, Real.log_exp]
    congr 1; norm_num
  have hrenyi_two : InformationTheory.renyiDiv 2 P Q = ENNReal.ofReal 1 := by
    rw [renyiDiv_two_eq_ofReal_log_one_add_chiSqDiv hchi_ne_top, hchi_toReal,
      show 1 + (Real.exp 1 - 1) = Real.exp 1 by ring, Real.log_exp]
  refine ⟨P, Q, inferInstance, inferInstance, hH_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le hH_pos (hellingerSqUnit_le_tvDistMeasure P Q)
  · have hbh := bretagnolle_huber hkl_ne_top
    have hexp_le : Real.exp (-(InformationTheory.klDiv P Q).toReal) ≤ 1 := by
      rw [hkl_toReal, Real.exp_le_one_iff]; norm_num
    have hnn : 0 ≤ 1 - Real.exp (-(InformationTheory.klDiv P Q).toReal) := by linarith
    have hlt : 1 - Real.exp (-(InformationTheory.klDiv P Q).toReal) < 1 := by
      have hexp : 0 < Real.exp (-(InformationTheory.klDiv P Q).toReal) := Real.exp_pos _
      linarith
    have hsqrt : Real.sqrt (1 - Real.exp (-(InformationTheory.klDiv P Q).toReal)) < 1 :=
      (Real.sqrt_lt_sqrt hnn hlt).trans_eq Real.sqrt_one
    exact lt_of_le_of_lt hbh hsqrt
  · rw [hrenyi_half, ENNReal.ofReal_pos]; norm_num
  · rw [hrenyi_half]; exact ENNReal.ofReal_lt_top
  · rw [hkl, ENNReal.ofReal_pos]; norm_num
  · rw [hkl]; exact ENNReal.ofReal_lt_top
  · rw [hrenyi_two, ENNReal.ofReal_pos]; norm_num
  · rw [hrenyi_two]; exact ENNReal.ofReal_lt_top
  · rw [hchi, ENNReal.ofReal_pos]; linarith
  · rw [hchi]; exact ENNReal.ofReal_lt_top
  · rw [hH, hkl_toReal]
    have hle : (-(1 / 8 : ℝ)) + 1 ≤ Real.exp (-(1 / 8 : ℝ)) := Real.add_one_le_exp _
    linarith
  · rw [hkl_toReal, hchi_toReal, show 1 + (Real.exp 1 - 1) = Real.exp 1 by ring, Real.log_exp]
    norm_num
  · rw [hchi_toReal, show 1 + (Real.exp 1 - 1) = Real.exp 1 by ring, Real.log_exp]
    linarith

end Witness

end InformationTheory.UnifiedDiv

end
