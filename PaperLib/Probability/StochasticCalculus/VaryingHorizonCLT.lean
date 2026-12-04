module

public import PaperLib.Probability.StochasticCalculus.MultiExponentialCLT

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Process.AccumulatedEnergy
import TauCeti.Probability.Process.HittingTime

/-!
# Varying-Horizon Continuous-Time Local-Martingale Bernstein Bounds and Central Limit Theorem

This module extends the multidimensional Brownian Itô exponential supermartingale and fixed-horizon
central limit theory of `PaperLib.Probability.StochasticCalculus.MultiExponentialCLT` to
non-asymptotic Bernstein–Freedman concentration inequalities, diverging observation horizons
`T : ℕ → ℝ≥0`, and characteristic-function Slutsky stability on `ℝ`:

1. **Continuous-time multidimensional Bernstein–Freedman tail bounds**:
   for any finite family of mutually independent filtered Brownian motions
   `hB : IsFilteredIndepPreBrownian ℱ B P` with almost surely continuous paths and locally
   Brownian-integrable integrands `H`, splitting onto `{multiItoQuadVar H T ≤ v}` and applying
   Markov's inequality to the Doléans–Dade real exponential supermartingale yields scalar tail
   bounds (`measure_abs_multiLocalItoIntegral_ge_le_add_quadVar`,
   `measure_abs_multiLocalItoIntegral_gt_le_add_quadVar`, and `Measure.real` / almost-surely
   bounded quadratic-variation counterparts) as well as Euclidean vector-norm tail bounds across
   finite families `G : κ → ι → ℝ≥0 → Ω → ℝ`
   (`measure_sqrt_sum_sq_multiLocalItoIntegral_ge_le_add_quadVar`,
   `measureReal_sqrt_sum_sq_multiLocalItoIntegral_gt_le_add_quadVar`).
2. **Küchler–Sørensen varying-horizon multidimensional local-martingale CLT**:
   raw-filtration stopping-time localization `exists_isStoppingTime_multiItoQuadVar_le` combined
   with the complex Doléans–Dade exponential martingale identity at stage-dependent horizons `T N`
   yields `tendstoInDistribution_multiLocalItoIntegral_of_quadVar_tendsto_horizon` (and its
   `Measure.real` wrapper
   `tendstoInDistribution_multiLocalItoIntegral_of_quadVar_tendsto_horizon_real`) whenever
   `multiItoQuadVar (H N) (T N)` converges in probability to `v ≥ 0`.
3. **Characteristic-function Slutsky stability on `ℝ` and Wiener-space applications**:
   `tendstoInDistribution_real_of_prob_sub_tendsto_zero`,
   `tendstoInDistribution_of_prob_sub_tendsto_zero`, and
   `tendstoInDistribution_of_measure_sub_tendsto_zero` transfer `TendstoInDistribution` across
   `o_P(1)` perturbations via Lévy's continuity theorem; `itoQuadVar_const`,
   `multiItoQuadVar_const`, `tendstoInDistribution_piGluedWiener_inv_sqrt_succ`, and
   `gaussianReal_zero_zero_eq_dirac_and_ne_std` instantiate the varying-horizon CLT on
   `piGluedWienerProcess` at `T N = N + 1` and establish sharpness at `v = 0`.

## Main declarations

* `IsFilteredIndepPreBrownian.measure_abs_multiLocalItoIntegral_ge_le_add_quadVar`,
  `IsFilteredIndepPreBrownian.measure_abs_multiLocalItoIntegral_gt_le_add_quadVar`,
  `IsFilteredIndepPreBrownian.measureReal_abs_multiLocalItoIntegral_ge_le_add_quadVar`,
  `IsFilteredIndepPreBrownian.measureReal_abs_multiLocalItoIntegral_gt_le_add_quadVar`,
  `IsFilteredIndepPreBrownian.measureReal_abs_multiLocalItoIntegral_ge_le_of_quadVar_le`,
  `IsFilteredIndepPreBrownian.measureReal_abs_multiLocalItoIntegral_gt_le_of_quadVar_le`
* `IsFilteredIndepPreBrownian.measure_sqrt_sum_sq_multiLocalItoIntegral_ge_le_add_quadVar`,
  `IsFilteredIndepPreBrownian.measure_sqrt_sum_sq_multiLocalItoIntegral_gt_le_add_quadVar`,
  `IsFilteredIndepPreBrownian.measureReal_sqrt_sum_sq_multiLocalItoIntegral_ge_le_add_quadVar`,
  `IsFilteredIndepPreBrownian.measureReal_sqrt_sum_sq_multiLocalItoIntegral_gt_le_add_quadVar`
* `ProbabilityTheory.exists_isStoppingTime_multiItoQuadVar_le`,
  `ProbabilityTheory.tendstoInDistribution_multiLocalItoIntegral_of_quadVar_tendsto_horizon_real`,
  `ProbabilityTheory.tendstoInDistribution_multiLocalItoIntegral_of_quadVar_tendsto_horizon`
* `ProbabilityTheory.tendstoInDistribution_real_of_prob_sub_tendsto_zero`,
  `ProbabilityTheory.tendstoInDistribution_of_prob_sub_tendsto_zero`,
  `ProbabilityTheory.tendstoInDistribution_of_measure_sub_tendsto_zero`
* `ProbabilityTheory.itoQuadVar_const`, `ProbabilityTheory.multiItoQuadVar_const`,
  `ProbabilityTheory.tendstoInDistribution_piGluedWiener_inv_sqrt_succ`,
  `ProbabilityTheory.gaussianReal_zero_zero_eq_dirac_and_ne_std`

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer, 1999,
  Ch. IV, §3 (exponential martingale / Bernstein inequality).
* U. Küchler and M. Sørensen, "A note on limit theorems for multivariate martingales,"
  *Bernoulli* 5(3) (1999), 483–493 (multivariate continuous-time martingale CLT).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

namespace IsFilteredIndepPreBrownian

/-! ### Continuous-Time Multidimensional Bernstein–Freedman Tail Bounds -/

section BernsteinBounds

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B H : ι → ℝ≥0 → Ω → ℝ}

/-- **Continuous-time multidimensional Bernstein–Freedman inequality (`≤` threshold, `Measure`)**:
for any horizon `T : ℝ≥0`, threshold `a ≥ 0`, and quadratic-variation cap `v > 0`,
`P {ω | a ≤ |M_T ω|} ≤ ENNReal.ofReal (2 * exp (-(a ^ 2 / (2 * v)))) + P {ω | v < ⟨M⟩_T ω}`. -/
theorem measure_abs_multiLocalItoIntegral_ge_le_add_quadVar
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    (T : ℝ≥0) {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) :
    P {ω | a ≤ |multiLocalItoIntegral hB H T ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-(a ^ 2 / (2 * v)))) +
        P {ω | v < multiItoQuadVar H T ω} := by
  have hside (s : ℝ) (hs : |s| = 1) :
      P {ω | a ≤ s * multiLocalItoIntegral hB H T ω ∧ multiItoQuadVar H T ω ≤ v} ≤
        ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * v)))) := by
    let lam : ℝ := s * (a / v)
    have hlam_sq : lam ^ 2 = a ^ 2 / v ^ 2 := by
      dsimp only [lam]; rw [mul_pow, ← sq_abs s, hs, one_pow, one_mul, div_pow]
    have hlint := hB.lintegral_exp_multiLocalItoIntegral_sub_half_quadVar_le_one hc hH lam T
    have hmeas := (hB.integral_exp_multiLocalItoIntegral_sub_half_quadVar_le_one hc hH lam T).1
      |>.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hsub : {ω | a ≤ s * multiLocalItoIntegral hB H T ω ∧ multiItoQuadVar H T ω ≤ v} ⊆
        {ω | ENNReal.ofReal (Real.exp (a ^ 2 / (2 * v))) ≤
          ENNReal.ofReal (Real.exp (lam * multiLocalItoIntegral hB H T ω -
            lam ^ 2 / 2 * multiItoQuadVar H T ω))} := fun ω ⟨h1, h2⟩ ↦
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
        have h1' : a ^ 2 / v ≤ lam * multiLocalItoIntegral hB H T ω :=
          (by ring : a ^ 2 / v = a / v * a).trans_le
            ((mul_le_mul_of_nonneg_left h1 (div_nonneg ha hv.le)).trans_eq
              (by dsimp only [lam]; ring))
        have h2' : lam ^ 2 / 2 * multiItoQuadVar H T ω ≤ a ^ 2 / (2 * v) := by
          rw [hlam_sq]
          exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq
            (by have hv0 : v ≠ 0 := hv.ne'; field_simp)
        linarith [show a ^ 2 / v - a ^ 2 / (2 * v) = a ^ 2 / (2 * v) by ring]))
    rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ENNReal.le_inv_iff_mul_le,
      mul_comm]
    exact (mul_le_mul_right (measure_mono hsub) _).trans
      ((mul_meas_ge_le_lintegral₀ hmeas _).trans hlint)
  have hunion : {ω | a ≤ |multiLocalItoIntegral hB H T ω|} ⊆
      ({ω | a ≤ (1 : ℝ) * multiLocalItoIntegral hB H T ω ∧ multiItoQuadVar H T ω ≤ v} ∪
       {ω | a ≤ (-1 : ℝ) * multiLocalItoIntegral hB H T ω ∧ multiItoQuadVar H T ω ≤ v}) ∪
      {ω | v < multiItoQuadVar H T ω} := fun ω hω ↦ by
    simp only [mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_cases hQ : multiItoQuadVar H T ω ≤ v
    · rcases le_abs.mp hω with hpos | hneg
      · exact Or.inl (Or.inl ⟨by simpa only [one_mul] using hpos, hQ⟩)
      · exact Or.inl (Or.inr ⟨by simpa only [neg_one_mul] using hneg, hQ⟩)
    · exact Or.inr (lt_of_not_ge hQ)
  refine (((measure_mono hunion).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))).trans
    (add_le_add (add_le_add (hside 1 (by simp)) (hside (-1) (by simp))) le_rfl)).trans_eq ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← two_mul]

/-- **Continuous-time multidimensional Bernstein–Freedman inequality (`<` threshold, `Measure`)**:
for any horizon `T : ℝ≥0`, threshold `a ≥ 0`, and quadratic-variation cap `v > 0`,
`P {ω | a < |M_T ω|} ≤ ENNReal.ofReal (2 * exp (-(a ^ 2 / (2 * v)))) + P {ω | v < ⟨M⟩_T ω}`. -/
theorem measure_abs_multiLocalItoIntegral_gt_le_add_quadVar
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    (T : ℝ≥0) {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) :
    P {ω | a < |multiLocalItoIntegral hB H T ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-(a ^ 2 / (2 * v)))) +
        P {ω | v < multiItoQuadVar H T ω} :=
  (measure_mono fun _ hω ↦ by simp only [mem_ofPred_eq] at hω ⊢; exact le_of_lt hω).trans
    (hB.measure_abs_multiLocalItoIntegral_ge_le_add_quadVar hc hH T ha hv)

/-- **Continuous-time multidimensional Bernstein–Freedman inequality (`≤`, `Measure.real`)**:
real-probability counterpart of `measure_abs_multiLocalItoIntegral_ge_le_add_quadVar`. -/
theorem measureReal_abs_multiLocalItoIntegral_ge_le_add_quadVar
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    (T : ℝ≥0) {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) :
    P.real {ω | a ≤ |multiLocalItoIntegral hB H T ω|} ≤
      2 * Real.exp (-(a ^ 2 / (2 * v))) + P.real {ω | v < multiItoQuadVar H T ω} := by
  have := hB.isProbabilityMeasure
  have hle := hB.measure_abs_multiLocalItoIntegral_ge_le_add_quadVar hc hH T ha hv
  have hfin : ENNReal.ofReal (2 * Real.exp (-(a ^ 2 / (2 * v)))) +
      P {ω | v < multiItoQuadVar H T ω} ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, measure_ne_top P _⟩
  simpa only [Measure.real_def, ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top P _),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.exp (-(a ^ 2 / (2 * v))))] using
    ENNReal.toReal_mono hfin hle

/-- **Continuous-time multidimensional Bernstein–Freedman inequality (`<`, `Measure.real`)**:
real-probability counterpart of `measure_abs_multiLocalItoIntegral_gt_le_add_quadVar`. -/
theorem measureReal_abs_multiLocalItoIntegral_gt_le_add_quadVar
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    (T : ℝ≥0) {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) :
    P.real {ω | a < |multiLocalItoIntegral hB H T ω|} ≤
      2 * Real.exp (-(a ^ 2 / (2 * v))) + P.real {ω | v < multiItoQuadVar H T ω} := by
  have := hB.isProbabilityMeasure
  refine (measureReal_mono fun _ hω ↦ ?_).trans
    (hB.measureReal_abs_multiLocalItoIntegral_ge_le_add_quadVar hc hH T ha hv)
  simp only [mem_ofPred_eq] at hω ⊢; exact le_of_lt hω

/-- Sub-Gaussian tail bound (`≤` threshold) when `multiItoQuadVar H T ≤ v` holds `P`-almost
everywhere. -/
theorem measureReal_abs_multiLocalItoIntegral_ge_le_of_quadVar_le
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    (T : ℝ≥0) {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v)
    (hQv : ∀ᵐ ω ∂P, multiItoQuadVar H T ω ≤ v) :
    P.real {ω | a ≤ |multiLocalItoIntegral hB H T ω|} ≤
      2 * Real.exp (-(a ^ 2 / (2 * v))) := by
  have hnull : P {ω | v < multiItoQuadVar H T ω} = 0 :=
    measure_mono_null (fun _ hω ↦ not_le_of_gt hω) (ae_iff.mp hQv)
  simpa only [Measure.real_def, hnull, ENNReal.toReal_zero, add_zero] using
    hB.measureReal_abs_multiLocalItoIntegral_ge_le_add_quadVar hc hH T ha hv

/-- Sub-Gaussian tail bound (`<` threshold) when `multiItoQuadVar H T ≤ v` holds `P`-almost
everywhere. -/
theorem measureReal_abs_multiLocalItoIntegral_gt_le_of_quadVar_le
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    (T : ℝ≥0) {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v)
    (hQv : ∀ᵐ ω ∂P, multiItoQuadVar H T ω ≤ v) :
    P.real {ω | a < |multiLocalItoIntegral hB H T ω|} ≤
      2 * Real.exp (-(a ^ 2 / (2 * v))) := by
  have := hB.isProbabilityMeasure
  refine (measureReal_mono fun _ hω ↦ ?_).trans
    (hB.measureReal_abs_multiLocalItoIntegral_ge_le_of_quadVar_le hc hH T ha hv hQv)
  simp only [mem_ofPred_eq] at hω ⊢; exact le_of_lt hω

/-- **Euclidean vector-norm Bernstein–Freedman inequality (`≤` threshold, `Measure`)**:
for a finite index type `κ` with `0 < Fintype.card κ` and locally Brownian-integrable families
`G : κ → ι → ℝ≥0 → Ω → ℝ`, union-bounding over `j : κ` at threshold `a / √(Fintype.card κ)` yields
`P {ω | a ≤ √(∑ j, M_j(T)^2)} ≤ 2 |κ| exp (-a^2 / (2 |κ| v)) + ∑ j, P {ω | v < ⟨M_j⟩_T}`. -/
theorem measure_sqrt_sum_sq_multiLocalItoIntegral_ge_le_add_quadVar
    {κ : Type*} [Fintype κ] {G : κ → ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hG : ∀ j i, LocallyBrownianIntegrable ℱ P (G j i))
    (hκ : 0 < Fintype.card κ) (T : ℝ≥0) {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) :
    P {ω | a ≤ Real.sqrt (∑ j : κ, (multiLocalItoIntegral hB (G j) T ω) ^ 2)} ≤
      ENNReal.ofReal (2 * (Fintype.card κ : ℝ) *
          Real.exp (-(a ^ 2 / (2 * (Fintype.card κ : ℝ) * v)))) +
        ∑ j : κ, P {ω | v < multiItoQuadVar (G j) T ω} := by
  let d : ℝ := Fintype.card κ
  have hd_pos : 0 < d := Nat.cast_pos.mpr hκ
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have : Nonempty κ := Fintype.card_pos_iff.mp hκ
  have hsub : {ω | a ≤ Real.sqrt (∑ j : κ, (multiLocalItoIntegral hB (G j) T ω) ^ 2)} ⊆
      ⋃ j : κ, {ω | a / Real.sqrt d ≤ |multiLocalItoIntegral hB (G j) T ω|} := fun ω hω ↦ by
    simp only [mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    by_contra hall; push Not at hall
    have hsq_ge : a ^ 2 ≤ ∑ j : κ, (multiLocalItoIntegral hB (G j) T ω) ^ 2 := by
      have hp := pow_le_pow_left₀ ha hω 2
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hp
    have hsq_lt : ∑ j : κ, (multiLocalItoIntegral hB (G j) T ω) ^ 2 < a ^ 2 :=
      (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ by
        have hm := mul_self_lt_mul_self (abs_nonneg _) (hall j)
        rwa [← sq, sq_abs, div_mul_div_comm, ← sq, ← sq, Real.sq_sqrt hd_pos.le] at hm).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            exact mul_div_cancel₀ (a ^ 2) hd_pos.ne')
    exact hsq_lt.not_ge hsq_ge
  have hexp_eq : (a / Real.sqrt d) ^ 2 / (2 * v) = a ^ 2 / (2 * d * v) := by
    rw [div_pow, Real.sq_sqrt hd_pos.le, div_div]; ring
  calc P {ω | a ≤ Real.sqrt (∑ j : κ, (multiLocalItoIntegral hB (G j) T ω) ^ 2)}
      ≤ ∑ j : κ, P {ω | a / Real.sqrt d ≤ |multiLocalItoIntegral hB (G j) T ω|} :=
        (measure_mono hsub).trans (measure_iUnion_fintype_le P _)
    _ ≤ ∑ j : κ, (ENNReal.ofReal (2 * Real.exp (-(a ^ 2 / (2 * d * v)))) +
          P {ω | v < multiItoQuadVar (G j) T ω}) :=
        Finset.sum_le_sum fun j _ ↦ by
          simpa only [hexp_eq] using hB.measure_abs_multiLocalItoIntegral_ge_le_add_quadVar
            hc (hG j) T (div_nonneg ha hsd_pos.le) hv
    _ = ENNReal.ofReal (2 * d * Real.exp (-(a ^ 2 / (2 * d * v)))) +
          ∑ j : κ, P {ω | v < multiItoQuadVar (G j) T ω} := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 2; dsimp only [d]; ring

/-- **Euclidean vector-norm Bernstein–Freedman inequality (`<` threshold, `Measure`)**:
strict-threshold counterpart of `measure_sqrt_sum_sq_multiLocalItoIntegral_ge_le_add_quadVar`. -/
theorem measure_sqrt_sum_sq_multiLocalItoIntegral_gt_le_add_quadVar
    {κ : Type*} [Fintype κ] {G : κ → ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hG : ∀ j i, LocallyBrownianIntegrable ℱ P (G j i))
    (hκ : 0 < Fintype.card κ) (T : ℝ≥0) {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) :
    P {ω | a < Real.sqrt (∑ j : κ, (multiLocalItoIntegral hB (G j) T ω) ^ 2)} ≤
      ENNReal.ofReal (2 * (Fintype.card κ : ℝ) *
          Real.exp (-(a ^ 2 / (2 * (Fintype.card κ : ℝ) * v)))) +
        ∑ j : κ, P {ω | v < multiItoQuadVar (G j) T ω} :=
  (measure_mono fun _ hω ↦ by simp only [mem_ofPred_eq] at hω ⊢; exact le_of_lt hω).trans
    (hB.measure_sqrt_sum_sq_multiLocalItoIntegral_ge_le_add_quadVar hc hG hκ T ha hv)

/-- **Euclidean vector-norm Bernstein–Freedman inequality (`≤` threshold, `Measure.real`)**:
real-probability counterpart of `measure_sqrt_sum_sq_multiLocalItoIntegral_ge_le_add_quadVar`. -/
theorem measureReal_sqrt_sum_sq_multiLocalItoIntegral_ge_le_add_quadVar
    {κ : Type*} [Fintype κ] {G : κ → ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hG : ∀ j i, LocallyBrownianIntegrable ℱ P (G j i))
    (hκ : 0 < Fintype.card κ) (T : ℝ≥0) {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) :
    P.real {ω | a ≤ Real.sqrt (∑ j : κ, (multiLocalItoIntegral hB (G j) T ω) ^ 2)} ≤
      2 * (Fintype.card κ : ℝ) *
          Real.exp (-(a ^ 2 / (2 * (Fintype.card κ : ℝ) * v))) +
        ∑ j : κ, P.real {ω | v < multiItoQuadVar (G j) T ω} := by
  have := hB.isProbabilityMeasure
  have hle := hB.measure_sqrt_sum_sq_multiLocalItoIntegral_ge_le_add_quadVar hc hG hκ T ha hv
  have hsum_fin : (∑ j : κ, P {ω | v < multiItoQuadVar (G j) T ω}) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun j _ ↦ measure_ne_top P _
  have hfin : ENNReal.ofReal (2 * (Fintype.card κ : ℝ) *
        Real.exp (-(a ^ 2 / (2 * (Fintype.card κ : ℝ) * v)))) +
      ∑ j : κ, P {ω | v < multiItoQuadVar (G j) T ω} ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hsum_fin⟩
  have htr := ENNReal.toReal_mono hfin hle
  rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top hsum_fin,
    ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_sum fun j _ ↦ measure_ne_top P _] at htr

/-- **Euclidean vector-norm Bernstein–Freedman inequality (`<` threshold, `Measure.real`)**:
real-probability counterpart of `measure_sqrt_sum_sq_multiLocalItoIntegral_gt_le_add_quadVar`. -/
theorem measureReal_sqrt_sum_sq_multiLocalItoIntegral_gt_le_add_quadVar
    {κ : Type*} [Fintype κ] {G : κ → ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hG : ∀ j i, LocallyBrownianIntegrable ℱ P (G j i))
    (hκ : 0 < Fintype.card κ) (T : ℝ≥0) {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) :
    P.real {ω | a < Real.sqrt (∑ j : κ, (multiLocalItoIntegral hB (G j) T ω) ^ 2)} ≤
      2 * (Fintype.card κ : ℝ) *
          Real.exp (-(a ^ 2 / (2 * (Fintype.card κ : ℝ) * v))) +
        ∑ j : κ, P.real {ω | v < multiItoQuadVar (G j) T ω} := by
  have := hB.isProbabilityMeasure
  refine (measureReal_mono fun _ hω ↦ ?_).trans
    (hB.measureReal_sqrt_sum_sq_multiLocalItoIntegral_ge_le_add_quadVar hc hG hκ T ha hv)
  simp only [mem_ofPred_eq] at hω ⊢; exact le_of_lt hω

end BernsteinBounds

end IsFilteredIndepPreBrownian

/-! ### Varying-Horizon Continuous-Time Multidimensional Local-Martingale CLT -/

section VaryingHorizonCLT

/-- Pathwise time continuity of `nnvolume.accumulatedEnergy (nnvolume.finiteEnergyCutoff h)`. -/
private lemma continuous_accumulatedEnergy_cutoff {Ω : Type*} (h : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Continuous (fun t ↦ nnvolume.accumulatedEnergy (nnvolume.finiteEnergyCutoff h) t ω) := by
  let E₁ (t : ℝ≥0) : ℝ≥0∞ := nnvolume.accumulatedEnergy (nnvolume.finiteEnergyCutoff h) t ω
  have hcut_le (u : ℝ≥0) : E₁ u ≤ nnvolume.accumulatedEnergy h u ω := by
    simp only [E₁, Measure.accumulatedEnergy_def]; refine lintegral_mono fun s ↦ ?_
    by_cases hs : nnvolume.accumulatedEnergy h s ω < ∞
    · rw [Measure.finiteEnergyCutoff_of_lt_top hs]
    · rw [Measure.finiteEnergyCutoff_of_eq_top (top_le_iff.mp (le_of_not_gt hs))]; simp
  refine continuous_iff_continuousAt.mpr fun t ↦ continuousAt_iff_continuous_left_right.mpr
    ⟨continuousWithinAt_Iio_iff_Iic.mp (nnvolume.isLeftContinuous_accumulatedEnergy _ ω t), ?_⟩
  by_cases htop : E₁ t = ∞
  · refine (tendsto_const_nhds (x := E₁ t)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : t ≤ s)
    exact htop.trans (top_le_iff.mp (htop ▸ nnvolume.monotone_accumulatedEnergy _ ω hs)).symm
  · have hdisj {s : ℝ≥0} : Disjoint (Set.Iic t) (Set.Ioc t s) :=
      disjoint_left.mpr fun _ h1 h2 ↦ h1.not_gt h2.1
    by_cases hex : ∃ u > t, nnvolume.accumulatedEnergy h u ω < ∞
    · obtain ⟨u, htu, hu_fin⟩ := hex
      have hdom :
          ∫⁻ r, ‖nnvolume.finiteEnergyCutoff h r ω‖ₑ ^ 2 ∂(nnvolume.restrict (Set.Iic u)) ≠ ∞ := by
        have hlt : E₁ u < ∞ := (hcut_le u).trans_lt hu_fin
        dsimp only [E₁] at hlt; rw [Measure.accumulatedEnergy_def] at hlt; exact hlt.ne
      have hsub : Tendsto (fun s : ℝ≥0 ↦ ((s - t : ℝ≥0) : ℝ≥0∞)) (𝓝[≥] t) (𝓝 0) := by
        have hcont : Continuous (fun s : ℝ≥0 ↦ ((s - t : ℝ≥0) : ℝ≥0∞)) :=
          ENNReal.continuous_coe.comp (continuous_id.sub continuous_const)
        simpa only [tsub_self, ENNReal.coe_zero] using
          (hcont.tendsto t).mono_left nhdsWithin_le_nhds
      have hmeas_zero :
          Tendsto ((nnvolume.restrict (Set.Iic u)) ∘ fun s ↦ Set.Ioc t s) (𝓝[≥] t) (𝓝 0) := by
        refine hsub.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htu)] with s (hsu : s < u)
        dsimp only [Function.comp_apply]
        rw [Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Iic, min_eq_left hsu.le,
          nnvolume_Ioc]
      refine ((by simpa using tendsto_const_nhds.add (tendsto_setLIntegral_zero hdom hmeas_zero) :
          Tendsto (fun s ↦ E₁ t + ∫⁻ r in Set.Ioc t s,
            ‖nnvolume.finiteEnergyCutoff h r ω‖ₑ ^ 2 ∂(nnvolume.restrict (Set.Iic u)))
            (𝓝[≥] t) (𝓝 (E₁ t)))).congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds htu)]
        with s (hts : t ≤ s) (hsu : s < u)
      dsimp only [E₁]; simp only [Measure.accumulatedEnergy_def]
      rw [Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Iic, min_eq_left hsu.le,
        ← lintegral_union measurableSet_Ioc hdisj, Set.Iic_union_Ioc_eq_Iic hts]
    · push Not at hex
      refine (tendsto_const_nhds (x := E₁ t)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hts : t ≤ s)
      dsimp only [E₁]; simp only [Measure.accumulatedEnergy_def]
      rw [← Set.Iic_union_Ioc_eq_Iic hts, lintegral_union measurableSet_Ioc hdisj,
        setLIntegral_congr_fun measurableSet_Ioc (g := 0) fun r hr ↦ by
          simp [Measure.finiteEnergyCutoff_of_eq_top (top_le_iff.mp (hex r hr.1))]]; simp

/-- **Raw-filtration stopping-time localization of `multiItoQuadVar`**:
for any finite family of locally Brownian-integrable integrands `H` on a raw filtration `ℱ`
(without right-continuity or completeness assumptions) and any threshold `R > 0`, there exists an
`ℱ`-stopping time `τ` such that `multiItoQuadVar` stopped at `τ` is almost everywhere at most `R`
at every horizon `T`, while `multiItoQuadVar H T ω < R` implies `T < τ ω` almost everywhere. -/
theorem exists_isStoppingTime_multiItoQuadVar_le {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    {R : ℝ} (hR : 0 < R) :
    ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ τ ∧
      (∀ T : ℝ≥0, ∀ᵐ ω ∂P,
        multiItoQuadVar (fun i t ω' ↦ if (t : WithTop ℝ≥0) ≤ τ ω' then H i t ω' else 0) T ω ≤ R) ∧
      (∀ T : ℝ≥0, ∀ᵐ ω ∂P, multiItoQuadVar H T ω < R → (T : WithTop ℝ≥0) < τ ω) := by
  classical
  let Etot : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω ↦
    ∑ i : ι, nnvolume.accumulatedEnergy (nnvolume.finiteEnergyCutoff (H i)) t ω
  have hcont_b (ω : Ω) :
      Continuous (fun t ↦ (ENNReal.orderIsoUnitIntervalBirational (Etot t ω) : ℝ)) :=
    (continuous_subtype_val.comp ENNReal.orderIsoUnitIntervalBirational.toHomeomorph.continuous
      ).comp (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_accumulatedEnergy_cutoff (H i) ω)
  let R_enn : ℝ≥0∞ := ENNReal.ofReal R
  let birat : ℝ≥0 → Ω → ℝ := fun t ω ↦ ENNReal.orderIsoUnitIntervalBirational (Etot t ω)
  let τ : Ω → WithTop ℝ≥0 :=
    hittingAfter birat (Set.Ici (ENNReal.orderIsoUnitIntervalBirational R_enn : ℝ)) 0
  have hτ_stop : IsStoppingTime ℱ τ :=
    Adapted.isStoppingTime_hittingAfter_of_isClosed
      (fun t ↦ (continuous_subtype_val.comp
        ENNReal.orderIsoUnitIntervalBirational.toHomeomorph.continuous).measurable.comp
        (Finset.measurable_sum Finset.univ fun i _ ↦
          (((hH i).isStronglyPredictable.finiteEnergyCutoff nnvolume).isStronglyProgressive
            |>.isStronglyPredictable_accumulatedEnergy nnvolume).stronglyAdapted.adapted t))
      hcont_b isClosed_Ici 0
  have hle_at_hit {ω : Ω} {u : ℝ≥0} (hu : (u : WithTop ℝ≥0) ≤ τ ω) : Etot u ω ≤ R_enn := by
    by_contra hgt
    have hu_pos : 0 < u := pos_iff_ne_zero.mpr fun h0 ↦ hgt (by simp [Etot, h0])
    have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu_pos⟩
    have hle_lt : ∀ᶠ s in 𝓝[<] u, birat s ω ≤
        (ENNReal.orderIsoUnitIntervalBirational R_enn : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with s (hsu : s < u)
      by_contra hgt_s; push Not at hgt_s
      exact (WithTop.coe_lt_coe.mpr hsu).not_ge (hu.trans (hittingAfter_le_of_mem bot_le hgt_s.le))
    have hlim := le_of_tendsto
      ((hcont_b ω).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hle_lt
    change birat u ω ≤ (ENNReal.orderIsoUnitIntervalBirational R_enn : ℝ) at hlim
    rw [Subtype.coe_le_coe, OrderIso.le_iff_le] at hlim; exact hgt hlim
  have hE_eq_Q (T : ℝ≥0) : ∀ᵐ ω ∂P, ∀ u ≤ T,
      Etot u ω = ENNReal.ofReal (multiItoQuadVar H u ω) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hH i).ae_integrableOn_sq] with ω hsq u huT
    rw [multiItoQuadVar_apply, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ itoQuadVar_nonneg _ u ω]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfinT : nnvolume.accumulatedEnergy (H i) T ω < ∞ := by
      rw [Measure.accumulatedEnergy_def]; dsimp only
      rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc, NNReal.bot_eq_zero]
      simpa only [← eNorm_pow] using hasFiniteIntegral_iff_eNorm.mp (hsq i T).2
    rw [Measure.accumulatedEnergy_def]; dsimp only
    rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc, NNReal.bot_eq_zero, itoQuadVar_apply,
      ofReal_integral_eq_lintegral_ofReal (hsq i u) (.of_forall fun _ ↦ sq_nonneg _)]
    exact setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      have hfeq : nnvolume.finiteEnergyCutoff (H i) s ω = H i s ω :=
        nnvolume.finiteEnergyCutoff_eqOn hfinT (hs.2.trans huT)
      rw [hfeq, ← Real.eNorm_eq_ofReal (sq_nonneg _), eNorm_pow]
  refine ⟨τ, hτ_stop, fun T ↦ ?_, fun T ↦ ?_⟩
  · filter_upwards [hE_eq_Q T, (stoppedProcess_multiItoQuadVar_indist hH τ).ae_eq_eval T]
      with ω hEQ hstopQ
    rw [← hstopQ]
    by_cases hT : (T : WithTop ℝ≥0) ≤ τ ω
    · rw [stoppedProcess_eq_of_le hT]
      exact (ENNReal.ofReal_le_ofReal_iff hR.le).mp ((hEQ T le_rfl).symm.trans_le (hle_at_hit hT))
    · have hlt := lt_of_not_ge hT
      obtain ⟨u, hu_eq, _, _⟩ := isClosed_Ici.exists_hittingAfter_eq (hcont_b ω) hlt.ne_top
      have hu_eq' : τ ω = u := hu_eq
      rw [stoppedProcess_eq_of_ge hlt.le, show (τ ω).untopA = u by rw [hu_eq']; rfl]
      exact (ENNReal.ofReal_le_ofReal_iff hR.le).mp
        ((hEQ u (WithTop.coe_le_coe.mp (hu_eq' ▸ hlt.le))).symm.trans_le
          (hle_at_hit hu_eq'.symm.le))
  · filter_upwards [hE_eq_Q T] with ω hEQ hltR
    by_contra hge
    obtain ⟨u, hu_mem, hb_ge⟩ :=
      (isClosed_Ici.hittingAfter_le_iff (hcont_b ω)).mp (le_of_not_gt hge)
    change (ENNReal.orderIsoUnitIntervalBirational R_enn : ℝ) ≤ birat u ω at hb_ge
    rw [Subtype.coe_le_coe, OrderIso.le_iff_le] at hb_ge
    exact ((hb_ge.trans (Finset.sum_le_sum fun i _ ↦
      nnvolume.monotone_accumulatedEnergy _ ω hu_mem.2)).trans_eq (hEQ T le_rfl)).not_gt
      ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hltR)

/-- **Küchler–Sørensen varying-horizon multidimensional local-martingale CLT (`Measure.real`)**:
for a sequence of probability spaces `(Ω N, mΩ N, P N)` carrying filtrations `ℱ N`, finite
families of independent Brownian motions `hB N` with almost surely continuous coordinate paths,
locally Brownian-integrable integrands `H N`, and stage-dependent horizons `T : ℕ → ℝ≥0`, if
`(P N).real {ω | ε < |multiItoQuadVar (H N) (T N) ω - v|} → 0` for every `ε > 0` where `v ≥ 0`,
then `multiLocalItoIntegral (hB N) (H N) (T N)` converges in distribution to
`gaussianReal 0 ⟨v, hv⟩`. -/
theorem tendstoInDistribution_multiLocalItoIntegral_of_quadVar_tendsto_horizon_real
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N, Filtration ℝ≥0 (mΩ N)} {ι : ℕ → Type*} [∀ N, Fintype (ι N)]
    {B H : ∀ N, ι N → ℝ≥0 → Ω N → ℝ}
    (hB : ∀ N, IsFilteredIndepPreBrownian (ℱ N) (B N) (P N))
    (hc : ∀ N i, ∀ᵐ ω ∂(P N), Continuous (fun t ↦ B N i t ω))
    (hH : ∀ N i, LocallyBrownianIntegrable (ℱ N) (P N) (H N i))
    (T : ℕ → ℝ≥0) {v : ℝ} (hv : 0 ≤ v)
    (hQ : ∀ ε > 0, Tendsto
      (fun N ↦ (P N).real {ω | ε < |multiItoQuadVar (H N) (T N) ω - v|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun N ω ↦ multiLocalItoIntegral (hB N) (H N) (T N) ω)
      atTop (id : ℝ → ℝ) P (gaussianReal 0 (NNReal.mk v hv)) := by
  have hX_meas (N : ℕ) : AEMeasurable (multiLocalItoIntegral (hB N) (H N) (T N)) (P N) :=
    (((hB N).isStronglyPredictable_multiLocalItoIntegral (H N)).stronglyAdapted (T N)
      |>.mono ((ℱ N).le (T N))).measurable.aemeasurable
  refine TendstoInDistribution.of_tendsto_charFun hX_meas aemeasurable_id fun θ ↦ ?_
  rw [Measure.map_id, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, NNReal.coe_mk]
  have hR : 0 < v + 1 := by linarith
  choose τ hτ_stop hτ_le hτ_lt using fun N ↦
    exists_isStoppingTime_multiItoQuadVar_le (hH N) hR
  let Hτ (N : ℕ) (i : ι N) (t : ℝ≥0) (ω : Ω N) : ℝ :=
    if (t : WithTop ℝ≥0) ≤ τ N ω then H N i t ω else 0
  have hHτ_loc (N : ℕ) (i : ι N) : LocallyBrownianIntegrable (ℱ N) (P N) (Hτ N i) :=
    (hH N i).ite_le (hτ_stop N)
  let M_N (N : ℕ) : Ω N → ℝ := multiLocalItoIntegral (hB N) (H N) (T N)
  let Mτ (N : ℕ) : Ω N → ℝ := multiLocalItoIntegral (hB N) (Hτ N) (T N)
  let Q_N (N : ℕ) : Ω N → ℝ := multiItoQuadVar (H N) (T N)
  let Qτ (N : ℕ) : Ω N → ℝ := multiItoQuadVar (Hτ N) (T N)
  have hMτ_meas (N : ℕ) : StronglyMeasurable (Mτ N) :=
    (((hB N).isStronglyPredictable_multiLocalItoIntegral (Hτ N)).stronglyAdapted (T N)
      |>.mono ((ℱ N).le (T N)))
  have hagree (N : ℕ) : ∀ᵐ ω ∂(P N), Q_N N ω < v + 1 →
      M_N N ω = Mτ N ω ∧ Q_N N ω = Qτ N ω := by
    filter_upwards [hτ_lt N (T N),
      ((hB N).stoppedProcess_multiLocalItoIntegral_indist (hc N) (hH N)
        (hτ_stop N)).ae_eq_eval (T N),
      (stoppedProcess_multiItoQuadVar_indist (hH N) (τ N)).ae_eq_eval (T N)]
      with ω hlt hstopM hstopQ hQL
    have hT_lt : (T N : WithTop ℝ≥0) < τ N ω := hlt hQL
    rw [stoppedProcess_eq_of_le hT_lt.le] at hstopM hstopQ
    exact ⟨hstopM, hstopQ⟩
  have hQ_set_meas (N : ℕ) (δ : ℝ) : MeasurableSet {ω : Ω N | δ < |Q_N N ω - v|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((((isStronglyPredictable_multiItoQuadVar fun i ↦ (hH N i).isStronglyPredictable
        ).stronglyAdapted (T N)).mono ((ℱ N).le (T N))).measurable.sub_const v))
  have hnorm_cexp (x : ℝ) : ‖Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
    rw [show (θ : ℂ) * (x : ℂ) * Complex.I = ((θ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hint_cexp (N : ℕ) {g : Ω N → ℝ} (hg : AEMeasurable g (P N)) :
      Integrable (fun ω ↦ Complex.exp ((θ : ℂ) * (g ω : ℂ) * Complex.I)) (P N) :=
    Integrable.of_bound ((Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const)).measurable.comp_aemeasurable hg).aestronglyMeasurable 1
      (.of_forall fun ω ↦ (hnorm_cexp (g ω)).le)
  have hdiff1 : Tendsto (fun N ↦
      (∫ ω, Complex.exp ((θ : ℂ) * (M_N N ω : ℂ) * Complex.I) ∂(P N)) -
        (∫ ω, Complex.exp ((θ : ℂ) * (Mτ N ω : ℂ) * Complex.I) ∂(P N))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.tendsto_nhds.mp (hQ (1 / 2) (by norm_num))
      (ε / 2) (half_pos hε)] with N hN
    rw [dist_zero_right, ← integral_sub (hint_cexp N (hX_meas N))
      (hint_cexp N (hMτ_meas N).measurable.aemeasurable)]
    let A : Set (Ω N) := {ω | 1 / 2 < |Q_N N ω - v|}
    have hbound_ae : ∀ᵐ ω ∂(P N), ‖Complex.exp ((θ : ℂ) * (M_N N ω : ℂ) * Complex.I) -
        Complex.exp ((θ : ℂ) * (Mτ N ω : ℂ) * Complex.I)‖ ≤ A.indicator (fun _ ↦ (2 : ℝ)) ω := by
      filter_upwards [hagree N] with ω hω
      by_cases hA : ω ∈ A
      · rw [Set.indicator_of_mem hA]; linarith [norm_sub_le
          (Complex.exp ((θ : ℂ) * (M_N N ω : ℂ) * Complex.I))
          (Complex.exp ((θ : ℂ) * (Mτ N ω : ℂ) * Complex.I)),
          hnorm_cexp (M_N N ω), hnorm_cexp (Mτ N ω)]
      · have hle : |Q_N N ω - v| ≤ 1 / 2 := le_of_not_gt (by simpa only [A, mem_ofPred_eq] using hA)
        rw [Set.indicator_of_notMem hA, (hω (by linarith [(abs_le.mp hle).2])).1,
          sub_self, norm_zero]
    have hle_int := (norm_integral_le_of_norm_le
      ((integrable_const (2 : ℝ)).indicator (hQ_set_meas N _)) hbound_ae).trans_eq
      (by rw [integral_indicator_const _ (hQ_set_meas N _), smul_eq_mul, mul_comm])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hN; linarith
  let c_lim : ℂ := Complex.exp (-((v : ℂ) * (θ : ℂ) ^ 2 / 2))
  have hlim_τ : Tendsto (fun N ↦ ∫ ω, Complex.exp ((θ : ℂ) * (Mτ N ω : ℂ) * Complex.I) ∂(P N))
      atTop (𝓝 c_lim) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    let C0 : ℝ := Real.exp (θ ^ 2 / 2 * (v + 1)) + 1
    have hC0_pos : 0 < C0 := by positivity
    obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.continuousAt_iff.mp
      (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)) :
        ContinuousAt (fun q : ℝ ↦ Real.exp (θ ^ 2 / 2 * (q - v))) v) (ε / 2) (half_pos hε)
    let δ : ℝ := min (δ₀ / 2) ((1 : ℝ) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by norm_num)
    filter_upwards [Metric.tendsto_nhds.mp (hQ δ hδ_pos) (ε / (2 * C0)) (by positivity)]
      with N hN
    have hmart := (hB N).integral_cexp_multiLocalItoIntegral_add_half_quadVar_eq_one (hc N)
      (hHτ_loc N) (T N) (hτ_le N (T N)) θ
    have h1_eq : c_lim = ∫ ω, c_lim * Complex.exp (Complex.I * (θ : ℂ) * (Mτ N ω : ℂ) +
        ((θ : ℂ) ^ 2 / 2) * (Qτ N ω : ℂ)) ∂(P N) := by rw [integral_const_mul, hmart.2, mul_one]
    rw [Complex.dist_eq, h1_eq, ← integral_sub (hint_cexp N (hMτ_meas N).measurable.aemeasurable)
      (hmart.1.const_mul c_lim)]
    let B_set : Set (Ω N) := {ω | δ < |Q_N N ω - v|}
    have hpw_bound : ∀ᵐ ω ∂(P N), ‖Complex.exp ((θ : ℂ) * (Mτ N ω : ℂ) * Complex.I) -
        c_lim * Complex.exp (Complex.I * (θ : ℂ) * (Mτ N ω : ℂ) +
          ((θ : ℂ) ^ 2 / 2) * (Qτ N ω : ℂ))‖ ≤ (ε / 2) + B_set.indicator (fun _ ↦ C0) ω := by
      filter_upwards [hagree N, hτ_le N (T N)] with ω hω hQle
      have hfac : Complex.exp ((θ : ℂ) * (Mτ N ω : ℂ) * Complex.I) -
          c_lim * Complex.exp (Complex.I * (θ : ℂ) * (Mτ N ω : ℂ) +
            ((θ : ℂ) ^ 2 / 2) * (Qτ N ω : ℂ)) =
          Complex.exp (((θ * Mτ N ω : ℝ) : ℂ) * Complex.I) *
            (1 - ((Real.exp (θ ^ 2 / 2 * (Qτ N ω - v)) : ℝ) : ℂ)) := by
        dsimp only [c_lim]
        rw [mul_sub, mul_one, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
        congr 1 <;> (congr 1; push_cast; ring)
      rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      by_cases hBω : ω ∈ B_set
      · rw [Set.indicator_of_mem hBω]; dsimp only [C0]
        linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (by linarith : Qτ N ω - v ≤ v + 1) (by positivity : (0 : ℝ) ≤ θ ^ 2 / 2)),
          abs_sub (1 : ℝ) (Real.exp (θ ^ 2 / 2 * (Qτ N ω - v))),
          abs_of_pos (Real.exp_pos (θ ^ 2 / 2 * (Qτ N ω - v))), abs_one (α := ℝ)]
      · rw [Set.indicator_of_notMem hBω, add_zero]
        have hle_δ : |Q_N N ω - v| ≤ δ :=
          le_of_not_gt (by simpa only [B_set, mem_ofPred_eq] using hBω)
        have hδ_le_half : δ ≤ (1 : ℝ) / 2 := min_le_right (δ₀ / 2) ((1 : ℝ) / 2)
        rw [← (hω (by linarith [(abs_le.mp hle_δ).2])).2]
        have hδ_lt_δ₀ : δ < δ₀ :=
          (min_le_left (δ₀ / 2) ((1 : ℝ) / 2)).trans_lt (half_lt_self hδ₀_pos)
        have hb := @hδ₀_ball (Q_N N ω) (by rw [Real.dist_eq]; exact hle_δ.trans_lt hδ_lt_δ₀)
        dsimp only [Function.comp_apply] at hb
        simp only [Real.dist_eq, sub_self, mul_zero, Real.exp_zero, abs_sub_comm] at hb
        exact hb.le
    have hle_int := (norm_integral_le_of_norm_le
      (g := fun ω ↦ (ε / 2) + B_set.indicator (fun _ ↦ C0) ω)
      ((integrable_const (ε / 2)).add ((integrable_const C0).indicator (hQ_set_meas N δ)))
      hpw_bound).trans_eq (by
        rw [integral_add (integrable_const _) ((integrable_const C0).indicator (hQ_set_meas N δ)),
          integral_const, probReal_univ, one_smul, integral_indicator_const _ (hQ_set_meas N δ),
          smul_eq_mul, mul_comm])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hN
    have hC0_lt : C0 * (P N).real B_set < ε / 2 :=
      (mul_lt_mul_of_pos_left hN hC0_pos).trans_eq (by field_simp)
    linarith
  rw [show Complex.exp (0 * Complex.I - (v : ℂ) * (θ : ℂ) ^ 2 / 2) = c_lim by simp [c_lim]]
  refine ((by simpa only [sub_add_cancel, zero_add] using hdiff1.add hlim_τ :
      Tendsto (fun N ↦ ∫ ω, Complex.exp ((θ : ℂ) * (M_N N ω : ℂ) * Complex.I) ∂(P N))
        atTop (𝓝 c_lim))).congr fun N ↦ ?_
  rw [charFun_apply_real, integral_map
    (f := fun x : ℝ ↦ Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I))
    (hX_meas N) (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const)).aestronglyMeasurable]

/-- **Küchler–Sørensen varying-horizon multidimensional local-martingale CLT (`Measure`)**:
if `P N {ω | ε < |multiItoQuadVar (H N) (T N) ω - v|} → 0` as `N → ∞` for every `ε > 0` where
`v ≥ 0`, then `multiLocalItoIntegral (hB N) (H N) (T N)` converges in distribution to
`gaussianReal 0 ⟨v, hv⟩`. -/
theorem tendstoInDistribution_multiLocalItoIntegral_of_quadVar_tendsto_horizon
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N, Filtration ℝ≥0 (mΩ N)} {ι : ℕ → Type*} [∀ N, Fintype (ι N)]
    {B H : ∀ N, ι N → ℝ≥0 → Ω N → ℝ}
    (hB : ∀ N, IsFilteredIndepPreBrownian (ℱ N) (B N) (P N))
    (hc : ∀ N i, ∀ᵐ ω ∂(P N), Continuous (fun t ↦ B N i t ω))
    (hH : ∀ N i, LocallyBrownianIntegrable (ℱ N) (P N) (H N i))
    (T : ℕ → ℝ≥0) {v : ℝ} (hv : 0 ≤ v)
    (hQ : ∀ ε > 0, Tendsto
      (fun N ↦ P N {ω | ε < |multiItoQuadVar (H N) (T N) ω - v|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun N ω ↦ multiLocalItoIntegral (hB N) (H N) (T N) ω)
      atTop (id : ℝ → ℝ) P (gaussianReal 0 (NNReal.mk v hv)) :=
  tendstoInDistribution_multiLocalItoIntegral_of_quadVar_tendsto_horizon_real hB hc hH T hv
    fun ε hε ↦ by
      simpa only [ENNReal.toReal_zero, Measure.real_def, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hQ ε hε)

end VaryingHorizonCLT

/-! ### Characteristic-Function Slutsky Perturbation Stability on `ℝ` -/

section SlutskyReal

/-- Pointwise chord-arc / Lipschitz bound `‖exp(i θ y) - exp(i θ x)‖ ≤ min 2 (|θ| * |y - x|)`. -/
private lemma norm_cexp_mul_I_sub_le_min (θ x y : ℝ) :
    ‖Complex.exp ((θ : ℂ) * (y : ℂ) * Complex.I) -
        Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I)‖ ≤ min 2 (|θ| * |y - x|) := by
  have hnorm (z : ℝ) : ‖Complex.exp ((θ : ℂ) * (z : ℂ) * Complex.I)‖ = 1 := by
    rw [show (θ : ℂ) * (z : ℂ) * Complex.I = ((θ * z : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have htri := norm_sub_le (Complex.exp ((θ : ℂ) * (y : ℂ) * Complex.I))
    (Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I))
  refine le_min (by linarith [htri, hnorm y, hnorm x]) ?_
  let u : ℝ := θ * (y - x)
  have hfac : Complex.exp ((θ : ℂ) * (y : ℂ) * Complex.I) -
      Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I) =
      Complex.exp (((θ * x : ℝ) : ℂ) * Complex.I) *
        (Complex.exp ((u : ℂ) * Complex.I) - 1) := by
    dsimp only [u]; rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1 <;> (congr 1; push_cast; ring)
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← abs_mul]
  have hsq : ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |u| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (Complex.exp ((u : ℂ) * Complex.I) - 1).re = Real.cos u - 1 := by
      simp [Complex.exp_ofReal_mul_I_re]
    have him : (Complex.exp ((u : ℂ) * Complex.I) - 1).im = Real.sin u := by
      simp [Complex.exp_ofReal_mul_I_im]
    have hcos : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (u / 2)
      have h2 := Real.cos_sq_add_sin_sq (u / 2)
      rw [show 2 * (u / 2) = u by ring] at h1; linarith
    have hid : (Real.cos u - 1) * (Real.cos u - 1) + Real.sin u * Real.sin u =
        (2 * |Real.sin (u / 2)|) ^ 2 := by
      have hsq_abs : |Real.sin (u / 2)| ^ 2 = Real.sin (u / 2) ^ 2 := sq_abs _
      linarith [Real.cos_sq_add_sin_sq u,
        show (2 * |Real.sin (u / 2)|) ^ 2 = 4 * |Real.sin (u / 2)| ^ 2 by ring]
    rw [hre, him, hid]
    have hsin : 2 * |Real.sin (u / 2)| ≤ |u| :=
      (mul_le_mul_of_nonneg_left (@Real.abs_sin_le_abs (u / 2)) (by norm_num)).trans_eq
        (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring)
    exact pow_le_pow_left₀ (by positivity) hsin 2
  simpa only [abs_of_nonneg (norm_nonneg _), abs_abs] using sq_le_sq.mp hsq

/-- **Slutsky `o_P(1)` perturbation for real-valued `TendstoInDistribution` (general limit `Z`)**:
if `X N → Z` in distribution as `N → ∞`, each `Y N` is `(P N)`-almost everywhere measurable, and
`(P N).real {ω | ε < |Y N ω - X N ω|} → 0` for every `ε > 0`, then `Y N → Z` in distribution. -/
theorem tendstoInDistribution_real_of_prob_sub_tendsto_zero
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X Y : ∀ N, Ω N → ℝ} {Z : Ω' → ℝ}
    (hX : TendstoInDistribution X atTop Z P P')
    (hY : ∀ N, AEMeasurable (Y N) (P N))
    (hsub : ∀ ε > 0, Tendsto (fun N ↦ (P N).real {ω | ε < |Y N ω - X N ω|}) atTop (𝓝 0)) :
    TendstoInDistribution Y atTop Z P P' := by
  have hXm : ∀ N, AEMeasurable (X N) (P N) := hX.forall_aemeasurable
  refine TendstoInDistribution.of_tendsto_charFun hY hX.aemeasurable_limit fun θ ↦ ?_
  have hnorm_cexp (z : ℝ) : ‖Complex.exp ((θ : ℂ) * (z : ℂ) * Complex.I)‖ = 1 := by
    rw [show (θ : ℂ) * (z : ℂ) * Complex.I = ((θ * z : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hint (N : ℕ) {g : Ω N → ℝ} (hg : AEMeasurable g (P N)) :
      Integrable (fun ω ↦ Complex.exp ((θ : ℂ) * (g ω : ℂ) * Complex.I)) (P N) :=
    Integrable.of_bound ((Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const)).measurable.comp_aemeasurable hg).aestronglyMeasurable 1
      (.of_forall fun ω ↦ (hnorm_cexp (g ω)).le)
  have hdiff : Tendsto (fun N ↦ charFun ((P N).map (Y N)) θ - charFun ((P N).map (X N)) θ)
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    let δ : ℝ := ε / (2 * (|θ| + 1))
    have hδ_pos : 0 < δ := by positivity
    filter_upwards [Metric.tendsto_nhds.mp (hsub δ hδ_pos) (ε / 4) (by positivity)] with N hN
    let X' : Ω N → ℝ := (hXm N).mk (X N)
    let Y' : Ω N → ℝ := (hY N).mk (Y N)
    let A : Set (Ω N) := {ω | δ < |Y' ω - X' ω|}
    have hA_meas : MeasurableSet A :=
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((hY N).measurable_mk.sub (hXm N).measurable_mk))
    have hA_ae : A =ᵐ[P N] {ω | δ < |Y N ω - X N ω|} := by
      filter_upwards [(hXm N).ae_eq_mk, (hY N).ae_eq_mk] with ω hx hy
      dsimp only [A, X', Y']
      simp only [mem_ofPred_eq, hx, hy]
    rw [dist_zero_right, charFun_apply_real, charFun_apply_real,
      integral_map (f := fun x : ℝ ↦ Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I)) (hY N)
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
          continuous_const)).aestronglyMeasurable,
      integral_map (f := fun x : ℝ ↦ Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I)) (hXm N)
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
          continuous_const)).aestronglyMeasurable,
      ← integral_sub (hint N (hY N)) (hint N (hXm N))]
    have hpw : ∀ᵐ ω ∂(P N), ‖Complex.exp ((θ : ℂ) * (Y N ω : ℂ) * Complex.I) -
        Complex.exp ((θ : ℂ) * (X N ω : ℂ) * Complex.I)‖ ≤
        (|θ| * δ) + A.indicator (fun _ ↦ (2 : ℝ)) ω := by
      filter_upwards [(hXm N).ae_eq_mk, (hY N).ae_eq_mk] with ω hx hy
      rw [hx, hy]
      have hmin := norm_cexp_mul_I_sub_le_min θ (X' ω) (Y' ω)
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]
        linarith [hmin.trans (min_le_left 2 _), mul_nonneg (abs_nonneg θ) hδ_pos.le]
      · rw [Set.indicator_of_notMem hω, add_zero]
        have hle : |Y' ω - X' ω| ≤ δ := le_of_not_gt (by simpa only [A, mem_ofPred_eq] using hω)
        exact (hmin.trans (min_le_right 2 _)).trans
          (mul_le_mul_of_nonneg_left hle (abs_nonneg θ))
    have hle_int := (norm_integral_le_of_norm_le
      (g := fun ω ↦ (|θ| * δ) + A.indicator (fun _ ↦ (2 : ℝ)) ω)
      ((integrable_const (|θ| * δ)).add ((integrable_const (2 : ℝ)).indicator hA_meas))
      hpw).trans_eq (by
        rw [integral_add (integrable_const _) ((integrable_const (2 : ℝ)).indicator hA_meas),
          integral_const, probReal_univ, one_smul, integral_indicator_const _ hA_meas,
          smul_eq_mul, mul_comm, measureReal_congr hA_ae])
    have hθδ : |θ| * δ < ε / 2 := by
      dsimp only [δ]
      have hden : 0 < |θ| + 1 := by positivity
      calc |θ| * (ε / (2 * (|θ| + 1)))
          < (|θ| + 1) * (ε / (2 * (|θ| + 1))) :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε / 2 := by field_simp
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hN
    linarith
  simpa only [sub_add_cancel, zero_add] using hdiff.add (hX.tendsto_charFun θ)

/-- **Slutsky `o_P(1)` perturbation for `TendstoInDistribution` to a target law `μ` on `ℝ`**:
if `TendstoInDistribution X atTop (id : ℝ → ℝ) P μ`, each `Y N` is `(P N)`-almost everywhere
measurable, and `(P N).real {ω | ε < |Y N ω - X N ω|} → 0` for every `ε > 0`, then
`TendstoInDistribution Y atTop (id : ℝ → ℝ) P μ`. -/
theorem tendstoInDistribution_of_prob_sub_tendsto_zero
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X Y : ∀ N, Ω N → ℝ}
    (hX : TendstoInDistribution X atTop (id : ℝ → ℝ) P μ)
    (hY : ∀ N, AEMeasurable (Y N) (P N))
    (hsub : ∀ ε > 0, Tendsto (fun N ↦ (P N).real {ω | ε < |Y N ω - X N ω|}) atTop (𝓝 0)) :
    TendstoInDistribution Y atTop (id : ℝ → ℝ) P μ :=
  tendstoInDistribution_real_of_prob_sub_tendsto_zero hX hY hsub

/-- **Slutsky `o_P(1)` perturbation for `TendstoInDistribution` to `μ` (`Measure` tail form)**:
counterpart of `tendstoInDistribution_of_prob_sub_tendsto_zero` phrased with `ℝ≥0∞`-valued tail
measures `P N {ω | ε < |Y N ω - X N ω|} → 0`. -/
theorem tendstoInDistribution_of_measure_sub_tendsto_zero
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X Y : ∀ N, Ω N → ℝ}
    (hX : TendstoInDistribution X atTop (id : ℝ → ℝ) P μ)
    (hY : ∀ N, AEMeasurable (Y N) (P N))
    (hsub : ∀ ε > 0, Tendsto (fun N ↦ P N {ω | ε < |Y N ω - X N ω|}) atTop (𝓝 0)) :
    TendstoInDistribution Y atTop (id : ℝ → ℝ) P μ :=
  tendstoInDistribution_of_prob_sub_tendsto_zero hX hY fun ε hε ↦ by
    simpa only [ENNReal.toReal_zero, Measure.real_def, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hsub ε hε)

end SlutskyReal

/-! ### Constant-Integrand Quadratic Variation and Wiener-Space Examples -/

section WienerWitnesses

/-- One-dimensional `itoQuadVar` of a constant integrand `c` at horizon `t` equals `c ^ 2 * t`. -/
theorem itoQuadVar_const {Ω : Type*} (c : ℝ) (t : ℝ≥0) (ω : Ω) :
    itoQuadVar (fun _ _ ↦ c) t ω = c ^ 2 * (t : ℝ) := by
  rw [itoQuadVar_apply, integral_const, Measure.real_def, Measure.restrict_apply_univ,
    nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, smul_eq_mul, mul_comm]

/-- Multidimensional `multiItoQuadVar` of a uniform constant integrand `c` across a finite index
type `ι` at horizon `t` equals `(Fintype.card ι : ℝ) * c ^ 2 * (t : ℝ)`. -/
theorem multiItoQuadVar_const {ι Ω : Type*} [Fintype ι] (c : ℝ) (t : ℝ≥0) (ω : Ω) :
    multiItoQuadVar (fun (_ : ι) _ _ ↦ c) t ω = (Fintype.card ι : ℝ) * c ^ 2 * (t : ℝ) := by
  rw [multiItoQuadVar_apply]
  simp_rw [itoQuadVar_const]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- **Diverging-horizon Wiener-space CLT example**:
on the `[Nontrivial]` path space `Fin 1 → ℕ → C(unitInterval, ℝ)` equipped with product Wiener
measure `piGluedWienerMeasure (Fin 1)` over `stdWienerInfinitePi` and coordinate Brownian motion
`piGluedWienerProcess (Fin 1)`, at diverging horizons `T N = N + 1` with rescaled constant
integrands `H N _ _ _ = 1 / √(N + 1)`, `multiLocalItoIntegral` converges in distribution to the
standard normal law `gaussianReal 0 1`. -/
theorem tendstoInDistribution_piGluedWiener_inv_sqrt_succ :
    Nontrivial (Fin 1 → ℕ → C(unitInterval, ℝ)) ∧
      Tendsto (fun N : ℕ ↦ (((N : ℝ≥0) + 1 : ℝ≥0) : ℝ)) atTop atTop ∧
      TendstoInDistribution
        (fun (N : ℕ) ω ↦ multiLocalItoIntegral
          (isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 1))
          (fun _ _ _ ↦ 1 / Real.sqrt ((N : ℝ) + 1)) ((N : ℝ≥0) + 1) ω)
        atTop (id : ℝ → ℝ) (fun _ ↦ piGluedWienerMeasure (Fin 1)) (gaussianReal 0 1) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · exact Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop |>.congr
      fun N ↦ by simp only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  · simpa only [NNReal.mk_one] using
      tendstoInDistribution_multiLocalItoIntegral_of_quadVar_tendsto_horizon
        (fun _ ↦ isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 1))
        (fun _ i ↦ (isIndepBrownian_piGluedWienerProcess (Fin 1)).2 i)
        (fun _ _ ↦ locallyBrownianIntegrable_const_iff.mpr stronglyMeasurable_const)
        (fun N ↦ (N : ℝ≥0) + 1) zero_le_one fun ε hε ↦ by
          have hQ_eq (N : ℕ) (ω : Fin 1 → ℕ → C(unitInterval, ℝ)) :
              multiItoQuadVar (fun (_ : Fin 1) _ _ ↦ 1 / Real.sqrt ((N : ℝ) + 1))
                ((N : ℝ≥0) + 1) ω = 1 := by
            have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
            rw [multiItoQuadVar_const, Fintype.card_fin, Nat.cast_one, one_mul, div_pow, one_pow,
              Real.sq_sqrt hpos.le, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
              one_div_mul_cancel hpos.ne']
          have hempty (N : ℕ) :
              {ω : Fin 1 → ℕ → C(unitInterval, ℝ) |
                ε < |multiItoQuadVar (fun (_ : Fin 1) _ _ ↦ 1 / Real.sqrt ((N : ℝ) + 1))
                  ((N : ℝ≥0) + 1) ω - 1|} = ∅ := by
            ext ω
            simp only [mem_ofPred_eq, hQ_eq N ω, sub_self, abs_zero,
              Set.mem_empty_iff_false, iff_false, not_lt]
            exact hε.le
          simp_rw [hempty, measure_empty]
          exact tendsto_const_nhds

/-- **Degenerate-variance (`v = 0`) limit example**:
at limiting variance `v = 0`, `gaussianReal 0 0 = Measure.dirac 0` is strictly distinct from
`gaussianReal 0 1`, and the zero-integrand localized Itô integral at diverging horizons
`T N = N + 1` on `piGluedWienerProcess (Fin 1)` converges in distribution to `Measure.dirac 0`. -/
theorem gaussianReal_zero_zero_eq_dirac_and_ne_std :
    gaussianReal 0 0 = Measure.dirac 0 ∧
      (Measure.dirac (0 : ℝ) : Measure ℝ) ≠ gaussianReal 0 1 ∧
      TendstoInDistribution
        (fun (N : ℕ) ω ↦ multiLocalItoIntegral
          (isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 1))
          (0 : Fin 1 → ℝ≥0 → (Fin 1 → ℕ → C(unitInterval, ℝ)) → ℝ) ((N : ℝ≥0) + 1) ω)
        atTop (id : ℝ → ℝ) (fun _ ↦ piGluedWienerMeasure (Fin 1)) (Measure.dirac 0) := by
  refine ⟨gaussianReal_zero_var 0, ?_, ?_⟩
  · intro heq
    have hcf := congr_arg (fun μ : Measure ℝ ↦ charFun μ 1) heq
    rw [charFun_dirac, charFun_gaussianReal] at hcf
    simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      Complex.ofReal_one, zero_sub, NNReal.coe_one, one_mul, one_pow] at hcf
    have hre := congr_arg Complex.re hcf
    rw [Complex.one_re, show (-(1 / 2) : ℂ) = ((-((1 : ℝ) / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_ofReal_re] at hre
    exact (Real.exp_lt_one_iff.mpr (by norm_num : -((1 : ℝ) / 2) < 0)).ne hre.symm
  · have h0 : TendstoInDistribution
        (fun (N : ℕ) ω ↦ multiLocalItoIntegral
          (isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 1))
          (0 : Fin 1 → ℝ≥0 → (Fin 1 → ℕ → C(unitInterval, ℝ)) → ℝ) ((N : ℝ≥0) + 1) ω)
        atTop (id : ℝ → ℝ) (fun _ ↦ piGluedWienerMeasure (Fin 1)) (gaussianReal 0 0) := by
      simpa only [NNReal.mk_zero] using
        tendstoInDistribution_multiLocalItoIntegral_of_quadVar_tendsto_horizon
          (H := fun _ ↦ (0 : Fin 1 → ℝ≥0 → (Fin 1 → ℕ → C(unitInterval, ℝ)) → ℝ))
          (fun _ ↦ isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 1))
          (fun _ i ↦ (isIndepBrownian_piGluedWienerProcess (Fin 1)).2 i)
          (fun _ _ ↦ locallyBrownianIntegrable_const_iff.mpr stronglyMeasurable_const)
          (fun N ↦ (N : ℝ≥0) + 1) le_rfl fun ε hε ↦ by
            refine tendsto_const_nhds.congr fun N ↦ ?_
            rw [show {ω : Fin 1 → ℕ → C(unitInterval, ℝ) |
                ε < |multiItoQuadVar
                  (0 : Fin 1 → ℝ≥0 → (Fin 1 → ℕ → C(unitInterval, ℝ)) → ℝ)
                  ((N : ℝ≥0) + 1) ω - 0|} = ∅ from by
              ext ω
              simp only [mem_ofPred_eq, multiItoQuadVar_zero, Pi.zero_apply, sub_zero,
                abs_zero, Set.mem_empty_iff_false, iff_false, not_lt]
              exact hε.le, measure_empty]
    exact TendstoInDistribution.of_tendsto_charFun h0.forall_aemeasurable aemeasurable_id
      fun θ ↦ by rw [← gaussianReal_zero_var 0]; exact h0.tendsto_charFun θ

end WienerWitnesses

end ProbabilityTheory

end
