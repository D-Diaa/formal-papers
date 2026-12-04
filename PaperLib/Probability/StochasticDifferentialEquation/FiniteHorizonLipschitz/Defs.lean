module

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation
public import PaperLib.Probability.StochasticDifferentialEquation.CaratheodorySolution
public import PaperLib.Probability.StochasticDifferentialEquation.MultivariateLipschitz.Uniqueness

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds

/-!
# Multidimensional Lipschitz Itô SDEs: Coefficients, Solution Predicate, and Bridges

This module establishes the foundational definitions, solution predicate, stopped predictable
regularizations, and time-window integral helpers for finite-horizon multidimensional Itô stochastic
differential equations
$$\mathrm{d}X_t = b(X_t)\,\mathrm{d}t + \sigma(X_t)\,\mathrm{d}B_t, \qquad X_0 = \xi,$$
taking values in $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) and driven by an $m$-dimensional
filtered independent pre-Brownian motion $B = (B^{(0)}, \dots, B^{(m-1)})$ on a raw filtered
probability space $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, P)$:

1. **Euclidean norm helpers and Lipschitz coefficients (`ProbabilityTheory.sdeFrobeniusSq`,
   `ProbabilityTheory.IsMultidimLipschitzCoeff`)**: establishes coordinate-square and quartic
   Euclidean bounds, entrywise, row-sum, triangle-square, and trace API lemmas for the squared
   Frobenius norm `ProbabilityTheory.sdeFrobeniusSq`, and characterizes global Lipschitz
   continuity of $(b, \sigma)$ together with continuity and linear, quadratic, and quartic growth
   bounds.
2. **Multidimensional Itô SDE solution predicate (`ProbabilityTheory.SolvesMultidimItoSDE`)**:
   packages strong adaptation, almost-sure sample-path continuity, almost-sure pathwise Lebesgue
   integrability of $s \mapsto b_i(X_s)$ on $(0, T]$, local Brownian integrability of
   $\sigma_{i j}(X_s)$, and the coordinatewise integral equation on $[0, T]$, together with the
   simultaneous pathwise integral identity (`SolvesMultidimItoSDE.ae_forall_le_eq_setIntegral_Ioc`)
   and stopped predictable state and coordinate bridges (`ProbabilityTheory.stoppedStateProcess`,
   `ProbabilityTheory.stoppedCoordProcess`) into `ProbabilityTheory.IsMultiItoProcess`.
3. **Time-window integral bounds and Brownian integrability criteria**: establishes Cauchy–Schwarz
   and fourth-power Hölder bounds on $(s, t]$, Fubini product time-measure identities
   (`ProbabilityTheory.integral_timeMeasure_prod_eq_intervalIntegral`), and `BrownianIntegrable` /
   `LocallyBrownianIntegrable` criteria
   (`ProbabilityTheory.brownianIntegrable_of_uniform_L2_bound_general`,
   `ProbabilityTheory.locallyBrownianIntegrable_of_adapted_continuous`), reusing
   `ProbabilityTheory.memLp_and_integral_sq_integral_Ioc_le_general` from
   `PaperLib.Probability.StochasticDifferentialEquation.MultivariateLipschitz.Uniqueness`.

## Main declarations

* `ProbabilityTheory.euclideanSpace_norm_sq`,
  `ProbabilityTheory.abs_ofLp_le_norm`,
  `ProbabilityTheory.euclideanSpace_norm_pow_four_le`,
  `ProbabilityTheory.ofLp_pow_four_le_norm_pow_four`.
* `ProbabilityTheory.sdeFrobeniusSq_neg`,
  `ProbabilityTheory.sdeFrobeniusSq_add_le`,
  `ProbabilityTheory.sdeFrobeniusSq_sub_le`,
  `ProbabilityTheory.sq_entry_le_sdeFrobeniusSq`,
  `ProbabilityTheory.sum_sq_row_le_sdeFrobeniusSq`,
  `ProbabilityTheory.abs_entry_le_sqrt_sdeFrobeniusSq`,
  `ProbabilityTheory.sdeFrobeniusSq_eq_trace_transpose_mul`.
* `ProbabilityTheory.IsMultidimLipschitzCoeff`, `ProbabilityTheory.isMultidimLipschitzCoeff_def`,
  `ProbabilityTheory.isMultidimLipschitzCoeff_iff`,
  `ProbabilityTheory.IsMultidimLipschitzCoeff.nonneg`,
  `ProbabilityTheory.IsMultidimLipschitzCoeff.drift_lipschitz`,
  `ProbabilityTheory.IsMultidimLipschitzCoeff.diff_sdeFrobeniusSq_lipschitz`,
  `ProbabilityTheory.IsMultidimLipschitzCoeff.continuous_drift`,
  `ProbabilityTheory.IsMultidimLipschitzCoeff.continuous_diff_entry`,
  `ProbabilityTheory.IsMultidimLipschitzCoeff.continuous_diff`,
  `ProbabilityTheory.IsMultidimLipschitzCoeff.norm_drift_le`,
  `ProbabilityTheory.IsMultidimLipschitzCoeff.norm_drift_sq_le`,
  `ProbabilityTheory.IsMultidimLipschitzCoeff.sdeFrobeniusSq_diff_le`,
  `ProbabilityTheory.IsMultidimLipschitzCoeff.norm_drift_pow_four_le`,
  `ProbabilityTheory.IsMultidimLipschitzCoeff.sdeFrobeniusSq_diff_sq_le`.
* `ProbabilityTheory.intervalIntegral_toNNReal_eq_setIntegral_Ioc`,
  `ProbabilityTheory.SolvesMultidimItoSDE`, `ProbabilityTheory.solvesMultidimItoSDE_def`,
  `ProbabilityTheory.solvesMultidimItoSDE_iff`,
  `ProbabilityTheory.solvesMultidimItoSDE_iff_setIntegral_Ioc`,
  `ProbabilityTheory.SolvesMultidimItoSDE.stronglyAdapted`,
  `ProbabilityTheory.SolvesMultidimItoSDE.ae_continuous`,
  `ProbabilityTheory.SolvesMultidimItoSDE.ae_integrable_drift`,
  `ProbabilityTheory.SolvesMultidimItoSDE.locallyBrownianIntegrable`,
  `ProbabilityTheory.SolvesMultidimItoSDE.ae_eq`,
  `ProbabilityTheory.SolvesMultidimItoSDE.ae_eq_setIntegral_Ioc`,
  `ProbabilityTheory.SolvesMultidimItoSDE.mono_horizon`,
  `ProbabilityTheory.SolvesMultidimItoSDE.ae_forall_le_eq_setIntegral_Ioc`.
* `ProbabilityTheory.stoppedStateProcess`, `ProbabilityTheory.stoppedStateProcess_def`,
  `ProbabilityTheory.stoppedStateProcess_apply`,
  `ProbabilityTheory.isStronglyPredictable_stoppedStateProcess`,
  `ProbabilityTheory.stoppedStateProcess_ae_eq_min`,
  `ProbabilityTheory.stoppedCoordProcess`, `ProbabilityTheory.stoppedCoordProcess_def`,
  `ProbabilityTheory.stoppedCoordProcess_apply`,
  `ProbabilityTheory.isStronglyPredictable_stoppedCoordProcess`,
  `ProbabilityTheory.stoppedCoordProcess_ae_eq_min`,
  `ProbabilityTheory.stoppedCoordProcess_ae_eq_of_le`,
  `ProbabilityTheory.ae_continuous_stoppedCoordProcess`.
* `ProbabilityTheory.isMultiItoProcess_stoppedCoord_of_solvesMultidimItoSDE`,
  `ProbabilityTheory.isMultiItoProcess_coord_of_solvesMultidimItoSDE`.
* `ProbabilityTheory.add_add_pow_four_le`, `ProbabilityTheory.add_pow_four_le`,
  `ProbabilityTheory.sq_setIntegral_Ioc_sub_le`, `ProbabilityTheory.sq_setIntegral_Ioc_le_of_le`,
  `ProbabilityTheory.pow_four_setIntegral_Ioc_le_of_le`,
  `ProbabilityTheory.brownianIntegrable_of_uniform_L2_bound_general`,
  `ProbabilityTheory.locallyBrownianIntegrable_of_adapted_continuous`,
  `ProbabilityTheory.integral_timeMeasure_prod_eq_intervalIntegral`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

namespace ProbabilityTheory

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### Euclidean norm helpers -/

section EuclideanHelpers

/-- Squared Euclidean norm of `x : EuclideanSpace ℝ (Fin d)` as the sum of coordinate squares. -/
theorem euclideanSpace_norm_sq {d : ℕ} (x : Euc(d)) :
    ‖x‖ ^ 2 = ∑ i : Fin d, (x.ofLp i) ^ 2 := by
  simpa using EuclideanSpace.real_norm_sq_eq x

/-- Each coordinate of `x : EuclideanSpace ℝ (Fin d)` is bounded in absolute value by `‖x‖`. -/
theorem abs_ofLp_le_norm {d : ℕ} (x : Euc(d)) (i : Fin d) :
    |x.ofLp i| ≤ ‖x‖ := by
  have hsq : |x.ofLp i| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [sq_abs, euclideanSpace_norm_sq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x.ofLp j)) (Finset.mem_univ i)
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg x)).2

/-- Fourth-power coordinate sum bound for `x : EuclideanSpace ℝ (Fin d)`:
`‖x‖ ^ 4 ≤ d * ∑ i, (x.ofLp i) ^ 4`. -/
theorem euclideanSpace_norm_pow_four_le {d : ℕ} (x : Euc(d)) :
    ‖x‖ ^ 4 ≤ (d : ℝ) * ∑ i : Fin d, (x.ofLp i) ^ 4 := by
  have h1 : ‖x‖ ^ 4 = (∑ i : Fin d, (x.ofLp i) ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, euclideanSpace_norm_sq]
  rw [h1]
  have hcs := sq_finset_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin d))
    (fun i : Fin d ↦ (x.ofLp i) ^ 2)
  simpa only [Finset.card_univ, Fintype.card_fin, ← pow_mul] using hcs

/-- Coordinatewise fourth power is bounded by `‖x‖ ^ 4`. -/
theorem ofLp_pow_four_le_norm_pow_four {d : ℕ} (x : Euc(d)) (i : Fin d) :
    (x.ofLp i) ^ 4 ≤ ‖x‖ ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _)
    (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_ofLp_le_norm x i) 2) 2

end EuclideanHelpers

/-! ### Squared Frobenius norm API and Lipschitz coefficients -/

section FrobeniusAndLipschitz

/-- `sdeFrobeniusSq` is invariant under negation. -/
theorem sdeFrobeniusSq_neg {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) :
    sdeFrobeniusSq (-A) = sdeFrobeniusSq A := by
  simp only [sdeFrobeniusSq_def, Matrix.neg_apply, neg_sq]

/-- Triangle-square inequality for `sdeFrobeniusSq`:
`sdeFrobeniusSq (A + B) ≤ 2 * sdeFrobeniusSq A + 2 * sdeFrobeniusSq B`. -/
theorem sdeFrobeniusSq_add_le {d m : ℕ} (A B : Matrix (Fin d) (Fin m) ℝ) :
    sdeFrobeniusSq (A + B) ≤ 2 * sdeFrobeniusSq A + 2 * sdeFrobeniusSq B := by
  simp only [sdeFrobeniusSq_def, Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  nlinarith [sq_nonneg (A i j - B i j)]

/-- Difference triangle-square inequality for `sdeFrobeniusSq`:
`sdeFrobeniusSq (A - B) ≤ 2 * sdeFrobeniusSq A + 2 * sdeFrobeniusSq B`. -/
theorem sdeFrobeniusSq_sub_le {d m : ℕ} (A B : Matrix (Fin d) (Fin m) ℝ) :
    sdeFrobeniusSq (A - B) ≤ 2 * sdeFrobeniusSq A + 2 * sdeFrobeniusSq B := by
  simpa only [sub_eq_add_neg, sdeFrobeniusSq_neg] using sdeFrobeniusSq_add_le A (-B)

/-- Each squared matrix entry is bounded by `sdeFrobeniusSq A`. -/
theorem sq_entry_le_sdeFrobeniusSq {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (i : Fin d) (j : Fin m) :
    (A i j) ^ 2 ≤ sdeFrobeniusSq A := by
  rw [sdeFrobeniusSq_def]
  exact (Finset.single_le_sum (fun j' _ ↦ sq_nonneg (A i j')) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg (A i' j'))
      (Finset.mem_univ i))

/-- Each row sum of squares is bounded by `sdeFrobeniusSq A`. -/
theorem sum_sq_row_le_sdeFrobeniusSq {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (i : Fin d) :
    (∑ j : Fin m, (A i j) ^ 2) ≤ sdeFrobeniusSq A := by
  rw [sdeFrobeniusSq_def]
  exact Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg (A i' j'))
    (Finset.mem_univ i)

/-- Each matrix entry satisfies `|A i j| ≤ √(sdeFrobeniusSq A)`. -/
theorem abs_entry_le_sqrt_sdeFrobeniusSq {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (i : Fin d) (j : Fin m) :
    |A i j| ≤ √(sdeFrobeniusSq A) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_entry_le_sdeFrobeniusSq A i j)

/-- Trace identity `sdeFrobeniusSq A = Matrix.trace (Aᵀ * A)`. -/
theorem sdeFrobeniusSq_eq_trace_transpose_mul {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) :
    sdeFrobeniusSq A = Matrix.trace (Aᵀ * A) := by
  simp only [sdeFrobeniusSq_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

/-- Global Lipschitz condition for multidimensional SDE drift `b : Euc(d) → Euc(d)` and
dispersion `σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ` with constant `L ≥ 0`:
`‖b x - b y‖ ≤ L * ‖x - y‖` and `sdeFrobeniusSq (σ x - σ y) ≤ L ^ 2 * ‖x - y‖ ^ 2`. -/
def IsMultidimLipschitzCoeff {d m : ℕ} (b : Euc(d) → Euc(d))
    (σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧
    (∀ x y : Euc(d), ‖b x - b y‖ ≤ L * ‖x - y‖) ∧
    (∀ x y : Euc(d), sdeFrobeniusSq (σ x - σ y) ≤ L ^ 2 * ‖x - y‖ ^ 2)

/-- Definitional unfolding of `ProbabilityTheory.IsMultidimLipschitzCoeff`. -/
theorem isMultidimLipschitzCoeff_def {d m : ℕ} (b : Euc(d) → Euc(d))
    (σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ) (L : ℝ) :
    IsMultidimLipschitzCoeff b σ L =
      (0 ≤ L ∧
        (∀ x y : Euc(d), ‖b x - b y‖ ≤ L * ‖x - y‖) ∧
        (∀ x y : Euc(d), sdeFrobeniusSq (σ x - σ y) ≤ L ^ 2 * ‖x - y‖ ^ 2)) := rfl

/-- `simp` / `grind` characterization of `ProbabilityTheory.IsMultidimLipschitzCoeff`. -/
@[simp, grind =]
theorem isMultidimLipschitzCoeff_iff {d m : ℕ} {b : Euc(d) → Euc(d)}
    {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ} {L : ℝ} :
    IsMultidimLipschitzCoeff b σ L ↔
      0 ≤ L ∧
        (∀ x y : Euc(d), ‖b x - b y‖ ≤ L * ‖x - y‖) ∧
        (∀ x y : Euc(d), sdeFrobeniusSq (σ x - σ y) ≤ L ^ 2 * ‖x - y‖ ^ 2) := Iff.rfl

namespace IsMultidimLipschitzCoeff

variable {d m : ℕ} {b : Euc(d) → Euc(d)} {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ} {L : ℝ}

/-- Nonnegativity of the Lipschitz constant `L`. -/
theorem nonneg (h : IsMultidimLipschitzCoeff b σ L) : 0 ≤ L := h.1

/-- Global Lipschitz bound on the drift `b`. -/
theorem drift_lipschitz (h : IsMultidimLipschitzCoeff b σ L) (x y : Euc(d)) :
    ‖b x - b y‖ ≤ L * ‖x - y‖ := h.2.1 x y

/-- Global Frobenius-square Lipschitz bound on the diffusion matrix `σ`. -/
theorem diff_sdeFrobeniusSq_lipschitz (h : IsMultidimLipschitzCoeff b σ L) (x y : Euc(d)) :
    sdeFrobeniusSq (σ x - σ y) ≤ L ^ 2 * ‖x - y‖ ^ 2 := h.2.2 x y

/-- Continuity of the drift `b`. -/
theorem continuous_drift (h : IsMultidimLipschitzCoeff b σ L) : Continuous b :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L, h.nonneg⟩) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact h.drift_lipschitz x y).continuous

/-- Continuity of each matrix entry `x ↦ σ x i j`. -/
theorem continuous_diff_entry (h : IsMultidimLipschitzCoeff b σ L) (i : Fin d) (j : Fin m) :
    Continuous (fun x ↦ σ x i j) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨L, h.nonneg⟩) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  change |σ x i j - σ y i j| ≤ L * ‖x - y‖
  have hsq : |σ x i j - σ y i j| ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
    rw [sq_abs, mul_pow]
    exact (sq_entry_le_sdeFrobeniusSq (σ x - σ y) i j).trans (h.diff_sdeFrobeniusSq_lipschitz x y)
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg h.nonneg (norm_nonneg _))).2

/-- Continuity of the diffusion matrix field `σ`. -/
theorem continuous_diff (h : IsMultidimLipschitzCoeff b σ L) : Continuous σ :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ h.continuous_diff_entry i j

/-- Linear growth bound `‖b x‖ ≤ ‖b 0‖ + L * ‖x‖`. -/
theorem norm_drift_le (h : IsMultidimLipschitzCoeff b σ L) (x : Euc(d)) :
    ‖b x‖ ≤ ‖b 0‖ + L * ‖x‖ := by
  calc ‖b x‖ = ‖b 0 + (b x - b 0)‖ := by rw [add_sub_cancel]
    _ ≤ ‖b 0‖ + ‖b x - b 0‖ := norm_add_le _ _
    _ ≤ ‖b 0‖ + L * ‖x - 0‖ := add_le_add le_rfl (h.drift_lipschitz x 0)
    _ = ‖b 0‖ + L * ‖x‖ := by rw [sub_zero]

/-- Quadratic linear-growth bound `‖b x‖ ^ 2 ≤ 2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * ‖x‖ ^ 2`. -/
theorem norm_drift_sq_le (h : IsMultidimLipschitzCoeff b σ L) (x : Euc(d)) :
    ‖b x‖ ^ 2 ≤ 2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * ‖x‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (h.norm_drift_le x) 2
  nlinarith [sq_nonneg (‖b 0‖ - L * ‖x‖)]

/-- Quadratic linear-growth bound
`sdeFrobeniusSq (σ x) ≤ 2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ‖x‖ ^ 2`. -/
theorem sdeFrobeniusSq_diff_le (h : IsMultidimLipschitzCoeff b σ L) (x : Euc(d)) :
    sdeFrobeniusSq (σ x) ≤ 2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ‖x‖ ^ 2 := by
  calc sdeFrobeniusSq (σ x)
      = sdeFrobeniusSq (σ 0 + (σ x - σ 0)) := by rw [add_sub_cancel]
    _ ≤ 2 * sdeFrobeniusSq (σ 0) + 2 * sdeFrobeniusSq (σ x - σ 0) := sdeFrobeniusSq_add_le _ _
    _ ≤ 2 * sdeFrobeniusSq (σ 0) + 2 * (L ^ 2 * ‖x - 0‖ ^ 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.diff_sdeFrobeniusSq_lipschitz x 0)
          (by norm_num))
    _ = 2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ‖x‖ ^ 2 := by rw [sub_zero, mul_assoc]

/-- Quartic linear-growth bound `‖b x‖ ^ 4 ≤ 8 * ‖b 0‖ ^ 4 + 8 * L ^ 4 * ‖x‖ ^ 4`. -/
theorem norm_drift_pow_four_le (h : IsMultidimLipschitzCoeff b σ L) (x : Euc(d)) :
    ‖b x‖ ^ 4 ≤ 8 * ‖b 0‖ ^ 4 + 8 * L ^ 4 * ‖x‖ ^ 4 := by
  have h1 : ‖b x‖ ^ 4 ≤ (2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * ‖x‖ ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (h.norm_drift_sq_le x) 2
  nlinarith [sq_nonneg (‖b 0‖ ^ 2 - L ^ 2 * ‖x‖ ^ 2)]

/-- Quartic linear-growth bound
`(sdeFrobeniusSq (σ x)) ^ 2 ≤ 8 * (sdeFrobeniusSq (σ 0)) ^ 2 + 8 * L ^ 4 * ‖x‖ ^ 4`. -/
theorem sdeFrobeniusSq_diff_sq_le (h : IsMultidimLipschitzCoeff b σ L) (x : Euc(d)) :
    (sdeFrobeniusSq (σ x)) ^ 2 ≤ 8 * (sdeFrobeniusSq (σ 0)) ^ 2 + 8 * L ^ 4 * ‖x‖ ^ 4 := by
  have h1 : (sdeFrobeniusSq (σ x)) ^ 2 ≤
      (2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ‖x‖ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sdeFrobeniusSq_nonneg _) (h.sdeFrobeniusSq_diff_le x) 2
  nlinarith [sq_nonneg (sdeFrobeniusSq (σ 0) - L ^ 2 * ‖x‖ ^ 2)]

end IsMultidimLipschitzCoeff

end FrobeniusAndLipschitz

/-! ### Multidimensional Itô SDE solution predicate and `IsMultiItoProcess` bridge -/

section SolutionPredicate

/-- Unconditional identity converting an `ℝ`-interval integral `(0 : ℝ)..(t : ℝ)` of `f r.toNNReal`
into a half-line `nnvolume` set integral over `Set.Ioc 0 t`. -/
theorem intervalIntegral_toNNReal_eq_setIntegral_Ioc (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    (∫ r in (0 : ℝ)..(t : ℝ), f r.toNNReal) = ∫ s in Set.Ioc 0 t, f s ∂nnvolume := by
  have hmap : (nnvolume.restrict (Set.Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)) := by
    rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc t,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
      Measure.restrict_restrict measurableSet_Ici,
      Set.inter_eq_right.mpr fun (r : ℝ) (hr : r ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← hmap,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  simp only [Real.toNNReal_coe]

/-- Strong solution predicate on `[0, T]` for the multidimensional Itô stochastic differential
equation $\mathrm{d}X_t = b(X_t)\,\mathrm{d}t + \sigma(X_t)\,\mathrm{d}B_t$ with initial datum
`X₀ : Ω → Euc(d)` driven by `hB : IsFilteredIndepPreBrownian ℱ B P`. -/
def SolvesMultidimItoSDE {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0)
    (X₀ : Ω → Euc(d)) (b : Euc(d) → Euc(d))
    (σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ)
    (X : ℝ≥0 → Ω → Euc(d)) : Prop :=
  StronglyAdapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
    (∀ i : Fin d, ∀ᵐ ω ∂P,
      IntegrableOn (fun s ↦ (b (X s ω)).ofLp i) (Set.Ioc 0 T) nnvolume) ∧
    (∀ i : Fin d, ∀ j : Fin m, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ (X s ω) i j)) ∧
    (∀ t ≤ T, ∀ i : Fin d,
      (fun ω ↦ (X t ω).ofLp i) =ᵐ[P] fun ω ↦ (X₀ ω).ofLp i +
        (∫ s in (0 : ℝ)..(t : ℝ), (b (X s.toNNReal ω)).ofLp i) +
        multiLocalItoIntegral hB (fun j s ω ↦ σ (X s ω) i j) t ω)

/-- Definitional unfolding of `ProbabilityTheory.SolvesMultidimItoSDE`. -/
theorem solvesMultidimItoSDE_def {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0)
    (X₀ : Ω → Euc(d)) (b : Euc(d) → Euc(d))
    (σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ)
    (X : ℝ≥0 → Ω → Euc(d)) :
    SolvesMultidimItoSDE hB T X₀ b σ X =
      (StronglyAdapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
        (∀ i : Fin d, ∀ᵐ ω ∂P,
          IntegrableOn (fun s ↦ (b (X s ω)).ofLp i) (Set.Ioc 0 T) nnvolume) ∧
        (∀ i : Fin d, ∀ j : Fin m, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ (X s ω) i j)) ∧
        (∀ t ≤ T, ∀ i : Fin d,
          (fun ω ↦ (X t ω).ofLp i) =ᵐ[P] fun ω ↦ (X₀ ω).ofLp i +
            (∫ s in (0 : ℝ)..(t : ℝ), (b (X s.toNNReal ω)).ofLp i) +
            multiLocalItoIntegral hB (fun j s ω ↦ σ (X s ω) i j) t ω)) := rfl

/-- `simp` / `grind` characterization of `ProbabilityTheory.SolvesMultidimItoSDE`. -/
@[simp, grind =]
theorem solvesMultidimItoSDE_iff {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {T : ℝ≥0}
    {X₀ : Ω → Euc(d)} {b : Euc(d) → Euc(d)}
    {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ}
    {X : ℝ≥0 → Ω → Euc(d)} :
    SolvesMultidimItoSDE hB T X₀ b σ X ↔
      StronglyAdapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
        (∀ i : Fin d, ∀ᵐ ω ∂P,
          IntegrableOn (fun s ↦ (b (X s ω)).ofLp i) (Set.Ioc 0 T) nnvolume) ∧
        (∀ i : Fin d, ∀ j : Fin m, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ (X s ω) i j)) ∧
        (∀ t ≤ T, ∀ i : Fin d,
          (fun ω ↦ (X t ω).ofLp i) =ᵐ[P] fun ω ↦ (X₀ ω).ofLp i +
            (∫ s in (0 : ℝ)..(t : ℝ), (b (X s.toNNReal ω)).ofLp i) +
            multiLocalItoIntegral hB (fun j s ω ↦ σ (X s ω) i j) t ω) := Iff.rfl

/-- Equivalent characterization of `SolvesMultidimItoSDE` using half-line `nnvolume` integrals
over `Set.Ioc 0 t`. -/
theorem solvesMultidimItoSDE_iff_setIntegral_Ioc {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {T : ℝ≥0}
    {X₀ : Ω → Euc(d)} {b : Euc(d) → Euc(d)}
    {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ}
    {X : ℝ≥0 → Ω → Euc(d)} :
    SolvesMultidimItoSDE hB T X₀ b σ X ↔
      StronglyAdapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
        (∀ i : Fin d, ∀ᵐ ω ∂P,
          IntegrableOn (fun s ↦ (b (X s ω)).ofLp i) (Set.Ioc 0 T) nnvolume) ∧
        (∀ i : Fin d, ∀ j : Fin m, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ (X s ω) i j)) ∧
        (∀ t ≤ T, ∀ i : Fin d,
          (fun ω ↦ (X t ω).ofLp i) =ᵐ[P] fun ω ↦ (X₀ ω).ofLp i +
            (∫ s in Set.Ioc 0 t, (b (X s ω)).ofLp i ∂nnvolume) +
            multiLocalItoIntegral hB (fun j s ω ↦ σ (X s ω) i j) t ω) := by
  simp only [solvesMultidimItoSDE_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun t _ ↦ forall_congr' fun i ↦ ?_
  have heq : (fun ω ↦ (X₀ ω).ofLp i +
      (∫ s in (0 : ℝ)..(t : ℝ), (b (X s.toNNReal ω)).ofLp i) +
      multiLocalItoIntegral hB (fun j s ω ↦ σ (X s ω) i j) t ω) =
      fun ω ↦ (X₀ ω).ofLp i +
        (∫ s in Set.Ioc 0 t, (b (X s ω)).ofLp i ∂nnvolume) +
        multiLocalItoIntegral hB (fun j s ω ↦ σ (X s ω) i j) t ω := by
    ext ω
    rw [intervalIntegral_toNNReal_eq_setIntegral_Ioc (fun u ↦ (b (X u ω)).ofLp i) t]
  rw [heq]

namespace SolvesMultidimItoSDE

variable {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hB : IsFilteredIndepPreBrownian ℱ B P} {T : ℝ≥0}
  {X₀ : Ω → Euc(d)} {b : Euc(d) → Euc(d)}
  {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ} {X : ℝ≥0 → Ω → Euc(d)}

/-- Strong adaptation of a solution `X`. -/
theorem stronglyAdapted (hX : SolvesMultidimItoSDE hB T X₀ b σ X) :
    StronglyAdapted ℱ X := hX.1

/-- Almost-sure sample-path continuity of a solution `X`. -/
theorem ae_continuous (hX : SolvesMultidimItoSDE hB T X₀ b σ X) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := hX.2.1

/-- Almost-sure pathwise Lebesgue integrability of each drift coordinate `b (X s ω) i` on
`(0, T]`. -/
theorem ae_integrable_drift (hX : SolvesMultidimItoSDE hB T X₀ b σ X) (i : Fin d) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (b (X s ω)).ofLp i) (Set.Ioc 0 T) nnvolume := hX.2.2.1 i

/-- Local Brownian integrability of each diffusion coordinate `σ (X s ω) i j`. -/
theorem locallyBrownianIntegrable (hX : SolvesMultidimItoSDE hB T X₀ b σ X)
    (i : Fin d) (j : Fin m) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ (X s ω) i j) := hX.2.2.2.1 i j

/-- Fixed-time coordinatewise SDE identity for `t ≤ T`. -/
theorem ae_eq (hX : SolvesMultidimItoSDE hB T X₀ b σ X) {t : ℝ≥0} (ht : t ≤ T) (i : Fin d) :
    (fun ω ↦ (X t ω).ofLp i) =ᵐ[P] fun ω ↦ (X₀ ω).ofLp i +
      (∫ s in (0 : ℝ)..(t : ℝ), (b (X s.toNNReal ω)).ofLp i) +
      multiLocalItoIntegral hB (fun j s ω ↦ σ (X s ω) i j) t ω := hX.2.2.2.2 t ht i

/-- Fixed-time coordinatewise SDE identity in `nnvolume` `Ioc` form for `t ≤ T`. -/
theorem ae_eq_setIntegral_Ioc (hX : SolvesMultidimItoSDE hB T X₀ b σ X)
    {t : ℝ≥0} (ht : t ≤ T) (i : Fin d) :
    (fun ω ↦ (X t ω).ofLp i) =ᵐ[P] fun ω ↦ (X₀ ω).ofLp i +
      (∫ s in Set.Ioc 0 t, (b (X s ω)).ofLp i ∂nnvolume) +
      multiLocalItoIntegral hB (fun j s ω ↦ σ (X s ω) i j) t ω := by
  refine (hX.ae_eq ht i).trans (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [intervalIntegral_toNNReal_eq_setIntegral_Ioc (fun u ↦ (b (X u ω)).ofLp i) t]

/-- Restriction of a `[0, T]` solution to any smaller horizon `T' ≤ T`. -/
theorem mono_horizon (hX : SolvesMultidimItoSDE hB T X₀ b σ X) {T' : ℝ≥0} (hT' : T' ≤ T) :
    SolvesMultidimItoSDE hB T' X₀ b σ X :=
  ⟨hX.1, hX.2.1, fun i ↦ (hX.2.2.1 i).mono fun _ hω ↦ hω.mono_set (Set.Ioc_subset_Ioc_right hT'),
    hX.2.2.2.1, fun t ht i ↦ hX.2.2.2.2 t (ht.trans hT') i⟩

/-- Simultaneous pathwise SDE identity for all `t ≤ T` outside a single `P`-null set when `b`
is continuous and `B` has `P`-a.s. continuous paths. -/
theorem ae_forall_le_eq_setIntegral_Ioc (hX : SolvesMultidimItoSDE hB T X₀ b σ X)
    (hB_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hb_cont : Continuous b) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i : Fin d,
      (X t ω).ofLp i = (X₀ ω).ofLp i +
        (∫ s in Set.Ioc 0 t, (b (X s ω)).ofLp i ∂nnvolume) +
        multiLocalItoIntegral hB (fun j s ω ↦ σ (X s ω) i j) t ω := by
  let qPt (q : ℚ) : ℝ≥0 := min (Real.toNNReal q) T
  have hall_grid : ∀ᵐ ω ∂P, ∀ i : Fin d,
      ((X T ω).ofLp i = (X₀ ω).ofLp i +
        (∫ s in Set.Ioc 0 T, (b (X s ω)).ofLp i ∂nnvolume) +
        multiLocalItoIntegral hB (fun j s ω ↦ σ (X s ω) i j) T ω) ∧
      (∀ q : ℚ, (X (qPt q) ω).ofLp i = (X₀ ω).ofLp i +
        (∫ s in Set.Ioc 0 (qPt q), (b (X s ω)).ofLp i ∂nnvolume) +
        multiLocalItoIntegral hB (fun j s ω ↦ σ (X s ω) i j) (qPt q) ω) := by
    rw [ae_all_iff]
    intro i
    filter_upwards [hX.ae_eq_setIntegral_Ioc le_rfl i,
      ae_all_iff.mpr fun q : ℚ ↦ hX.ae_eq_setIntegral_Ioc (min_le_right (Real.toNNReal q) T) i]
      with ω hT hq
    exact ⟨hT, hq⟩
  have hM_cont : ∀ᵐ ω ∂P, ∀ i : Fin d,
      Continuous (fun t ↦ multiLocalItoIntegral hB (fun j s ω ↦ σ (X s ω) i j) t ω) := by
    rw [ae_all_iff]
    intro i
    exact hB.ae_continuous_multiLocalItoIntegral hB_cont (hX.locallyBrownianIntegrable i)
  filter_upwards [hX.ae_continuous, hM_cont, hall_grid] with ω hcX hcM hωD t ht i
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact (hωD i).1
  · have hcoord_cont : Continuous (fun u : ℝ≥0 ↦ (X u ω).ofLp i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hcX
    have hint_all : ∀ S : ℝ≥0,
        IntegrableOn (fun s ↦ (b (X s ω)).ofLp i) (Set.Ioc 0 S) nnvolume :=
      fun S ↦ (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
        (hb_cont.comp hcX)).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hrhs_cont : Continuous (fun u : ℝ≥0 ↦ (X₀ ω).ofLp i +
        (∫ s in Set.Ioc 0 u, (b (X s ω)).ofLp i ∂nnvolume) +
        multiLocalItoIntegral hB (fun j s ω ↦ σ (X s ω) i j) u ω) :=
      (continuous_const.add (continuous_integral_Ioc_of_forall_integrable hint_all)).add (hcM i)
    have hex_q (n : ℕ) :
        ∃ q : ℚ, Real.toNNReal q ≤ T ∧ t ≤ Real.toNNReal q ∧
          (Real.toNNReal q : ℝ) ≤ (t : ℝ) + 1 / ((n : ℝ) + 1) := by
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
        (lt_min (lt_add_of_pos_right (t : ℝ) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
          (NNReal.coe_lt_coe.mpr hlt))
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := t.coe_nonneg.trans hr1.le
      refine ⟨r, ?_, ?_, ?_⟩
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]
        exact hr2.le.trans (min_le_right _ _)
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]
        exact hr1.le
      · rw [Real.coe_toNNReal _ hr0]
        exact hr2.le.trans (min_le_left _ _)
    choose q hqT htq hq_up using hex_q
    have hq_tend : Tendsto (fun n ↦ qPt (q n)) atTop (𝓝 t) := by
      rw [← NNReal.tendsto_coe]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        (fun n ↦ NNReal.coe_le_coe.mpr (by simpa [qPt, min_eq_left (hqT n)] using htq n))
        (fun n ↦ by simpa [qPt, min_eq_left (hqT n)] using hq_up n)
    refine tendsto_nhds_unique (hcoord_cont.tendsto t |>.comp hq_tend) ?_
    refine (hrhs_cont.tendsto t |>.comp hq_tend).congr fun n ↦ ?_
    exact ((hωD i).2 (q n)).symm

end SolvesMultidimItoSDE

/-- Predictable left-sample regularization of `t ↦ X (min t T)` in `EuclideanSpace ℝ (Fin d)`. -/
def stoppedStateProcess {d : ℕ} {Ω : Type*} (T : ℝ≥0) (X : ℝ≥0 → Ω → Euc(d))
    (t : ℝ≥0) (ω : Ω) : Euc(d) :=
  predictableLeftSample (fun s ω' ↦ X (min s T) ω') t ω

/-- Definitional unfolding of `ProbabilityTheory.stoppedStateProcess`. -/
theorem stoppedStateProcess_def {d : ℕ} {Ω : Type*} (T : ℝ≥0) (X : ℝ≥0 → Ω → Euc(d)) :
    stoppedStateProcess T X = predictableLeftSample (fun s ω' ↦ X (min s T) ω') := rfl

/-- Pointwise evaluation of `ProbabilityTheory.stoppedStateProcess`. -/
@[simp, grind =]
theorem stoppedStateProcess_apply {d : ℕ} {Ω : Type*} (T : ℝ≥0) (X : ℝ≥0 → Ω → Euc(d))
    (t : ℝ≥0) (ω : Ω) :
    stoppedStateProcess T X t ω = predictableLeftSample (fun s ω' ↦ X (min s T) ω') t ω := rfl

/-- `stoppedStateProcess T X` is `IsStronglyPredictable ℱ` on any raw filtration `ℱ` whenever `X`
is `StronglyAdapted ℱ`. -/
theorem isStronglyPredictable_stoppedStateProcess {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → Euc(d)}
    (hX : StronglyAdapted ℱ X) (T : ℝ≥0) :
    IsStronglyPredictable ℱ (stoppedStateProcess T X) :=
  isStronglyPredictable_predictableLeftSample fun t ↦ (hX (min t T)).mono (ℱ.mono (min_le_left t T))

/-- On almost every sample path, `stoppedStateProcess T X t ω = X (min t T) ω` for all `t`. -/
theorem stoppedStateProcess_ae_eq_min {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → Euc(d)}
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, stoppedStateProcess T X t ω = X (min t T) ω := by
  filter_upwards [hX_cont] with ω hω t
  exact predictableLeftSample_eq_of_continuous (hω.comp (continuous_id.min continuous_const)) t

/-- Predictable left-sample regularization of the `i`-th coordinate of `X` stopped at `T`. -/
def stoppedCoordProcess {d : ℕ} {Ω : Type*} (T : ℝ≥0) (X : ℝ≥0 → Ω → Euc(d)) (i : Fin d)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  predictableLeftSample (fun s ω' ↦ (X (min s T) ω').ofLp i) t ω

/-- Definitional unfolding of `ProbabilityTheory.stoppedCoordProcess`. -/
theorem stoppedCoordProcess_def {d : ℕ} {Ω : Type*} (T : ℝ≥0) (X : ℝ≥0 → Ω → Euc(d))
    (i : Fin d) :
    stoppedCoordProcess T X i =
      predictableLeftSample (fun s ω' ↦ (X (min s T) ω').ofLp i) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.stoppedCoordProcess`. -/
@[simp, grind =]
theorem stoppedCoordProcess_apply {d : ℕ} {Ω : Type*} (T : ℝ≥0) (X : ℝ≥0 → Ω → Euc(d))
    (i : Fin d) (t : ℝ≥0) (ω : Ω) :
    stoppedCoordProcess T X i t ω =
      predictableLeftSample (fun s ω' ↦ (X (min s T) ω').ofLp i) t ω := rfl

/-- `stoppedCoordProcess T X i` is `IsStronglyPredictable ℱ` on any raw filtration `ℱ`. -/
theorem isStronglyPredictable_stoppedCoordProcess {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → Euc(d)}
    (hX : StronglyAdapted ℱ X) (T : ℝ≥0) (i : Fin d) :
    IsStronglyPredictable ℱ (stoppedCoordProcess T X i) :=
  isStronglyPredictable_predictableLeftSample fun t ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable
      ((hX (min t T)).mono (ℱ.mono (min_le_left t T)))

/-- On almost every sample path, `stoppedCoordProcess T X i t ω = (X (min t T) ω).ofLp i` for all
`t : ℝ≥0`. -/
theorem stoppedCoordProcess_ae_eq_min {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → Euc(d)}
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (T : ℝ≥0) (i : Fin d) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, stoppedCoordProcess T X i t ω = (X (min t T) ω).ofLp i := by
  filter_upwards [hX_cont] with ω hω t
  have hc : Continuous (fun s : ℝ≥0 ↦ (X (min s T) ω).ofLp i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
      (hω.comp (continuous_id.min continuous_const))
  exact predictableLeftSample_eq_of_continuous hc t

/-- On almost every sample path, `stoppedCoordProcess T X i t ω = (X t ω).ofLp i` for all
`t ≤ T`. -/
theorem stoppedCoordProcess_ae_eq_of_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → Euc(d)}
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (T : ℝ≥0) (i : Fin d) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, stoppedCoordProcess T X i t ω = (X t ω).ofLp i :=
  (stoppedCoordProcess_ae_eq_min hX_cont T i).mono fun ω hω t ht ↦ by
    rw [hω t, min_eq_left ht]

/-- `stoppedCoordProcess T X i` has `P`-almost surely continuous sample paths. -/
theorem ae_continuous_stoppedCoordProcess {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → Euc(d)}
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (T : ℝ≥0) (i : Fin d) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ stoppedCoordProcess T X i t ω) := by
  filter_upwards [hX_cont, stoppedCoordProcess_ae_eq_min hX_cont T i] with ω hcX heq
  exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
    (hcX.comp (continuous_id.min continuous_const))).congr fun t ↦ (heq t).symm

/-- Bridge from `SolvesMultidimItoSDE` on `[0, T]` to `IsMultiItoProcess` on `[0, ∞)` for the
stopped predictable coordinate process `stoppedCoordProcess T X i`. -/
theorem isMultiItoProcess_stoppedCoord_of_solvesMultidimItoSDE {d m : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {T : ℝ≥0}
    {X₀ : Ω → Euc(d)} {b : Euc(d) → Euc(d)}
    {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ} {X : ℝ≥0 → Ω → Euc(d)}
    (hX : SolvesMultidimItoSDE hB T X₀ b σ X)
    (hB_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hX₀_meas : Measurable[ℱ 0] X₀)
    (hX₀_L2 : MemLp (fun ω ↦ ‖X₀ ω‖) 2 P)
    (i : Fin d) {a_T : ℝ≥0 → Ω → ℝ}
    (ha_bi : BrownianIntegrable ℱ P a_T)
    (ha_eq : ∀ᵐ ω ∂P, ∀ s ≤ T, a_T s ω = (b (X s ω)).ofLp i)
    (hσ_bi : ∀ j : Fin m, BrownianIntegrable ℱ P (fun s ω ↦ if s ≤ T then σ (X s ω) i j else 0)) :
    IsMultiItoProcess ℱ B P hB.coord_isFilteredPreBrownianReal
      (stoppedCoordProcess T X i) (fun ω ↦ (X₀ ω).ofLp i)
      (fun s ω ↦ if s ≤ T then a_T s ω else 0)
      (fun j s ω ↦ if s ≤ T then σ (X s ω) i j else 0) := by
  have := hB.isProbabilityMeasure
  let a_cut : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ T then a_T s ω else 0
  let σ_cut : Fin m → ℝ≥0 → Ω → ℝ := fun j s ω ↦ if s ≤ T then σ (X s ω) i j else 0
  have ha_cut_bi : BrownianIntegrable ℱ P a_cut := by
    simpa only [a_cut, WithTop.coe_le_coe] using ha_bi.ite_le (isStoppingTime_const ℱ T)
  have hX₀_sm : StronglyMeasurable[ℱ 0] (fun ω ↦ (X₀ ω).ofLp i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable
      hX₀_meas.stronglyMeasurable
  have hX₀_lp : MemLp (fun ω ↦ (X₀ ω).ofLp i) 2 P :=
    hX₀_L2.mono ((hX₀_sm.mono (ℱ.le 0)).aestronglyMeasurable) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _)]
      exact abs_ofLp_le_norm (X₀ ω) i)
  have h1_loc : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    ⟨stronglyMeasurable_const, .of_forall fun _ S ↦ by
      rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]; exact memLp_const 1⟩
  have hdec (t : ℝ≥0) : stoppedCoordProcess T X i t =ᵐ[P] fun ω ↦
      (X₀ ω).ofLp i + (∫ s in Set.Ioc 0 t, a_cut s ω ∂nnvolume) +
        ∑ j : Fin m, (hB.coord_isFilteredPreBrownianReal j).itoIntegral (σ_cut j) t ω := by
    have hstop_M : ∀ᵐ ω ∂P, ∀ j : Fin m,
        (hB.coord_isFilteredPreBrownianReal j).localItoIntegral (fun s ω' ↦ σ (X s ω') i j)
          (min t T) ω =
          (hB.coord_isFilteredPreBrownianReal j).itoIntegral (σ_cut j) t ω := by
      rw [ae_all_iff]
      intro j
      let hWj := hB.coord_isFilteredPreBrownianReal j
      have h1 := (hWj.stoppedProcess_localItoIntegral_indist (hB_cont j)
        (hX.locallyBrownianIntegrable i j) (isStoppingTime_const ℱ T)).ae_eq_eval t
      have hite_eq : (fun (s : ℝ≥0) ω' ↦ if (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then
          σ (X s ω') i j else 0) = σ_cut j := by
        ext s ω'; dsimp only [σ_cut]
        by_cases hs : s ≤ T
        · rw [ite_eq_left (WithTop.coe_le_coe.mpr hs), ite_eq_left hs]
        · rw [ite_eq_right (fun h ↦ hs (WithTop.coe_le_coe.mp h)), ite_eq_right hs]
      rw [hite_eq] at h1
      have h2 := (hWj.localItoIntegral_eq_itoIntegral_indist (hB_cont j) (hσ_bi j)).ae_eq_eval t
      filter_upwards [h1, h2] with ω hω1 hω2
      have hmin : stoppedProcess (hWj.localItoIntegral (fun s ω' ↦ σ (X s ω') i j))
          (fun _ ↦ (T : WithTop ℝ≥0)) t ω =
          hWj.localItoIntegral (fun s ω' ↦ σ (X s ω') i j) (min t T) ω := by
        by_cases htT : t ≤ T
        · rw [stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0))
            (WithTop.coe_le_coe.mpr htT), min_eq_left htT]
        · have hTt : T ≤ t := (lt_of_not_ge htT).le
          rw [stoppedProcess_eq_of_ge (τ := fun _ ↦ (T : WithTop ℝ≥0))
            (WithTop.coe_le_coe.mpr hTt), min_eq_right hTt]; rfl
      exact hmin.symm.trans (hω1.trans hω2)
    filter_upwards [stoppedCoordProcess_ae_eq_min hX.ae_continuous T i,
      hX.ae_eq_setIntegral_Ioc (min_le_right t T) i,
      ha_bi.locallyBrownianIntegrable.ae_integrableOn_mul h1_loc,
      ha_eq, hstop_M] with ω hsc hxe hint_a haω hMω
    rw [hsc t, hxe, multiLocalItoIntegral_apply]
    have hint_t : IntegrableOn (fun s ↦ a_T s ω) (Set.Ioc 0 t) nnvolume := by
      simpa only [Pi.one_apply, mul_one] using hint_a t
    have hdrift : (∫ s in Set.Ioc 0 (min t T), (b (X s ω)).ofLp i ∂nnvolume) =
        ∫ s in Set.Ioc 0 t, a_cut s ω ∂nnvolume := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := min t T)) (min_le_left t T),
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          ((hint_t.mono_set (Set.Ioc_subset_Ioc_right (min_le_left t T))).congr_fun
            (fun s hs ↦ by
              dsimp only [a_cut]
              rw [ite_eq_left (hs.2.trans (min_le_right t T)),
                haω s (hs.2.trans (min_le_right t T))])
            measurableSet_Ioc)
          ((integrableOn_zero (μ := nnvolume) (s := Set.Ioc (min t T) t)).congr_fun
            (fun s hs ↦ by
              have hnot : ¬ s ≤ T := fun hsT ↦ hs.1.not_ge (le_min hs.2 hsT)
              dsimp only [a_cut]; exact (ite_eq_right hnot).symm)
            measurableSet_Ioc)]
      have h1 : ∫ s in Set.Ioc 0 (min t T), a_cut s ω ∂nnvolume =
          ∫ s in Set.Ioc 0 (min t T), (b (X s ω)).ofLp i ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          dsimp only [a_cut]
          rw [ite_eq_left (hs.2.trans (min_le_right t T)), haω s (hs.2.trans (min_le_right t T))]
      have h2 : ∫ s in Set.Ioc (min t T) t, a_cut s ω ∂nnvolume = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
          have hnot : ¬ s ≤ T := fun hsT ↦ hs.1.not_ge (le_min hs.2 hsT)
          dsimp only [a_cut]; exact ite_eq_right hnot
      rw [h1, h2, add_zero]
    rw [hdrift]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ hMω j
  rw [isMultiItoProcess_iff]
  refine ⟨hX₀_sm, hX₀_lp, isStronglyPredictable_stoppedCoordProcess hX.stronglyAdapted T i,
    ae_continuous_stoppedCoordProcess hX.ae_continuous T i, fun t ↦ ?_, ha_cut_bi, hσ_bi, hdec⟩
  have hrhs_lp : MemLp (fun ω ↦ (X₀ ω).ofLp i + (∫ s in Set.Ioc 0 t, a_cut s ω ∂nnvolume) +
      ∑ j : Fin m, (hB.coord_isFilteredPreBrownianReal j).itoIntegral (σ_cut j) t ω) 2 P :=
    (hX₀_lp.add (memLp_and_integral_sq_integral_Ioc_le_general ha_cut_bi t).1).add
      (memLp_finsetSum Finset.univ fun j _ ↦
        (hB.coord_isFilteredPreBrownianReal j).memLp_itoIntegral (hB_cont j) (hσ_bi j) t)
  exact hrhs_lp.ae_eq (hdec t).symm

/-- `IsMultiItoProcess` bridge when `b(X)` and `σ(X)` are globally `BrownianIntegrable`. -/
theorem isMultiItoProcess_coord_of_solvesMultidimItoSDE {d m : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {T : ℝ≥0}
    {X₀ : Ω → Euc(d)} {b : Euc(d) → Euc(d)}
    {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ} {X : ℝ≥0 → Ω → Euc(d)}
    (hX : SolvesMultidimItoSDE hB T X₀ b σ X)
    (hB_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hX₀_meas : Measurable[ℱ 0] X₀)
    (hX₀_L2 : MemLp (fun ω ↦ ‖X₀ ω‖) 2 P)
    (hb_bi : ∀ i : Fin d, BrownianIntegrable ℱ P (fun s ω ↦ (b (X s ω)).ofLp i))
    (hσ_bi : ∀ i : Fin d, ∀ j : Fin m, BrownianIntegrable ℱ P (fun s ω ↦ σ (X s ω) i j))
    (i : Fin d) :
    IsMultiItoProcess ℱ B P hB.coord_isFilteredPreBrownianReal
      (stoppedCoordProcess T X i) (fun ω ↦ (X₀ ω).ofLp i)
      (fun s ω ↦ if s ≤ T then (b (X s ω)).ofLp i else 0)
      (fun j s ω ↦ if s ≤ T then σ (X s ω) i j else 0) :=
  isMultiItoProcess_stoppedCoord_of_solvesMultidimItoSDE hX hB_cont hX₀_meas hX₀_L2 i (hb_bi i)
    (.of_forall fun _ _ _ ↦ rfl) fun j ↦ by
      simpa only [WithTop.coe_le_coe] using (hσ_bi i j).ite_le (isStoppingTime_const ℱ T)

end SolutionPredicate

/-! ### Reusable integral and norm inequalities for SDE moment estimates -/

section IntegralHelpers

/-- Fourth-power triangle inequality `(x + y + z) ^ 4 ≤ 27 * (x ^ 4 + y ^ 4 + z ^ 4)`. -/
theorem add_add_pow_four_le (x y z : ℝ) :
    (x + y + z) ^ 4 ≤ 27 * (x ^ 4 + y ^ 4 + z ^ 4) := by
  have h1 : (x + y + z) ^ 4 ≤ (3 * (x ^ 2 + y ^ 2 + z ^ 2)) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _)
      (by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]) 2
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (y ^ 2 - z ^ 2), sq_nonneg (z ^ 2 - x ^ 2)]

/-- Two-term fourth-power triangle inequality `(x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4)`. -/
theorem add_pow_four_le (x y : ℝ) :
    (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have h1 : (x + y) ^ 4 ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [sq_nonneg (x - y)]) 2
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]

/-- Cauchy–Schwarz bound on `Set.Ioc s t`:
`(∫ u in Set.Ioc s t, |f u| ∂nnvolume) ^ 2 ≤`
`((t : ℝ) - (s : ℝ)) * ∫ u in Set.Ioc s t, (f u) ^ 2 ∂nnvolume`. -/
theorem sq_setIntegral_Ioc_sub_le {f : ℝ≥0 → ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (hf1 : IntegrableOn f (Set.Ioc s t) nnvolume)
    (hf2 : IntegrableOn (fun u ↦ (f u) ^ 2) (Set.Ioc s t) nnvolume) :
    (∫ u in Set.Ioc s t, |f u| ∂nnvolume) ^ 2 ≤
      ((t : ℝ) - (s : ℝ)) * ∫ u in Set.Ioc s t, (f u) ^ 2 ∂nnvolume := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  · have hpos : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt)
    let μ := nnvolume.restrict (Set.Ioc s t)
    have hvol : μ.real Set.univ = (t : ℝ) - (s : ℝ) := by
      rw [Measure.real, Measure.restrict_apply_univ, nnvolume_Ioc,
        ENNReal.coe_toReal, NNReal.coe_sub hst]
    set c : ℝ := (∫ u, |f u| ∂μ) / ((t : ℝ) - (s : ℝ))
    have hnn : 0 ≤ ∫ u, (|f u| - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hrew : (fun u ↦ (|f u| - c) ^ 2) = fun u ↦ ((f u) ^ 2 - (2 * c) * |f u|) + c ^ 2 :=
      funext fun u ↦ by rw [sub_sq, sq_abs]; ring
    have hfin : IsFiniteMeasure μ :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    have h1 : Integrable (fun u ↦ |f u|) μ := hf1.abs
    have h2 : Integrable (fun u ↦ (f u) ^ 2) μ := hf2
    rw [hrew, integral_add (f := fun u ↦ (f u) ^ 2 - (2 * c) * |f u|) (g := fun _ ↦ c ^ 2)
        (h2.sub (h1.const_mul (2 * c))) (integrable_const _),
      integral_sub (f := fun u ↦ (f u) ^ 2) (g := fun u ↦ (2 * c) * |f u|)
        h2 (h1.const_mul (2 * c)),
      integral_const_mul, integral_const, smul_eq_mul, hvol] at hnn
    have hdiv : (∫ u, |f u| ∂μ) ^ 2 / ((t : ℝ) - (s : ℝ)) ≤ ∫ u, (f u) ^ 2 ∂μ := by
      dsimp only [c] at hnn
      have hcalc : (∫ u, (f u) ^ 2 ∂μ) -
          2 * ((∫ u, |f u| ∂μ) / ((t : ℝ) - (s : ℝ))) * (∫ u, |f u| ∂μ) +
          ((∫ u, |f u| ∂μ) / ((t : ℝ) - (s : ℝ))) ^ 2 * ((t : ℝ) - (s : ℝ)) =
          (∫ u, (f u) ^ 2 ∂μ) - (∫ u, |f u| ∂μ) ^ 2 / ((t : ℝ) - (s : ℝ)) := by
        field_simp; ring
      linarith
    exact ((div_le_iff₀ hpos).mp hdiv).trans_eq (mul_comm _ _)

/-- Squared integral bound on `Set.Ioc s t`. -/
theorem sq_setIntegral_Ioc_le_of_le {f : ℝ≥0 → ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (hf1 : IntegrableOn f (Set.Ioc s t) nnvolume)
    (hf2 : IntegrableOn (fun u ↦ (f u) ^ 2) (Set.Ioc s t) nnvolume) :
    (∫ u in Set.Ioc s t, f u ∂nnvolume) ^ 2 ≤
      ((t : ℝ) - (s : ℝ)) * ∫ u in Set.Ioc s t, (f u) ^ 2 ∂nnvolume := by
  have habs : |∫ u in Set.Ioc s t, f u ∂nnvolume| ≤ ∫ u in Set.Ioc s t, |f u| ∂nnvolume :=
    norm_integral_le_integral_norm f
  calc (∫ u in Set.Ioc s t, f u ∂nnvolume) ^ 2
      = |∫ u in Set.Ioc s t, f u ∂nnvolume| ^ 2 := (sq_abs _).symm
    _ ≤ (∫ u in Set.Ioc s t, |f u| ∂nnvolume) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ ≤ ((t : ℝ) - (s : ℝ)) * ∫ u in Set.Ioc s t, (f u) ^ 2 ∂nnvolume :=
        sq_setIntegral_Ioc_sub_le hst hf1 hf2

/-- Fourth-power Hölder bound on `Set.Ioc s t`:
`(∫ u in Set.Ioc s t, f u ∂nnvolume) ^ 4 ≤`
`((t : ℝ) - (s : ℝ)) ^ 3 * ∫ u in Set.Ioc s t, (f u) ^ 4 ∂nnvolume`. -/
theorem pow_four_setIntegral_Ioc_le_of_le {f : ℝ≥0 → ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (hf1 : IntegrableOn f (Set.Ioc s t) nnvolume)
    (hf2 : IntegrableOn (fun u ↦ (f u) ^ 2) (Set.Ioc s t) nnvolume)
    (hf4 : IntegrableOn (fun u ↦ (f u) ^ 4) (Set.Ioc s t) nnvolume) :
    (∫ u in Set.Ioc s t, f u ∂nnvolume) ^ 4 ≤
      ((t : ℝ) - (s : ℝ)) ^ 3 * ∫ u in Set.Ioc s t, (f u) ^ 4 ∂nnvolume := by
  calc (∫ u in Set.Ioc s t, f u ∂nnvolume) ^ 4
      = ((∫ u in Set.Ioc s t, f u ∂nnvolume) ^ 2) ^ 2 := by ring
    _ ≤ (((t : ℝ) - (s : ℝ)) * ∫ u in Set.Ioc s t, (f u) ^ 2 ∂nnvolume) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) (sq_setIntegral_Ioc_le_of_le hst hf1 hf2) 2
    _ = ((t : ℝ) - (s : ℝ)) ^ 2 * (∫ u in Set.Ioc s t, (f u) ^ 2 ∂nnvolume) ^ 2 := by ring
    _ ≤ ((t : ℝ) - (s : ℝ)) ^ 2 *
          (((t : ℝ) - (s : ℝ)) * ∫ u in Set.Ioc s t, ((f u) ^ 2) ^ 2 ∂nnvolume) :=
        mul_le_mul_of_nonneg_left (sq_setIntegral_Ioc_le_of_le hst hf2 (by
          simpa only [← pow_mul] using hf4)) (sq_nonneg _)
    _ = ((t : ℝ) - (s : ℝ)) ^ 3 * ∫ u in Set.Ioc s t, (f u) ^ 4 ∂nnvolume := by
        simp only [← pow_mul]; ring

/-- Uniform horizon-wise $L^2$ bound implies `BrownianIntegrable` on a general filtered
probability space `(Ω, ℱ, P)`. -/
theorem brownianIntegrable_of_uniform_L2_bound_general
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable ℱ H)
    (hL2 : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ≤ T, MemLp (H t) 2 P ∧ ∫ ω, (H t ω) ^ 2 ∂P ≤ C) :
    BrownianIntegrable ℱ P H := by
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  obtain ⟨C, hC⟩ := hL2 T
  have hm : AEStronglyMeasurable (Function.uncurry H) ((timeMeasure T).prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr ⟨hm.pow 2, ?_⟩
  rw [HasFiniteIntegral,
    lintegral_prod (fun a ↦ ‖Function.uncurry H a ^ 2‖ₑ) (hm.pow 2).eNorm]
  have hinner : ∀ t ∈ Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ ω, ‖(H t ω) ^ 2‖ₑ ∂P ≤ ENNReal.ofReal (max 0 C) := fun t ht ↦ by
    obtain ⟨hmem, hle⟩ := hC t ht.2
    have heq : ∫⁻ ω, ‖(H t ω) ^ 2‖ₑ ∂P = ENNReal.ofReal (∫ ω, (H t ω) ^ 2 ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun ω ↦ by rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    rw [heq]
    exact ENNReal.ofReal_le_ofReal (hle.trans (le_max_right _ _))
  have hle_tot : ∫⁻ t, ∫⁻ ω, ‖(H t ω) ^ 2‖ₑ ∂P ∂(timeMeasure T) ≤
      ENNReal.ofReal (max 0 C) * (timeMeasure T) Set.univ := by
    rw [← lintegral_const]
    refine lintegral_mono_ae ?_
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hinner t ht
  exact hle_tot.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))

/-- Any adapted process with everywhere-continuous sample paths is `LocallyBrownianIntegrable`. -/
theorem locallyBrownianIntegrable_of_adapted_continuous
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {H : ℝ≥0 → Ω → ℝ} (hH_ad : Adapted ℱ H) (hH_cont : ∀ ω, Continuous (fun t ↦ H t ω)) :
    LocallyBrownianIntegrable ℱ P H := by
  have hsa : StronglyAdapted ℱ H := fun t ↦ (hH_ad t).stronglyMeasurable
  have hpred : IsStronglyPredictable ℱ H := hsa.isStronglyPredictable_of_continuous hH_cont
  refine ⟨hpred, .of_forall fun ω S ↦ ?_⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 S)
    (hH_cont ω).continuousOn
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 S)) :=
    ⟨by simp [nnvolume_Ioc]⟩
  refine MemLp.of_bound (((hpred.mono ℱ.predictable_le_prod).measurable.comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable) C
    ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_)
  simpa only [Real.norm_eq_abs] using hC u ⟨zero_le, hu.2⟩

/-- Fubini identity expressing `(timeMeasure s).prod P` integrals as `ℝ`-interval integrals. -/
theorem integral_timeMeasure_prod_eq_intervalIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : ℝ≥0) {f : ℝ≥0 → Ω → ℝ}
    (hf : Integrable (Function.uncurry f) ((timeMeasure s).prod P)) :
    ∫ p, f p.1 p.2 ∂((timeMeasure s).prod P) =
      ∫ r in (0 : ℝ)..(s : ℝ), (∫ ω, f r.toNNReal ω ∂P) := by
  have heq : ∫ p, f p.1 p.2 ∂((timeMeasure s).prod P) =
      ∫ u, (∫ ω, f u ω ∂P) ∂(timeMeasure s) := integral_prod (Function.uncurry f) hf
  rw [heq, timeMeasure_eq_nnvolume_restrict, ← intervalIntegral_toNNReal_eq_setIntegral_Ioc]

end IntegralHelpers

end ProbabilityTheory
