module

public import PaperLib.Analysis.Approximation.SparseReLUNetwork.Basic
public import PaperLib.Analysis.Holder.CompositeHolder
public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.StochasticDifferentialEquation.FiniteHorizonLipschitz.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticDifferentialEquation.FiniteHorizonLipschitz.Moments
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Discrete-Time Neural Drift Empirical Risk, Attainment, and Transfer Inequalities

This module develops the discrete-time nonparametric drift estimation risk and empirical risk
optimization infrastructure for sparse deep ReLU neural networks on multidimensional Itô
diffusions, building on `PaperLib.Analysis.Holder.CompositeHolder`,
`PaperLib.Analysis.Approximation.SparseReLUNetwork.Basic`, and
`PaperLib.Probability.StochasticDifferentialEquation.FiniteHorizonLipschitz.Defs`:

1. **Discrete observation grids, target increments, and empirical least-squares risk**:
   `ProbabilityTheory.uniformGridStep`, `ProbabilityTheory.uniformGridTime`,
   `ProbabilityTheory.driftTargetIncrement`, `ProbabilityTheory.driftEmpiricalLoss`,
   `ProbabilityTheory.driftEmpiricalLossParam`, `ProbabilityTheory.infDriftEmpiricalLoss`,
   `ProbabilityTheory.driftOptGapCoord`, and `ProbabilityTheory.driftOptGap`, together with
   Weierstrass empirical-risk attainment (`exists_minimizer_driftEmpiricalLoss`), Borel
   measurability (`measurable_infDriftEmpiricalLoss`), and Bochner $L^1$ integrability on
   globally Lipschitz Itô SDEs (`integrable_driftEmpiricalLossParam_of_solvesMultidimItoSDE`,
   `integrable_infDriftEmpiricalLoss_of_solvesMultidimItoSDE`).
2. **Discrete-time $L^2$ drift estimation error and transfer estimates**:
   `ProbabilityTheory.neuralDriftEstimator`, `ProbabilityTheory.discreteDriftError`,
   `ProbabilityTheory.discreteDriftErrorOn`, `ProbabilityTheory.coordDriftError`,
   `ProbabilityTheory.coordDriftErrorOn`, coordinatewise sum decompositions, uniform boundedness
   and integrability (`integrable_and_discreteDriftErrorOn_neuralDriftEstimator_le`), Hölder
   bounded-error change-of-measure moment bounds (`integral_mul_le_rpow_of_bounded`), and
   composite-Hölder minimax rate scaling inequalities (`mul_compositeHolderRate_mono`,
   `compositeHolderRate_antitone`, `compositeHolderRate_le_mul_of_le_mul`,
   `rpow_compositeHolderRate_mul_log_le`, `log_le_mul_log_of_le_mul`).

## Main declarations

* `ProbabilityTheory.uniformGridStep`, `ProbabilityTheory.uniformGridTime`,
  `ProbabilityTheory.driftTargetIncrement`, `ProbabilityTheory.driftEmpiricalLoss`,
  `ProbabilityTheory.driftEmpiricalLossParam`, `ProbabilityTheory.infDriftEmpiricalLoss`,
  `ProbabilityTheory.driftOptGapCoord`, `ProbabilityTheory.driftOptGap`.
* `ProbabilityTheory.continuous_driftEmpiricalLossParam`,
  `ProbabilityTheory.exists_minimizer_driftEmpiricalLoss`,
  `ProbabilityTheory.infDriftEmpiricalLoss_eq_sInf_class`,
  `ProbabilityTheory.measurable_infDriftEmpiricalLoss`,
  `ProbabilityTheory.integrable_driftEmpiricalLossParam_of_solvesMultidimItoSDE`,
  `ProbabilityTheory.integrable_infDriftEmpiricalLoss_of_solvesMultidimItoSDE`.
* `ProbabilityTheory.neuralDriftEstimator`, `ProbabilityTheory.discreteDriftError`,
  `ProbabilityTheory.discreteDriftErrorOn`, `ProbabilityTheory.coordDriftError`,
  `ProbabilityTheory.coordDriftErrorOn`,
  `ProbabilityTheory.discreteDriftError_eq_discreteDriftErrorOn`,
  `ProbabilityTheory.discreteDriftErrorOn_eq_sum_coordDriftErrorOn`,
  `ProbabilityTheory.integrable_and_discreteDriftErrorOn_neuralDriftEstimator_le`,
  `ProbabilityTheory.integral_mul_le_rpow_of_bounded`,
  `ProbabilityTheory.mul_compositeHolderRate_mono`,
  `ProbabilityTheory.compositeHolderRate_antitone`,
  `ProbabilityTheory.compositeHolderRate_le_mul_of_le_mul`,
  `ProbabilityTheory.rpow_compositeHolderRate_mul_log_le`,
  `ProbabilityTheory.log_le_mul_log_of_le_mul`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset SparseReLUNetwork CompositeHolder TauCeti
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 1. Discrete Observation Grids, Target Increments, and Empirical Drift Risk -/

section DiscreteGridAndLoss

/-- Uniform time-discretization step $\Delta = T / M$ on $[0, T]$ (`0` if `M = 0`). -/
def uniformGridStep (T : ℝ≥0) (M : ℕ) : ℝ := (T : ℝ) / (M : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.uniformGridStep`. -/
theorem uniformGridStep_def (T : ℝ≥0) (M : ℕ) :
    uniformGridStep T M = (T : ℝ) / (M : ℝ) := by rfl

@[simp, grind =] theorem uniformGridStep_apply (T : ℝ≥0) (M : ℕ) :
    uniformGridStep T M = (T : ℝ) / (M : ℝ) := by rfl

/-- Nonnegativity of `uniformGridStep T M`. -/
theorem uniformGridStep_nonneg (T : ℝ≥0) (M : ℕ) : 0 ≤ uniformGridStep T M := by
  rw [uniformGridStep_def]; exact div_nonneg T.coe_nonneg (Nat.cast_nonneg M)

/-- Strict positivity of `uniformGridStep T M` when `0 < T` and `1 ≤ M`. -/
theorem uniformGridStep_pos {T : ℝ≥0} (hT : 0 < T) {M : ℕ} (hM : 1 ≤ M) :
    0 < uniformGridStep T M := by
  rw [uniformGridStep_def]
  exact div_pos (NNReal.coe_pos.mpr hT) (Nat.cast_pos.mpr (zero_lt_one.trans_le hM))

/-- Uniform grid time $t_m = m T / M \in \mathbb{R}_{\ge 0}$. -/
def uniformGridTime (T : ℝ≥0) (M m : ℕ) : ℝ≥0 := (m : ℝ≥0) * T / (M : ℝ≥0)

/-- Definitional unfolding of `ProbabilityTheory.uniformGridTime`. -/
theorem uniformGridTime_def (T : ℝ≥0) (M m : ℕ) :
    uniformGridTime T M m = (m : ℝ≥0) * T / (M : ℝ≥0) := by rfl

@[simp, grind =] theorem uniformGridTime_apply (T : ℝ≥0) (M m : ℕ) :
    uniformGridTime T M m = (m : ℝ≥0) * T / (M : ℝ≥0) := by rfl

theorem uniformGridTime_zero (T : ℝ≥0) (M : ℕ) : uniformGridTime T M 0 = 0 := by
  simp [uniformGridTime]

/-- At the terminal index `M ≥ 1`, `uniformGridTime T M M = T`. -/
theorem uniformGridTime_self (T : ℝ≥0) {M : ℕ} (hM : 1 ≤ M) :
    uniformGridTime T M M = T := by
  rw [uniformGridTime_apply, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]

/-- Every grid time `uniformGridTime T M m` with `m ≤ M` is bounded above by `T`. -/
theorem uniformGridTime_le (T : ℝ≥0) {M m : ℕ} (hm : m ≤ M) :
    uniformGridTime T M m ≤ T := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp [Nat.le_zero.mp hm]
  · rw [uniformGridTime_apply, div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)), mul_comm T]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) zero_le

/-- Monotonicity of `m ↦ uniformGridTime T M m`. -/
theorem monotone_uniformGridTime (T : ℝ≥0) (M : ℕ) : Monotone (uniformGridTime T M) := by
  intro m₁ m₂ hm
  rw [uniformGridTime_apply, uniformGridTime_apply]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) zero_le) zero_le

/-- Consecutive grid times are separated by `uniformGridStep T M` when `1 ≤ M`. -/
theorem coe_uniformGridTime_succ_sub (T : ℝ≥0) {M : ℕ} (hM : 1 ≤ M) (m : ℕ) :
    (uniformGridTime T M (m + 1) : ℝ) - (uniformGridTime T M m : ℝ) = uniformGridStep T M := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [uniformGridTime_apply, uniformGridStep_apply, NNReal.coe_div, NNReal.coe_mul,
    NNReal.coe_natCast, Nat.cast_add, Nat.cast_one]
  field_simp [hM0]; push_cast; ring

/-- Discrete-time increment target $Y_{t_m}^{(i)} = (X_{t_{m+1}}^i - X_{t_m}^i) / \Delta$. -/
def driftTargetIncrement {d : ℕ} (T : ℝ≥0) (M : ℕ) (x : ℝ≥0 → Euc(d)) (i : Fin d) (m : ℕ) : ℝ :=
  ((x (uniformGridTime T M (m + 1))).ofLp i - (x (uniformGridTime T M m)).ofLp i) /
    uniformGridStep T M

/-- Definitional unfolding of `ProbabilityTheory.driftTargetIncrement`. -/
theorem driftTargetIncrement_def {d : ℕ} (T : ℝ≥0) (M : ℕ) (x : ℝ≥0 → Euc(d))
    (i : Fin d) (m : ℕ) :
    driftTargetIncrement T M x i m =
      ((x (uniformGridTime T M (m + 1))).ofLp i - (x (uniformGridTime T M m)).ofLp i) /
        uniformGridStep T M := by rfl

@[simp, grind =] theorem driftTargetIncrement_apply {d : ℕ} (T : ℝ≥0) (M : ℕ)
    (x : ℝ≥0 → Euc(d)) (i : Fin d) (m : ℕ) :
    driftTargetIncrement T M x i m =
      ((x (uniformGridTime T M (m + 1))).ofLp i - (x (uniformGridTime T M m)).ofLp i) /
        uniformGridStep T M := by rfl

/-- Empirical least-squares drift loss $\mathcal{Q}_{\mathcal{D}}^i(f) =
\frac{1}{n M} \sum_{r=0}^{n-1} \sum_{m=0}^{M-1} (Y_{t_m}^{(r), i} - f(X_{t_m}^{(r)}))^2$. -/
def driftEmpiricalLoss {d : ℕ} (T : ℝ≥0) (M n : ℕ) (x : Fin n → ℝ≥0 → Euc(d))
    (i : Fin d) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ((n : ℝ) * (M : ℝ))⁻¹ * ∑ r : Fin n, ∑ m ∈ Finset.range M,
    (driftTargetIncrement T M (x r) i m - f ((x r (uniformGridTime T M m)).ofLp)) ^ 2

/-- Definitional unfolding of `ProbabilityTheory.driftEmpiricalLoss`. -/
theorem driftEmpiricalLoss_def {d : ℕ} (T : ℝ≥0) (M n : ℕ) (x : Fin n → ℝ≥0 → Euc(d))
    (i : Fin d) (f : (Fin d → ℝ) → ℝ) :
    driftEmpiricalLoss T M n x i f = ((n : ℝ) * (M : ℝ))⁻¹ * ∑ r : Fin n, ∑ m ∈ Finset.range M,
      (driftTargetIncrement T M (x r) i m - f ((x r (uniformGridTime T M m)).ofLp)) ^ 2 := by rfl

@[simp, grind =] theorem driftEmpiricalLoss_apply {d : ℕ} (T : ℝ≥0) (M n : ℕ)
    (x : Fin n → ℝ≥0 → Euc(d)) (i : Fin d) (f : (Fin d → ℝ) → ℝ) :
    driftEmpiricalLoss T M n x i f = ((n : ℝ) * (M : ℝ))⁻¹ * ∑ r : Fin n, ∑ m ∈ Finset.range M,
      (driftTargetIncrement T M (x r) i m - f ((x r (uniformGridTime T M m)).ofLp)) ^ 2 := by rfl

/-- Nonnegativity of `driftEmpiricalLoss`. -/
theorem driftEmpiricalLoss_nonneg {d : ℕ} (T : ℝ≥0) (M n : ℕ) (x : Fin n → ℝ≥0 → Euc(d))
    (i : Fin d) (f : (Fin d → ℝ) → ℝ) : 0 ≤ driftEmpiricalLoss T M n x i f := by
  rw [driftEmpiricalLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg M)))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Congruence of `driftEmpiricalLoss` for functions agreeing at all observed grid states. -/
theorem driftEmpiricalLoss_congr {d : ℕ} (T : ℝ≥0) (M n : ℕ) (x : Fin n → ℝ≥0 → Euc(d))
    (i : Fin d) {f g : (Fin d → ℝ) → ℝ}
    (hfg : ∀ (r : Fin n) (m : ℕ), m < M →
      f ((x r (uniformGridTime T M m)).ofLp) = g ((x r (uniformGridTime T M m)).ofLp)) :
    driftEmpiricalLoss T M n x i f = driftEmpiricalLoss T M n x i g := by
  rw [driftEmpiricalLoss_def, driftEmpiricalLoss_def]; congr 1
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun m hm ↦
    by rw [hfg r m (Finset.mem_range.mp hm)]

/-- Empirical drift loss evaluated at the $\mathcal{K}$-truncated ReLU network realization
corresponding to `θ : ReLUNetworkParams L p`. -/
def driftEmpiricalLossParam {d L : ℕ} {p : Fin (L + 2) → ℕ} (T : ℝ≥0) (M n : ℕ)
    (x : Fin n → ℝ≥0 → Euc(d)) (i : Fin d) (𝒦 : Set (Fin d → ℝ)) (hp0 : p 0 = d)
    (hpL : p (Fin.last (L + 1)) = 1) (θ : ReLUNetworkParams L p) : ℝ :=
  driftEmpiricalLoss T M n x i
    (Set.indicator 𝒦 (fun z : Fin d → ℝ ↦ θ.evalNet (z ∘ Fin.cast hp0) ⟨0, by omega⟩))

/-- Definitional unfolding of `ProbabilityTheory.driftEmpiricalLossParam`. -/
theorem driftEmpiricalLossParam_def {d L : ℕ} {p : Fin (L + 2) → ℕ} (T : ℝ≥0) (M n : ℕ)
    (x : Fin n → ℝ≥0 → Euc(d)) (i : Fin d) (𝒦 : Set (Fin d → ℝ)) (hp0 : p 0 = d)
    (hpL : p (Fin.last (L + 1)) = 1) (θ : ReLUNetworkParams L p) :
    driftEmpiricalLossParam T M n x i 𝒦 hp0 hpL θ = driftEmpiricalLoss T M n x i
      (Set.indicator 𝒦 (fun z : Fin d → ℝ ↦ θ.evalNet (z ∘ Fin.cast hp0) ⟨0, by omega⟩)) := by rfl

@[simp, grind =] theorem driftEmpiricalLossParam_apply {d L : ℕ} {p : Fin (L + 2) → ℕ}
    (T : ℝ≥0) (M n : ℕ) (x : Fin n → ℝ≥0 → Euc(d)) (i : Fin d) (𝒦 : Set (Fin d → ℝ))
    (hp0 : p 0 = d) (hpL : p (Fin.last (L + 1)) = 1) (θ : ReLUNetworkParams L p) :
    driftEmpiricalLossParam T M n x i 𝒦 hp0 hpL θ = driftEmpiricalLoss T M n x i
      (Set.indicator 𝒦 (fun z : Fin d → ℝ ↦ θ.evalNet (z ∘ Fin.cast hp0) ⟨0, by omega⟩)) := by rfl

/-- Nonnegativity of `driftEmpiricalLossParam`. -/
theorem driftEmpiricalLossParam_nonneg {d L : ℕ} {p : Fin (L + 2) → ℕ} (T : ℝ≥0) (M n : ℕ)
    (x : Fin n → ℝ≥0 → Euc(d)) (i : Fin d) (𝒦 : Set (Fin d → ℝ)) (hp0 : p 0 = d)
    (hpL : p (Fin.last (L + 1)) = 1) (θ : ReLUNetworkParams L p) :
    0 ≤ driftEmpiricalLossParam T M n x i 𝒦 hp0 hpL θ := by
  rw [driftEmpiricalLossParam_def]; exact driftEmpiricalLoss_nonneg _ _ _ _ _ _

/-- Continuity of `θ ↦ driftEmpiricalLossParam T M n x i 𝒦 hp0 hpL θ` on
`ReLUNetworkParams L p`. -/
theorem continuous_driftEmpiricalLossParam {d L : ℕ} {p : Fin (L + 2) → ℕ}
    (T : ℝ≥0) (M n : ℕ) (x : Fin n → ℝ≥0 → Euc(d)) (i : Fin d)
    (𝒦 : Set (Fin d → ℝ)) (hp0 : p 0 = d) (hpL : p (Fin.last (L + 1)) = 1) :
    Continuous (driftEmpiricalLossParam T M n x i 𝒦 hp0 hpL) := by
  classical
  have hterm (r : Fin n) (m : ℕ) :
      Continuous (fun θ : ReLUNetworkParams L p ↦
        (driftTargetIncrement T M (x r) i m -
          Set.indicator 𝒦 (fun z : Fin d → ℝ ↦ θ.evalNet (z ∘ Fin.cast hp0) ⟨0, by omega⟩)
            ((x r (uniformGridTime T M m)).ofLp)) ^ 2) := by
    by_cases hmem : (x r (uniformGridTime T M m)).ofLp ∈ 𝒦
    · simp only [Set.indicator_of_mem hmem]
      have hev : Continuous (fun θ : ReLUNetworkParams L p ↦
          θ.evalNet ((x r (uniformGridTime T M m)).ofLp ∘ Fin.cast hp0) ⟨0, by omega⟩) :=
        (continuous_apply (⟨0, by omega⟩ : Fin (p (Fin.last (L + 1))))).comp
          (ReLUNetworkParams.continuous_evalNet_param _)
      exact (continuous_const.sub hev).pow 2
    · simp only [Set.indicator_of_notMem hmem, sub_zero]
      exact continuous_const
  unfold driftEmpiricalLossParam driftEmpiricalLoss
  fun_prop

/-- Infimal empirical drift loss over the sparse bounded ReLU class `sparseReLUParams L p s F`. -/
def infDriftEmpiricalLoss {d L : ℕ} {p : Fin (L + 2) → ℕ}
    (T : ℝ≥0) (M n : ℕ) (x : Fin n → ℝ≥0 → Euc(d)) (i : Fin d)
    (s : ℕ) (F : ℝ) (𝒦 : Set (Fin d → ℝ)) (hp0 : p 0 = d)
    (hpL : p (Fin.last (L + 1)) = 1) : ℝ :=
  ⨅ θ : sparseReLUParams L p s F, driftEmpiricalLossParam T M n x i 𝒦 hp0 hpL θ.1

/-- Definitional unfolding of `ProbabilityTheory.infDriftEmpiricalLoss`. -/
theorem infDriftEmpiricalLoss_def {d L : ℕ} {p : Fin (L + 2) → ℕ}
    (T : ℝ≥0) (M n : ℕ) (x : Fin n → ℝ≥0 → Euc(d)) (i : Fin d)
    (s : ℕ) (F : ℝ) (𝒦 : Set (Fin d → ℝ)) (hp0 : p 0 = d)
    (hpL : p (Fin.last (L + 1)) = 1) :
    infDriftEmpiricalLoss T M n x i s F 𝒦 hp0 hpL =
      ⨅ θ : sparseReLUParams L p s F, driftEmpiricalLossParam T M n x i 𝒦 hp0 hpL θ.1 := by rfl

/-- Nonnegativity of `infDriftEmpiricalLoss` whenever `0 ≤ F`. -/
theorem infDriftEmpiricalLoss_nonneg {d L : ℕ} {p : Fin (L + 2) → ℕ}
    (T : ℝ≥0) (M n : ℕ) (x : Fin n → ℝ≥0 → Euc(d)) (i : Fin d)
    (s : ℕ) {F : ℝ} (hF : 0 ≤ F) (𝒦 : Set (Fin d → ℝ))
    (hp0 : p 0 = d) (hpL : p (Fin.last (L + 1)) = 1) :
    0 ≤ infDriftEmpiricalLoss T M n x i s F 𝒦 hp0 hpL := by
  have : Nonempty (sparseReLUParams L p s F) := ⟨⟨0, zero_mem_sparseReLUParams hF⟩⟩
  rw [infDriftEmpiricalLoss_def]
  exact Real.iInf_nonneg fun θ ↦ driftEmpiricalLossParam_nonneg T M n x i 𝒦 hp0 hpL θ.1

/-- Lower bound `infDriftEmpiricalLoss ≤ driftEmpiricalLossParam θ` for every admissible `θ`. -/
theorem infDriftEmpiricalLoss_le {d L : ℕ} {p : Fin (L + 2) → ℕ}
    (T : ℝ≥0) (M n : ℕ) (x : Fin n → ℝ≥0 → Euc(d)) (i : Fin d)
    (s : ℕ) (F : ℝ) (𝒦 : Set (Fin d → ℝ)) (hp0 : p 0 = d) (hpL : p (Fin.last (L + 1)) = 1)
    {θ : ReLUNetworkParams L p} (hθ : θ ∈ sparseReLUParams L p s F) :
    infDriftEmpiricalLoss T M n x i s F 𝒦 hp0 hpL ≤
      driftEmpiricalLossParam T M n x i 𝒦 hp0 hpL θ := by
  have hbdd : BddBelow (Set.range fun θ' : sparseReLUParams L p s F ↦
      driftEmpiricalLossParam T M n x i 𝒦 hp0 hpL θ'.1) :=
    ⟨0, by rintro _ ⟨θ', rfl⟩; exact driftEmpiricalLossParam_nonneg T M n x i 𝒦 hp0 hpL θ'.1⟩
  rw [infDriftEmpiricalLoss_def]
  exact ciInf_le hbdd ⟨θ, hθ⟩

/-- **Weierstrass attainment of the empirical drift ERM**: whenever `0 ≤ F`,
`driftEmpiricalLossParam` attains its infimum on `sparseReLUParams L p s F`. -/
theorem exists_minimizer_driftEmpiricalLoss {d L : ℕ} {p : Fin (L + 2) → ℕ}
    (T : ℝ≥0) (M n : ℕ) (x : Fin n → ℝ≥0 → Euc(d)) (i : Fin d)
    (s : ℕ) {F : ℝ} (hF : 0 ≤ F) (𝒦 : Set (Fin d → ℝ))
    (hp0 : p 0 = d) (hpL : p (Fin.last (L + 1)) = 1) :
    ∃ θ₀ ∈ sparseReLUParams L p s F,
      driftEmpiricalLossParam T M n x i 𝒦 hp0 hpL θ₀ =
        infDriftEmpiricalLoss T M n x i s F 𝒦 hp0 hpL ∧
      ∀ θ ∈ sparseReLUParams L p s F,
        driftEmpiricalLossParam T M n x i 𝒦 hp0 hpL θ₀ ≤
          driftEmpiricalLossParam T M n x i 𝒦 hp0 hpL θ := by
  obtain ⟨θ₀, hθ₀, hmin⟩ := exists_minimizer_on_sparseReLUParams hF
    (continuous_driftEmpiricalLossParam T M n x i 𝒦 hp0 hpL).continuousOn
  have heq : driftEmpiricalLossParam T M n x i 𝒦 hp0 hpL θ₀ =
      infDriftEmpiricalLoss T M n x i s F 𝒦 hp0 hpL := by
    refine le_antisymm ?_ (infDriftEmpiricalLoss_le T M n x i s F 𝒦 hp0 hpL hθ₀)
    have : Nonempty (sparseReLUParams L p s F) := ⟨⟨θ₀, hθ₀⟩⟩
    rw [infDriftEmpiricalLoss_def]
    exact le_ciInf fun θ ↦ hmin θ.1 θ.2
  exact ⟨θ₀, hθ₀, heq, hmin⟩

/-- `infDriftEmpiricalLoss` coincides with the infimum of `driftEmpiricalLoss` over the
pulled-back scalar class `sparseReLUScalarClass`. -/
theorem infDriftEmpiricalLoss_eq_sInf_class {d L : ℕ} {p : Fin (L + 2) → ℕ}
    (T : ℝ≥0) (M n : ℕ) (x : Fin n → ℝ≥0 → Euc(d)) (i : Fin d)
    (s : ℕ) (F : ℝ) (𝒦 : Set (Fin d → ℝ)) (hpL : p (Fin.last (L + 1)) = 1)
    (hp0 : p 0 = d) :
    infDriftEmpiricalLoss T M n x i s F 𝒦 hp0 hpL =
      sInf (driftEmpiricalLoss T M n x i ''
        {f : (Fin d → ℝ) → ℝ | ∃ g ∈ sparseReLUScalarClass L p hpL s F
            ((fun y : Fin (p 0) → ℝ ↦ y ∘ Fin.cast hp0.symm) ⁻¹' 𝒦),
          ∀ z : Fin d → ℝ, f z = g (z ∘ Fin.cast hp0)}) := by
  rw [infDriftEmpiricalLoss_def, iInf]
  congr 1; ext v
  have hcast (z : Fin d → ℝ) : ((z ∘ Fin.cast hp0) ∘ Fin.cast hp0.symm) = z := by ext k; simp
  constructor
  · rintro ⟨θ, rfl⟩
    refine ⟨Set.indicator 𝒦 (fun z ↦ θ.1.evalNet (z ∘ Fin.cast hp0) ⟨0, by omega⟩),
      ⟨Set.indicator ((fun y : Fin (p 0) → ℝ ↦ y ∘ Fin.cast hp0.symm) ⁻¹' 𝒦)
          (fun y ↦ θ.1.evalNet y ⟨0, by omega⟩), ⟨θ.1, θ.2, rfl⟩, fun z ↦ ?_⟩, ?_⟩
    · by_cases hz : z ∈ 𝒦 <;> simp [Set.mem_preimage, hcast z, hz]
    · dsimp only; rw [driftEmpiricalLossParam_def]
  · rintro ⟨f, ⟨g, ⟨θ, hθ, rfl⟩, hfg⟩, rfl⟩
    refine ⟨⟨θ, hθ⟩, ?_⟩
    dsimp only; rw [driftEmpiricalLossParam_apply]
    refine driftEmpiricalLoss_congr T M n x i fun r m _ ↦ ?_
    rw [hfg]
    by_cases hz : (x r (uniformGridTime T M m)).ofLp ∈ 𝒦
    · rw [Set.indicator_of_mem (Set.mem_preimage.mpr (by simpa [hcast _] using hz)),
        Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem (mt Set.mem_preimage.mp (by simpa [hcast _] using hz)),
        Set.indicator_of_notMem hz]

/-- **Borel measurability of the infimal empirical drift loss** for measurable training
trajectories and measurable domain `𝒦`. -/
theorem measurable_infDriftEmpiricalLoss {d L : ℕ} {p : Fin (L + 2) → ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (T : ℝ≥0) (M n : ℕ) (X : Fin n → ℝ≥0 → Ω → Euc(d))
    (hX : ∀ (r : Fin n) (m : ℕ), m ≤ M → Measurable (X r (uniformGridTime T M m)))
    (i : Fin d) (s : ℕ) (F : ℝ) {𝒦 : Set (Fin d → ℝ)} (h𝒦 : MeasurableSet 𝒦)
    (hp0 : p 0 = d) (hpL : p (Fin.last (L + 1)) = 1) :
    Measurable fun ω ↦ infDriftEmpiricalLoss T M n (fun r t ↦ X r t ω) i s F 𝒦 hp0 hpL := by
  simp_rw [infDriftEmpiricalLoss_def]
  refine measurable_iInf_sparseReLUParams L p s F _ (fun θ _ ↦ ?_) (fun ω ↦ ?_)
  · simp_rw [driftEmpiricalLossParam_def, driftEmpiricalLoss_def]
    have hinc (r : Fin n) (m : ℕ) (hm : m < M) :
        Measurable fun ω ↦ driftTargetIncrement T M (fun t ↦ X r t ω) i m := by
      simp_rw [driftTargetIncrement_def]
      have h0 : Measurable fun ω ↦ (X r (uniformGridTime T M m) ω).ofLp i :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hX r m hm.le)
      have h1 : Measurable fun ω ↦ (X r (uniformGridTime T M (m + 1)) ω).ofLp i :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hX r (m + 1) hm)
      exact (h1.sub h0).div_const _
    have hev (r : Fin n) (m : ℕ) (hm : m < M) :
        Measurable fun ω ↦
          Set.indicator 𝒦 (fun z : Fin d → ℝ ↦ θ.evalNet (z ∘ Fin.cast hp0) ⟨0, by omega⟩)
            ((X r (uniformGridTime T M m) ω).ofLp) := by
      have hXof : Measurable fun ω ↦ (X r (uniformGridTime T M m) ω).ofLp :=
        measurable_pi_iff.mpr fun j ↦
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp (hX r m hm.le)
      have hcomp : Measurable fun z : Fin d → ℝ ↦ θ.evalNet (z ∘ Fin.cast hp0) ⟨0, by omega⟩ :=
        (continuous_apply (⟨0, by omega⟩ : Fin (p (Fin.last (L + 1))))).measurable.comp
          ((ReLUNetworkParams.measurable_evalNet θ).comp
            (continuous_pi fun j ↦ continuous_apply (Fin.cast hp0 j)).measurable)
      exact (hcomp.indicator h𝒦).comp hXof
    refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun r _ ↦
      Finset.measurable_sum (Finset.range M) fun m hm ↦ ?_) _
    exact ((hinc r m (Finset.mem_range.mp hm)).sub
      (hev r m (Finset.mem_range.mp hm))).pow_const 2
  · exact (continuous_driftEmpiricalLossParam T M n (fun r t ↦ X r t ω) i 𝒦 hp0 hpL).continuousOn

/-- Expected optimization excess risk $\Psi^{\mathcal{F}, i}(\widehat{\theta}_i)$ on coordinate
`i`. -/
def driftOptGapCoord {d L : ℕ} {p : Fin (L + 2) → ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : ℝ≥0) (M n : ℕ) (X : Fin n → ℝ≥0 → Ω → Euc(d)) (i : Fin d)
    (s : ℕ) (F : ℝ) (𝒦 : Set (Fin d → ℝ)) (hp0 : p 0 = d) (hpL : p (Fin.last (L + 1)) = 1)
    (θhat : Ω → ReLUNetworkParams L p) : ℝ :=
  ∫ ω, (driftEmpiricalLossParam T M n (fun r t ↦ X r t ω) i 𝒦 hp0 hpL (θhat ω) -
    infDriftEmpiricalLoss T M n (fun r t ↦ X r t ω) i s F 𝒦 hp0 hpL) ∂P

/-- Definitional unfolding of `ProbabilityTheory.driftOptGapCoord`. -/
theorem driftOptGapCoord_def {d L : ℕ} {p : Fin (L + 2) → ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : ℝ≥0) (M n : ℕ) (X : Fin n → ℝ≥0 → Ω → Euc(d)) (i : Fin d)
    (s : ℕ) (F : ℝ) (𝒦 : Set (Fin d → ℝ)) (hp0 : p 0 = d) (hpL : p (Fin.last (L + 1)) = 1)
    (θhat : Ω → ReLUNetworkParams L p) :
    driftOptGapCoord P T M n X i s F 𝒦 hp0 hpL θhat =
      ∫ ω, (driftEmpiricalLossParam T M n (fun r t ↦ X r t ω) i 𝒦 hp0 hpL (θhat ω) -
        infDriftEmpiricalLoss T M n (fun r t ↦ X r t ω) i s F 𝒦 hp0 hpL) ∂P := by rfl

/-- Nonnegativity of `driftOptGapCoord` when `θhat ω ∈ sparseReLUParams L p s F` for all `ω`. -/
theorem driftOptGapCoord_nonneg {d L : ℕ} {p : Fin (L + 2) → ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : ℝ≥0) (M n : ℕ) (X : Fin n → ℝ≥0 → Ω → Euc(d)) (i : Fin d)
    (s : ℕ) (F : ℝ) (𝒦 : Set (Fin d → ℝ)) (hp0 : p 0 = d) (hpL : p (Fin.last (L + 1)) = 1)
    {θhat : Ω → ReLUNetworkParams L p} (hθ : ∀ ω, θhat ω ∈ sparseReLUParams L p s F) :
    0 ≤ driftOptGapCoord P T M n X i s F 𝒦 hp0 hpL θhat := by
  rw [driftOptGapCoord_def]
  exact integral_nonneg fun ω ↦ sub_nonneg.mpr
    (infDriftEmpiricalLoss_le T M n (fun r t ↦ X r t ω) i s F 𝒦 hp0 hpL (hθ ω))

/-- Maximum coordinatewise optimization excess risk $\Psi^{\mathcal{F}}(\widehat{\theta}) =
\max_{i \in \mathrm{Fin}\, d} \Psi^{\mathcal{F}, i}(\widehat{\theta}_i)$. -/
def driftOptGap {d L : ℕ} {p : Fin (L + 2) → ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : ℝ≥0) (M n : ℕ) (X : Fin n → ℝ≥0 → Ω → Euc(d))
    (s : ℕ) (F : ℝ) (𝒦 : Set (Fin d → ℝ)) (hp0 : p 0 = d) (hpL : p (Fin.last (L + 1)) = 1)
    (θhat : Ω → Fin d → ReLUNetworkParams L p) : ℝ :=
  ⨆ i : Fin d, driftOptGapCoord P T M n X i s F 𝒦 hp0 hpL (fun ω ↦ θhat ω i)

/-- Definitional unfolding of `ProbabilityTheory.driftOptGap`. -/
theorem driftOptGap_def {d L : ℕ} {p : Fin (L + 2) → ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : ℝ≥0) (M n : ℕ) (X : Fin n → ℝ≥0 → Ω → Euc(d))
    (s : ℕ) (F : ℝ) (𝒦 : Set (Fin d → ℝ)) (hp0 : p 0 = d) (hpL : p (Fin.last (L + 1)) = 1)
    (θhat : Ω → Fin d → ReLUNetworkParams L p) :
    driftOptGap P T M n X s F 𝒦 hp0 hpL θhat =
      ⨆ i : Fin d, driftOptGapCoord P T M n X i s F 𝒦 hp0 hpL (fun ω ↦ θhat ω i) := by rfl

/-- Every coordinate optimization gap is bounded by `driftOptGap`. -/
theorem driftOptGapCoord_le_driftOptGap {d L : ℕ} {p : Fin (L + 2) → ℕ}
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : ℝ≥0) (M n : ℕ) (X : Fin n → ℝ≥0 → Ω → Euc(d))
    (s : ℕ) (F : ℝ) (𝒦 : Set (Fin d → ℝ)) (hp0 : p 0 = d) (hpL : p (Fin.last (L + 1)) = 1)
    (θhat : Ω → Fin d → ReLUNetworkParams L p) (i : Fin d) :
    driftOptGapCoord P T M n X i s F 𝒦 hp0 hpL (fun ω ↦ θhat ω i) ≤
      driftOptGap P T M n X s F 𝒦 hp0 hpL θhat := by
  let g : Fin d → ℝ := fun j ↦ driftOptGapCoord P T M n X j s F 𝒦 hp0 hpL (fun ω ↦ θhat ω j)
  rw [driftOptGap_def]
  exact le_ciSup (Set.Finite.bddAbove (Set.finite_range g)) i

/-- Upper-bound characterization of `driftOptGap` when `1 ≤ d`. -/
theorem driftOptGap_le_iff {d L : ℕ} (hd : 1 ≤ d) {p : Fin (L + 2) → ℕ}
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : ℝ≥0) (M n : ℕ) (X : Fin n → ℝ≥0 → Ω → Euc(d))
    (s : ℕ) (F : ℝ) (𝒦 : Set (Fin d → ℝ)) (hp0 : p 0 = d) (hpL : p (Fin.last (L + 1)) = 1)
    (θhat : Ω → Fin d → ReLUNetworkParams L p) (C : ℝ) :
    driftOptGap P T M n X s F 𝒦 hp0 hpL θhat ≤ C ↔
      ∀ i : Fin d, driftOptGapCoord P T M n X i s F 𝒦 hp0 hpL (fun ω ↦ θhat ω i) ≤ C := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let g : Fin d → ℝ := fun j ↦ driftOptGapCoord P T M n X j s F 𝒦 hp0 hpL (fun ω ↦ θhat ω j)
  rw [driftOptGap_def]
  exact ciSup_le_iff (Set.Finite.bddAbove (Set.finite_range g))

private lemma memLp_two_driftTargetIncrement_of_solvesMultidimItoSDE
    {d m_B : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m_B → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ j : Fin m_B, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {X₀ : Ω → Euc(d)} {b : Euc(d) → Euc(d)}
    {σ : Euc(d) → Matrix (Fin d) (Fin m_B) ℝ} {X : ℝ≥0 → Ω → Euc(d)} {L_lip : ℝ}
    (hX : SolvesMultidimItoSDE hB T X₀ b σ X) (hcoeff : IsMultidimLipschitzCoeff b σ L_lip)
    (hX₀_meas : Measurable[ℱ 0] X₀) (hX₀_L2 : MemLp (fun ω ↦ ‖X₀ ω‖) 2 P)
    (M : ℕ) (i : Fin d) {m : ℕ} (hm : m < M) :
    MemLp (fun ω ↦ driftTargetIncrement T M (fun t ↦ X t ω) i m) 2 P := by
  have := hB.isProbabilityMeasure
  obtain ⟨_, _, hXL2, _, _⟩ :=
    memLp_and_integral_sq_le_of_solvesMultidimItoSDE hB hB_cont hX hcoeff hX₀_meas hX₀_L2
  have hmem (k : ℕ) (hk : k ≤ M) :
      MemLp (fun ω ↦ (X (uniformGridTime T M k) ω).ofLp i) 2 P := by
    have hkT : uniformGridTime T M k ≤ T := uniformGridTime_le T hk
    have hm_sm : StronglyMeasurable fun ω ↦ (X (uniformGridTime T M k) ω).ofLp i :=
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable
        (hX.stronglyAdapted (uniformGridTime T M k))).mono (ℱ.le _)
    exact (hXL2 (uniformGridTime T M k) hkT).1.mono hm_sm.aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _)]
        exact abs_ofLp_le_norm _ i)
  simp_rw [driftTargetIncrement_apply, div_eq_mul_inv]
  exact ((hmem (m + 1) hm).sub (hmem m hm.le)).mul_const _

private lemma measurable_evalNet_of_measurable_flatten {L : ℕ} {p : Fin (L + 2) → ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {θhat : Ω → ReLUNetworkParams L p}
    (hθ_meas : Measurable fun ω ↦ ReLUNetworkParams.flattenEquiv L p (θhat ω))
    {x : Ω → Fin (p 0) → ℝ} (hx : Measurable x) (k : Fin (p (Fin.last (L + 1)))) :
    Measurable fun ω ↦ (θhat ω).evalNet (x ω) k := by
  let inv := (ReLUNetworkParams.flattenIsometryEquiv L p).symm
  have hc : Continuous fun q : FlatParams L p × (Fin (p 0) → ℝ) ↦ (inv q.1).evalNet q.2 k :=
    (continuous_apply k).comp (ReLUNetworkParams.continuous_evalNet_uncurry.comp
      ((ReLUNetworkParams.flattenIsometryEquiv L p).symm.continuous.prodMap continuous_id))
  have heq : (fun ω ↦ (θhat ω).evalNet (x ω) k) =
      fun ω ↦ (inv (ReLUNetworkParams.flattenEquiv L p (θhat ω))).evalNet (x ω) k := by
    ext ω
    change (θhat ω).evalNet (x ω) k =
      ((ReLUNetworkParams.flattenIsometryEquiv L p).symm
        (ReLUNetworkParams.flattenIsometryEquiv L p (θhat ω))).evalNet (x ω) k
    rw [(ReLUNetworkParams.flattenIsometryEquiv L p).symm_apply_apply]
  rw [heq]; exact hc.measurable.comp (hθ_meas.prodMk hx)

/-- **Bochner integrability of `driftEmpiricalLossParam`** for any Borel-measurable bounded
parameter estimator `θhat` on globally Lipschitz Itô SDE training trajectories. -/
theorem integrable_driftEmpiricalLossParam_of_solvesMultidimItoSDE
    {d m_B L n : ℕ} {p : Fin (L + 2) → ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Fin n → Filtration ℝ≥0 mΩ} {B : Fin n → Fin m_B → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : ∀ r : Fin n, IsFilteredIndepPreBrownian (ℱ r) (B r) P)
    (hB_cont : ∀ r j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r j t ω))
    {T : ℝ≥0} {X₀ : Fin n → Ω → Euc(d)} {b : Euc(d) → Euc(d)}
    {σ : Euc(d) → Matrix (Fin d) (Fin m_B) ℝ} {X : Fin n → ℝ≥0 → Ω → Euc(d)} {L_lip : ℝ}
    (hX : ∀ r, SolvesMultidimItoSDE (hB r) T (X₀ r) b σ (X r))
    (hcoeff : IsMultidimLipschitzCoeff b σ L_lip) (hX₀_meas : ∀ r, Measurable[ℱ r 0] (X₀ r))
    (hX₀_L2 : ∀ r, MemLp (fun ω ↦ ‖X₀ r ω‖) 2 P)
    (M : ℕ) (i : Fin d) {s : ℕ} {F : ℝ} (hF : 0 ≤ F) {𝒦 : Set (Fin d → ℝ)}
    (h𝒦 : MeasurableSet 𝒦) (hp0 : p 0 = d) (hpL : p (Fin.last (L + 1)) = 1)
    {θhat : Ω → ReLUNetworkParams L p}
    (hθ_meas : Measurable fun ω ↦ ReLUNetworkParams.flattenEquiv L p (θhat ω))
    (hθ_mem : ∀ ω, θhat ω ∈ sparseReLUParams L p s F) :
    Integrable (fun ω ↦
      driftEmpiricalLossParam T M n (fun r t ↦ X r t ω) i 𝒦 hp0 hpL (θhat ω)) P := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [driftEmpiricalLossParam_apply]
  have := (hB ⟨0, hn⟩).isProbabilityMeasure
  have hterm (r : Fin n) (m : ℕ) (hm : m < M) :
      Integrable (fun ω ↦ (driftTargetIncrement T M (fun t ↦ X r t ω) i m -
        Set.indicator 𝒦
          (fun z : Fin d → ℝ ↦ (θhat ω).evalNet (z ∘ Fin.cast hp0) ⟨0, by omega⟩)
          ((X r (uniformGridTime T M m) ω).ofLp)) ^ 2) P := by
    have hY := memLp_two_driftTargetIncrement_of_solvesMultidimItoSDE (hB r) (hB_cont r)
      (hX r) hcoeff (hX₀_meas r) (hX₀_L2 r) M i hm
    have hX_meas : Measurable fun ω ↦ (X r (uniformGridTime T M m) ω).ofLp :=
      measurable_pi_iff.mpr fun j ↦
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp
          ((((hX r).stronglyAdapted (uniformGridTime T M m)).mono ((ℱ r).le _)).measurable)
    have heval := measurable_evalNet_of_measurable_flatten hθ_meas
      (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply (Fin.cast hp0 j)).comp hX_meas)
      ⟨0, by omega⟩
    have hind_meas : Measurable fun ω ↦
        Set.indicator 𝒦
          (fun z : Fin d → ℝ ↦ (θhat ω).evalNet (z ∘ Fin.cast hp0) ⟨0, by omega⟩)
          ((X r (uniformGridTime T M m) ω).ofLp) := by
      rw [show (fun ω ↦ Set.indicator 𝒦
          (fun z : Fin d → ℝ ↦ (θhat ω).evalNet (z ∘ Fin.cast hp0) ⟨0, by omega⟩)
          ((X r (uniformGridTime T M m) ω).ofLp)) =
          {ω | (X r (uniformGridTime T M m) ω).ofLp ∈ 𝒦}.indicator (fun ω ↦
            (θhat ω).evalNet ((X r (uniformGridTime T M m) ω).ofLp ∘ Fin.cast hp0)
              ⟨0, by omega⟩) by
        ext ω; by_cases hmem : (X r (uniformGridTime T M m) ω).ofLp ∈ 𝒦
        · have hmem' : ω ∈ {ω | (X r (uniformGridTime T M m) ω).ofLp ∈ 𝒦} := hmem
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
        · have hmem' : ω ∉ {ω | (X r (uniformGridTime T M m) ω).ofLp ∈ 𝒦} := hmem
          rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']]
      exact heval.indicator (h𝒦.preimage hX_meas)
    have hF_lp : MemLp (fun ω ↦
        Set.indicator 𝒦
          (fun z : Fin d → ℝ ↦ (θhat ω).evalNet (z ∘ Fin.cast hp0) ⟨0, by omega⟩)
          ((X r (uniformGridTime T M m) ω).ofLp)) 2 P :=
      MemLp.of_bound hind_meas.aestronglyMeasurable F (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        by_cases hmem : (X r (uniformGridTime T M m) ω).ofLp ∈ 𝒦
        · rw [Set.indicator_of_mem hmem, ← Real.norm_eq_abs]
          exact (norm_le_pi_norm ((θhat ω).evalNet _) ⟨0, by omega⟩).trans ((hθ_mem ω).2.2 _)
        · rw [Set.indicator_of_notMem hmem, abs_zero]; exact hF)
    exact (hY.sub hF_lp).integrable_sq
  simp only [driftEmpiricalLossParam_apply, driftEmpiricalLoss_apply]
  exact (integrable_finsetSum Finset.univ fun r _ ↦
    integrable_finsetSum (Finset.range M) fun m hm ↦
      hterm r m (Finset.mem_range.mp hm)).const_mul _

/-- **Bochner integrability of `infDriftEmpiricalLoss`** on globally Lipschitz Itô SDE training
trajectories whenever `0 ≤ F`. -/
theorem integrable_infDriftEmpiricalLoss_of_solvesMultidimItoSDE
    {d m_B L n : ℕ} {p : Fin (L + 2) → ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Fin n → Filtration ℝ≥0 mΩ} {B : Fin n → Fin m_B → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : ∀ r : Fin n, IsFilteredIndepPreBrownian (ℱ r) (B r) P)
    (hB_cont : ∀ r j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B r j t ω))
    {T : ℝ≥0} {X₀ : Fin n → Ω → Euc(d)} {b : Euc(d) → Euc(d)}
    {σ : Euc(d) → Matrix (Fin d) (Fin m_B) ℝ} {X : Fin n → ℝ≥0 → Ω → Euc(d)} {L_lip : ℝ}
    (hX : ∀ r, SolvesMultidimItoSDE (hB r) T (X₀ r) b σ (X r))
    (hcoeff : IsMultidimLipschitzCoeff b σ L_lip)
    (hX₀_meas : ∀ r, Measurable[ℱ r 0] (X₀ r))
    (hX₀_L2 : ∀ r, MemLp (fun ω ↦ ‖X₀ r ω‖) 2 P)
    (M : ℕ) (i : Fin d) (s : ℕ) {F : ℝ} (hF : 0 ≤ F) {𝒦 : Set (Fin d → ℝ)}
    (h𝒦 : MeasurableSet 𝒦) (hp0 : p 0 = d) (hpL : p (Fin.last (L + 1)) = 1) :
    Integrable (fun ω ↦ infDriftEmpiricalLoss T M n (fun r t ↦ X r t ω) i s F 𝒦 hp0 hpL) P := by
  have hX_meas : ∀ (r : Fin n) (m : ℕ), m ≤ M → Measurable (X r (uniformGridTime T M m)) :=
    fun r m _ ↦
      (((hX r).stronglyAdapted (uniformGridTime T M m)).mono ((ℱ r).le _)).measurable
  have hmeas := measurable_infDriftEmpiricalLoss T M n X hX_meas i s F h𝒦 hp0 hpL
  have hzero_int := integrable_driftEmpiricalLossParam_of_solvesMultidimItoSDE hB hB_cont hX
    hcoeff hX₀_meas hX₀_L2 M i (s := s) hF h𝒦 hp0 hpL (θhat := fun _ ↦ 0) measurable_const
    (fun _ ↦ zero_mem_sparseReLUParams hF)
  refine hzero_int.mono' hmeas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (infDriftEmpiricalLoss_nonneg _ _ _ _ _ _ hF _ _ _)]
  exact infDriftEmpiricalLoss_le T M n (fun r t ↦ X r t ω) i s F 𝒦 hp0 hpL
    (zero_mem_sparseReLUParams hF)

end DiscreteGridAndLoss

/-! ### 2. Neural Drift Estimators, Discrete-Time $L^2$ Errors, and Transfer Inequalities -/

section DriftEstimationError

/-- Vector-valued $\mathcal{K}$-truncated ReLU drift estimator constructed coordinatewise from a
family of scalar parameter tuples `θ : Fin d → ReLUNetworkParams L p`. -/
def neuralDriftEstimator {d L : ℕ} {p : Fin (L + 2) → ℕ}
    (hp0 : p 0 = d) (hpL : p (Fin.last (L + 1)) = 1) (𝒦 : Set (Fin d → ℝ))
    (θ : Fin d → ReLUNetworkParams L p) (x : Euc(d)) : Euc(d) :=
  WithLp.toLp 2 fun i : Fin d ↦ Set.indicator 𝒦
    (fun z : Fin d → ℝ ↦ (θ i).evalNet (z ∘ Fin.cast hp0) ⟨0, by omega⟩) x.ofLp

/-- Definitional unfolding of `ProbabilityTheory.neuralDriftEstimator`. -/
theorem neuralDriftEstimator_def {d L : ℕ} {p : Fin (L + 2) → ℕ}
    (hp0 : p 0 = d) (hpL : p (Fin.last (L + 1)) = 1) (𝒦 : Set (Fin d → ℝ))
    (θ : Fin d → ReLUNetworkParams L p) (x : Euc(d)) :
    neuralDriftEstimator hp0 hpL 𝒦 θ x =
      WithLp.toLp 2 fun i : Fin d ↦ Set.indicator 𝒦
        (fun z : Fin d → ℝ ↦ (θ i).evalNet (z ∘ Fin.cast hp0) ⟨0, by omega⟩) x.ofLp := by rfl

@[simp, grind =] theorem neuralDriftEstimator_apply {d L : ℕ} {p : Fin (L + 2) → ℕ}
    (hp0 : p 0 = d) (hpL : p (Fin.last (L + 1)) = 1) (𝒦 : Set (Fin d → ℝ))
    (θ : Fin d → ReLUNetworkParams L p) (x : Euc(d)) (i : Fin d) :
    (neuralDriftEstimator hp0 hpL 𝒦 θ x).ofLp i =
      Set.indicator 𝒦
        (fun z : Fin d → ℝ ↦ (θ i).evalNet (z ∘ Fin.cast hp0) ⟨0, by omega⟩) x.ofLp := by rfl

/-- Outside `𝒦`, `neuralDriftEstimator` vanishes identically. -/
theorem neuralDriftEstimator_of_notMem {d L : ℕ} {p : Fin (L + 2) → ℕ}
    (hp0 : p 0 = d) (hpL : p (Fin.last (L + 1)) = 1) {𝒦 : Set (Fin d → ℝ)}
    (θ : Fin d → ReLUNetworkParams L p) {x : Euc(d)} (hx : x.ofLp ∉ 𝒦) :
    neuralDriftEstimator hp0 hpL 𝒦 θ x = 0 := by
  ext i
  simp [neuralDriftEstimator_apply, hx]

/-- Uniform Euclidean norm bound `‖neuralDriftEstimator ... x‖ ≤ √d * F` when each coordinate
parameter belongs to `sparseReLUParams L p s F` (`0 ≤ F`). -/
theorem norm_neuralDriftEstimator_le {d L : ℕ} {p : Fin (L + 2) → ℕ}
    (hp0 : p 0 = d) (hpL : p (Fin.last (L + 1)) = 1) (𝒦 : Set (Fin d → ℝ))
    {s : ℕ} {F : ℝ} (hF : 0 ≤ F) {θ : Fin d → ReLUNetworkParams L p}
    (hθ : ∀ i, θ i ∈ sparseReLUParams L p s F) (x : Euc(d)) :
    ‖neuralDriftEstimator hp0 hpL 𝒦 θ x‖ ≤ Real.sqrt d * F := by
  have hsq : ‖neuralDriftEstimator hp0 hpL 𝒦 θ x‖ ^ 2 ≤ (Real.sqrt d * F) ^ 2 := by
    rw [euclideanSpace_norm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ((neuralDriftEstimator hp0 hpL 𝒦 θ x).ofLp i) ^ 2
        ≤ ∑ _i : Fin d, F ^ 2 := Finset.sum_le_sum fun i _ ↦ ?_
      _ = (d : ℝ) * F ^ 2 := by simp
    rw [neuralDriftEstimator_apply]
    by_cases hx : x.ofLp ∈ 𝒦
    · rw [Set.indicator_of_mem hx, ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm ((θ i).evalNet _) ⟨0, by omega⟩).trans ((hθ i).2.2 _)
    · rw [Set.indicator_of_notMem hx, zero_pow (by decide)]
      exact sq_nonneg F
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hF)

/-- Global discrete-time $L^2$ drift estimation error $\mathcal{E}(\widehat{b}, b)$. -/
def discreteDriftError {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ≥0) (M : ℕ) (X : ℝ≥0 → Ω → Euc(d))
    (bhat : Ω → Euc(d) → Euc(d)) (b : Euc(d) → Euc(d)) : ℝ :=
  ∫ ω, ((M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
    ‖bhat ω (X (uniformGridTime T M m) ω) - b (X (uniformGridTime T M m) ω)‖ ^ 2) ∂P

/-- Definitional unfolding of `ProbabilityTheory.discreteDriftError`. -/
theorem discreteDriftError_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ≥0) (M : ℕ) (X : ℝ≥0 → Ω → Euc(d))
    (bhat : Ω → Euc(d) → Euc(d)) (b : Euc(d) → Euc(d)) :
    discreteDriftError P T M X bhat b =
      ∫ ω, ((M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
        ‖bhat ω (X (uniformGridTime T M m) ω) - b (X (uniformGridTime T M m) ω)‖ ^ 2) ∂P := by
  rfl

/-- Nonnegativity of `discreteDriftError`. -/
theorem discreteDriftError_nonneg {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ≥0) (M : ℕ) (X : ℝ≥0 → Ω → Euc(d))
    (bhat : Ω → Euc(d) → Euc(d)) (b : Euc(d) → Euc(d)) :
    0 ≤ discreteDriftError P T M X bhat b := by
  rw [discreteDriftError_def]
  exact integral_nonneg fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- $\mathcal{K}$-localized discrete-time $L^2$ drift estimation error
$\mathcal{E}_{\mathcal{K}}(\widehat{b}, b)$. -/
def discreteDriftErrorOn {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ≥0) (M : ℕ) (X : ℝ≥0 → Ω → Euc(d)) (𝒦 : Set (Fin d → ℝ))
    (bhat : Ω → Euc(d) → Euc(d)) (b : Euc(d) → Euc(d)) : ℝ :=
  ∫ ω, ((M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
    𝒦.indicator
      (fun _ ↦ ‖bhat ω (X (uniformGridTime T M m) ω) - b (X (uniformGridTime T M m) ω)‖ ^ 2)
      ((X (uniformGridTime T M m) ω).ofLp)) ∂P

/-- Definitional unfolding of `ProbabilityTheory.discreteDriftErrorOn`. -/
theorem discreteDriftErrorOn_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ≥0) (M : ℕ) (X : ℝ≥0 → Ω → Euc(d)) (𝒦 : Set (Fin d → ℝ))
    (bhat : Ω → Euc(d) → Euc(d)) (b : Euc(d) → Euc(d)) :
    discreteDriftErrorOn P T M X 𝒦 bhat b =
      ∫ ω, ((M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
        𝒦.indicator
          (fun _ ↦ ‖bhat ω (X (uniformGridTime T M m) ω) - b (X (uniformGridTime T M m) ω)‖ ^ 2)
          ((X (uniformGridTime T M m) ω).ofLp)) ∂P := by rfl

/-- Nonnegativity of `discreteDriftErrorOn`. -/
theorem discreteDriftErrorOn_nonneg {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ≥0) (M : ℕ) (X : ℝ≥0 → Ω → Euc(d)) (𝒦 : Set (Fin d → ℝ))
    (bhat : Ω → Euc(d) → Euc(d)) (b : Euc(d) → Euc(d)) :
    0 ≤ discreteDriftErrorOn P T M X 𝒦 bhat b := by
  rw [discreteDriftErrorOn_def]
  exact integral_nonneg fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)

/-- Global discrete-time $L^2$ error on a single scalar coordinate `b_i : (Fin d → ℝ) → ℝ`. -/
def coordDriftError {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ≥0) (M : ℕ) (X : ℝ≥0 → Ω → Euc(d))
    (fhat : Ω → (Fin d → ℝ) → ℝ) (b_i : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ ω, ((M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
    (fhat ω ((X (uniformGridTime T M m) ω).ofLp) -
      b_i ((X (uniformGridTime T M m) ω).ofLp)) ^ 2) ∂P

/-- Definitional unfolding of `ProbabilityTheory.coordDriftError`. -/
theorem coordDriftError_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ≥0) (M : ℕ) (X : ℝ≥0 → Ω → Euc(d))
    (fhat : Ω → (Fin d → ℝ) → ℝ) (b_i : (Fin d → ℝ) → ℝ) :
    coordDriftError P T M X fhat b_i =
      ∫ ω, ((M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
        (fhat ω ((X (uniformGridTime T M m) ω).ofLp) -
          b_i ((X (uniformGridTime T M m) ω).ofLp)) ^ 2) ∂P := by rfl

/-- Nonnegativity of `coordDriftError`. -/
theorem coordDriftError_nonneg {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ≥0) (M : ℕ) (X : ℝ≥0 → Ω → Euc(d))
    (fhat : Ω → (Fin d → ℝ) → ℝ) (b_i : (Fin d → ℝ) → ℝ) :
    0 ≤ coordDriftError P T M X fhat b_i := by
  rw [coordDriftError_def]
  exact integral_nonneg fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- $\mathcal{K}$-localized discrete-time $L^2$ error on a single scalar coordinate. -/
def coordDriftErrorOn {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ≥0) (M : ℕ) (X : ℝ≥0 → Ω → Euc(d)) (𝒦 : Set (Fin d → ℝ))
    (fhat : Ω → (Fin d → ℝ) → ℝ) (b_i : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ ω, ((M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
    𝒦.indicator (fun z ↦ (fhat ω z - b_i z) ^ 2) ((X (uniformGridTime T M m) ω).ofLp)) ∂P

/-- Definitional unfolding of `ProbabilityTheory.coordDriftErrorOn`. -/
theorem coordDriftErrorOn_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ≥0) (M : ℕ) (X : ℝ≥0 → Ω → Euc(d)) (𝒦 : Set (Fin d → ℝ))
    (fhat : Ω → (Fin d → ℝ) → ℝ) (b_i : (Fin d → ℝ) → ℝ) :
    coordDriftErrorOn P T M X 𝒦 fhat b_i = ∫ ω, ((M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
      𝒦.indicator (fun z ↦ (fhat ω z - b_i z) ^ 2) ((X (uniformGridTime T M m) ω).ofLp)) ∂P := by
  rfl

/-- Nonnegativity of `coordDriftErrorOn`. -/
theorem coordDriftErrorOn_nonneg {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ≥0) (M : ℕ) (X : ℝ≥0 → Ω → Euc(d)) (𝒦 : Set (Fin d → ℝ))
    (fhat : Ω → (Fin d → ℝ) → ℝ) (b_i : (Fin d → ℝ) → ℝ) :
    0 ≤ coordDriftErrorOn P T M X 𝒦 fhat b_i := by
  rw [coordDriftErrorOn_def]
  exact integral_nonneg fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)

/-- When both `bhat ω` and `b` vanish outside `𝒦`, `discreteDriftError` coincides identically
with `discreteDriftErrorOn`. -/
theorem discreteDriftError_eq_discreteDriftErrorOn {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : ℝ≥0) (M : ℕ) (X : ℝ≥0 → Ω → Euc(d)) (𝒦 : Set (Fin d → ℝ))
    {bhat : Ω → Euc(d) → Euc(d)} {b : Euc(d) → Euc(d)}
    (hbhat_supp : ∀ ω x, x.ofLp ∉ 𝒦 → bhat ω x = 0) (hb_supp : ∀ x, x.ofLp ∉ 𝒦 → b x = 0) :
    discreteDriftError P T M X bhat b = discreteDriftErrorOn P T M X 𝒦 bhat b := by
  rw [discreteDriftError_def, discreteDriftErrorOn_def]
  congr 1 with ω; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hmem : (X (uniformGridTime T M m) ω).ofLp ∈ 𝒦
  · rw [Set.indicator_of_mem hmem]
  · rw [Set.indicator_of_notMem hmem, hbhat_supp ω _ hmem, hb_supp _ hmem, sub_zero, norm_zero,
      zero_pow (by decide)]

/-- Monotonicity `discreteDriftErrorOn ≤ discreteDriftError` for integrable empirical error
processes. -/
theorem discreteDriftErrorOn_le_discreteDriftError {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : ℝ≥0) (M : ℕ) (X : ℝ≥0 → Ω → Euc(d)) (𝒦 : Set (Fin d → ℝ))
    (bhat : Ω → Euc(d) → Euc(d)) (b : Euc(d) → Euc(d))
    (hint : Integrable (fun ω ↦ (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
      ‖bhat ω (X (uniformGridTime T M m) ω) - b (X (uniformGridTime T M m) ω)‖ ^ 2) P)
    (hintOn : Integrable (fun ω ↦ (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
      𝒦.indicator
        (fun _ ↦ ‖bhat ω (X (uniformGridTime T M m) ω) - b (X (uniformGridTime T M m) ω)‖ ^ 2)
        ((X (uniformGridTime T M m) ω).ofLp)) P) :
    discreteDriftErrorOn P T M X 𝒦 bhat b ≤ discreteDriftError P T M X bhat b := by
  rw [discreteDriftErrorOn_def, discreteDriftError_def]
  refine integral_mono hintOn hint fun ω ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun m _ ↦ ?_) (inv_nonneg.mpr (Nat.cast_nonneg M))
  by_cases hmem : (X (uniformGridTime T M m) ω).ofLp ∈ 𝒦
  · rw [Set.indicator_of_mem hmem]
  · rw [Set.indicator_of_notMem hmem]; exact sq_nonneg _

/-- **Coordinatewise sum decomposition of `discreteDriftErrorOn`** into
`∑ i, coordDriftErrorOn`. -/
theorem discreteDriftErrorOn_eq_sum_coordDriftErrorOn {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : ℝ≥0) (M : ℕ) (X : ℝ≥0 → Ω → Euc(d)) (𝒦 : Set (Fin d → ℝ))
    (bhat : Ω → Euc(d) → Euc(d)) (b : Euc(d) → Euc(d))
    (hint : ∀ i : Fin d, Integrable (fun ω ↦ (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
      𝒦.indicator
        (fun z ↦ ((bhat ω (WithLp.toLp 2 z)).ofLp i - (b (WithLp.toLp 2 z)).ofLp i) ^ 2)
        ((X (uniformGridTime T M m) ω).ofLp)) P) :
    discreteDriftErrorOn P T M X 𝒦 bhat b =
      ∑ i : Fin d, coordDriftErrorOn P T M X 𝒦
        (fun ω z ↦ (bhat ω (WithLp.toLp 2 z)).ofLp i) (fun z ↦ (b (WithLp.toLp 2 z)).ofLp i) := by
  rw [discreteDriftErrorOn_def]; simp_rw [coordDriftErrorOn_def]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint i]
  congr 1 with ω; rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hmem : (X (uniformGridTime T M m) ω).ofLp ∈ 𝒦
  · simp only [Set.indicator_of_mem hmem, PiLp.sub_apply, euclideanSpace_norm_sq,
      WithLp.toLp_ofLp]
  · simp only [Set.indicator_of_notMem hmem, Finset.sum_const_zero]

/-- Each coordinatewise localized error is bounded above by `discreteDriftErrorOn`. -/
theorem coordDriftErrorOn_le_discreteDriftErrorOn {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : ℝ≥0) (M : ℕ) (X : ℝ≥0 → Ω → Euc(d)) (𝒦 : Set (Fin d → ℝ))
    (bhat : Ω → Euc(d) → Euc(d)) (b : Euc(d) → Euc(d))
    (hint : ∀ i : Fin d, Integrable (fun ω ↦ (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
      𝒦.indicator
        (fun z ↦ ((bhat ω (WithLp.toLp 2 z)).ofLp i - (b (WithLp.toLp 2 z)).ofLp i) ^ 2)
        ((X (uniformGridTime T M m) ω).ofLp)) P) (i : Fin d) :
    coordDriftErrorOn P T M X 𝒦
      (fun ω z ↦ (bhat ω (WithLp.toLp 2 z)).ofLp i) (fun z ↦ (b (WithLp.toLp 2 z)).ofLp i) ≤
      discreteDriftErrorOn P T M X 𝒦 bhat b := by
  rw [discreteDriftErrorOn_eq_sum_coordDriftErrorOn P T M X 𝒦 bhat b hint]
  exact Finset.single_le_sum (f := fun j ↦ coordDriftErrorOn P T M X 𝒦
    (fun ω z ↦ (bhat ω (WithLp.toLp 2 z)).ofLp j) (fun z ↦ (b (WithLp.toLp 2 z)).ofLp j))
    (fun j _ ↦ coordDriftErrorOn_nonneg _ _ _ _ _ _ _) (Finset.mem_univ i)

private lemma mean_indicator_sq_le {M : ℕ} {c : ℝ} (hc : 0 ≤ c) (g : ℕ → ℝ)
    (hg : ∀ m < M, 0 ≤ g m ∧ g m ≤ c) :
    0 ≤ (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, g m ∧
      (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, g m ≤ c := by
  refine ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun m hm ↦ (hg m (Finset.mem_range.mp hm)).1), ?_⟩
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simpa using hc
  · have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    calc (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, g m
        ≤ (M : ℝ)⁻¹ * ∑ _m ∈ Finset.range M, c :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun m hm ↦ (hg m (Finset.mem_range.mp hm)).2)
            (inv_nonneg.mpr (Nat.cast_nonneg M))
      _ = (M : ℝ)⁻¹ * ((M : ℝ) * c) := by simp [Finset.card_range]
      _ = c := inv_mul_cancel_left₀ hM0 c

/-- **Uniform measurability, integrability, and boundedness of `discreteDriftErrorOn`** for any
measurable sparse ReLU estimator `θhat` when `b` is measurable and bounded by `b_max` on `𝒦`. -/
theorem integrable_and_discreteDriftErrorOn_neuralDriftEstimator_le
    {d L : ℕ} {p : Fin (L + 2) → ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (T : ℝ≥0) (M : ℕ) (X : ℝ≥0 → Ω → Euc(d))
    (hX : ∀ m : ℕ, m < M → Measurable (X (uniformGridTime T M m)))
    {𝒦 : Set (Fin d → ℝ)} (h𝒦 : MeasurableSet 𝒦) (hp0 : p 0 = d)
    (hpL : p (Fin.last (L + 1)) = 1) {s : ℕ} {F b_max : ℝ} (hF : 0 ≤ F)
    {b : Euc(d) → Euc(d)} (hb_meas : Measurable b)
    (hb_bdd : ∀ z ∈ 𝒦, ‖b (WithLp.toLp 2 z)‖ ≤ b_max)
    {θhat : Ω → Fin d → ReLUNetworkParams L p}
    (hθ_meas : ∀ i, Measurable fun ω ↦ ReLUNetworkParams.flattenEquiv L p (θhat ω i))
    (hθ_mem : ∀ ω i, θhat ω i ∈ sparseReLUParams L p s F) :
    (∀ i : Fin d, Integrable (fun ω ↦ (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
      𝒦.indicator
        (fun z ↦ ((neuralDriftEstimator hp0 hpL 𝒦 (θhat ω) (WithLp.toLp 2 z)).ofLp i -
          (b (WithLp.toLp 2 z)).ofLp i) ^ 2)
        ((X (uniformGridTime T M m) ω).ofLp)) P) ∧
      discreteDriftErrorOn P T M X 𝒦 (fun ω ↦ neuralDriftEstimator hp0 hpL 𝒦 (θhat ω)) b ≤
        (Real.sqrt d * F + b_max) ^ 2 := by
  have hint (i : Fin d) : Integrable (fun ω ↦ (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
      𝒦.indicator
        (fun z ↦ ((neuralDriftEstimator hp0 hpL 𝒦 (θhat ω) (WithLp.toLp 2 z)).ofLp i -
          (b (WithLp.toLp 2 z)).ofLp i) ^ 2)
        ((X (uniformGridTime T M m) ω).ofLp)) P := by
    have htm (m : ℕ) (hm : m < M) : Measurable fun ω ↦ 𝒦.indicator
        (fun z ↦ ((neuralDriftEstimator hp0 hpL 𝒦 (θhat ω) (WithLp.toLp 2 z)).ofLp i -
          (b (WithLp.toLp 2 z)).ofLp i) ^ 2)
        ((X (uniformGridTime T M m) ω).ofLp) := by
      have hXm : Measurable fun ω ↦ (X (uniformGridTime T M m) ω).ofLp :=
        measurable_pi_iff.mpr fun j ↦
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp (hX m hm)
      have hev := measurable_evalNet_of_measurable_flatten (hθ_meas i)
        (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply (Fin.cast hp0 j)).comp hXm)
        ⟨0, by omega⟩
      have hbi : Measurable fun ω ↦ (b (X (uniformGridTime T M m) ω)).ofLp i :=
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp hb_meas).comp (hX m hm)
      rw [show (fun ω ↦ 𝒦.indicator
          (fun z ↦ ((neuralDriftEstimator hp0 hpL 𝒦 (θhat ω) (WithLp.toLp 2 z)).ofLp i -
            (b (WithLp.toLp 2 z)).ofLp i) ^ 2) ((X (uniformGridTime T M m) ω).ofLp)) =
          {ω | (X (uniformGridTime T M m) ω).ofLp ∈ 𝒦}.indicator (fun ω ↦
            ((θhat ω i).evalNet
                ((X (uniformGridTime T M m) ω).ofLp ∘ Fin.cast hp0) ⟨0, by omega⟩ -
              (b (X (uniformGridTime T M m) ω)).ofLp i) ^ 2) by
        ext ω; by_cases hmem : (X (uniformGridTime T M m) ω).ofLp ∈ 𝒦
        · have hmem' : ω ∈ {ω | (X (uniformGridTime T M m) ω).ofLp ∈ 𝒦} := hmem
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem',
            neuralDriftEstimator_apply, WithLp.toLp_ofLp, Set.indicator_of_mem hmem]
        · have hmem' : ω ∉ {ω | (X (uniformGridTime T M m) ω).ofLp ∈ 𝒦} := hmem
          rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']]
      exact ((hev.sub hbi).pow_const 2).indicator (h𝒦.preimage hXm)
    have hm : Measurable fun ω ↦ (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, _ :=
      (Finset.measurable_sum (Finset.range M)
        fun m hm ↦ htm m (Finset.mem_range.mp hm)).const_mul _
    refine (integrable_const ((F + b_max) ^ 2)).mono' hm.aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    have hbd := mean_indicator_sq_le (M := M) (sq_nonneg (F + b_max)) (fun m ↦ 𝒦.indicator
      (fun z ↦ ((neuralDriftEstimator hp0 hpL 𝒦 (θhat ω) (WithLp.toLp 2 z)).ofLp i -
        (b (WithLp.toLp 2 z)).ofLp i) ^ 2) ((X (uniformGridTime T M m) ω).ofLp)) fun m _ ↦ by
      refine ⟨Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _, ?_⟩
      by_cases hmem : (X (uniformGridTime T M m) ω).ofLp ∈ 𝒦
      · rw [Set.indicator_of_mem hmem, neuralDriftEstimator_apply, WithLp.toLp_ofLp,
          Set.indicator_of_mem hmem, ← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ?_ ?_)) 2
        · rw [← Real.norm_eq_abs]
          exact (norm_le_pi_norm ((θhat ω i).evalNet _)
            (⟨0, by omega⟩ : Fin (p (Fin.last (L + 1))))).trans
            ((hθ_mem ω i).2.2 _)
        · exact (abs_ofLp_le_norm _ i).trans (by simpa using hb_bdd _ hmem)
      · rw [Set.indicator_of_notMem hmem]; exact sq_nonneg _
    rw [Real.norm_of_nonneg hbd.1]; exact hbd.2
  refine ⟨hint, ?_⟩
  have hsum_int : Integrable (fun ω ↦ (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
      𝒦.indicator
        (fun _ ↦ ‖neuralDriftEstimator hp0 hpL 𝒦 (θhat ω) (X (uniformGridTime T M m) ω) -
          b (X (uniformGridTime T M m) ω)‖ ^ 2)
        ((X (uniformGridTime T M m) ω).ofLp)) P := by
    rw [show (fun ω ↦ (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, _) = fun ω ↦ ∑ i : Fin d,
        (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, 𝒦.indicator
          (fun z ↦ ((neuralDriftEstimator hp0 hpL 𝒦 (θhat ω) (WithLp.toLp 2 z)).ofLp i -
            (b (WithLp.toLp 2 z)).ofLp i) ^ 2) ((X (uniformGridTime T M m) ω).ofLp) by
      ext ω; rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hmem : (X (uniformGridTime T M m) ω).ofLp ∈ 𝒦
      · simp only [Set.indicator_of_mem hmem, PiLp.sub_apply, euclideanSpace_norm_sq,
          WithLp.toLp_ofLp]
      · simp only [Set.indicator_of_notMem hmem, Finset.sum_const_zero]]
    exact integrable_finsetSum Finset.univ fun i _ ↦ hint i
  have hpt : ∀ ω, (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
      𝒦.indicator
        (fun _ ↦ ‖neuralDriftEstimator hp0 hpL 𝒦 (θhat ω) (X (uniformGridTime T M m) ω) -
          b (X (uniformGridTime T M m) ω)‖ ^ 2)
        ((X (uniformGridTime T M m) ω).ofLp) ≤ (Real.sqrt d * F + b_max) ^ 2 := fun ω ↦
    (mean_indicator_sq_le (sq_nonneg _) _ fun m _ ↦ by
      refine ⟨Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _, ?_⟩
      by_cases hmem : (X (uniformGridTime T M m) ω).ofLp ∈ 𝒦
      · rw [Set.indicator_of_mem hmem]
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add
          (norm_neuralDriftEstimator_le hp0 hpL 𝒦 hF (hθ_mem ω) _) ?_)) 2
        simpa using hb_bdd _ hmem
      · rw [Set.indicator_of_notMem hmem]; exact sq_nonneg _).2
  rw [discreteDriftErrorOn_def]
  calc ∫ ω, ((M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, 𝒦.indicator
          (fun _ ↦ ‖neuralDriftEstimator hp0 hpL 𝒦 (θhat ω) (X (uniformGridTime T M m) ω) -
            b (X (uniformGridTime T M m) ω)‖ ^ 2) ((X (uniformGridTime T M m) ω).ofLp)) ∂P
      ≤ ∫ _ω, (Real.sqrt d * F + b_max) ^ 2 ∂P :=
        integral_mono hsum_int (integrable_const _) hpt
    _ = (Real.sqrt d * F + b_max) ^ 2 := by simp

/-- **Hölder bounded-error change-of-measure inequality**: for `0 ≤ E ≤ B` a.e. and `W ≥ 0` in
`L^{1/ε}(P)` (`0 < ε < 1`), `∫ E * W ≤ B ^ ε * (∫ E) ^ (1 - ε) * (∫ W ^ (1 / ε)) ^ ε`. -/
theorem integral_mul_le_rpow_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {E W : Ω → ℝ} {B ε : ℝ}
    (hB : 0 ≤ B) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hE_meas : AEStronglyMeasurable E P) (hE_bdd : ∀ᵐ ω ∂P, 0 ≤ E ω ∧ E ω ≤ B)
    (hW_nn : 0 ≤ᵐ[P] W) (hW_lp : MemLp W (ENNReal.ofReal ε⁻¹) P) :
    ∫ ω, E ω * W ω ∂P ≤
      B ^ ε * (∫ ω, E ω ∂P) ^ (1 - ε) * (∫ ω, W ω ^ ε⁻¹ ∂P) ^ ε := by
  let p : ℝ := (1 - ε)⁻¹
  let q : ℝ := ε⁻¹
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hp_gt : 1 < p := by rw [show p = (1 - ε)⁻¹ from rfl, one_lt_inv₀ h1ε_pos]; linarith
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]; refine ⟨hp_gt, ?_⟩; simp only [p, q, inv_inv]; ring
  have hE_lp : MemLp E (ENNReal.ofReal p) P :=
    MemLp.of_bound hE_meas B (hE_bdd.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg hω.1]; exact hω.2)
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (hE_bdd.mono fun _ hω ↦ hω.1) hW_nn hE_lp hW_lp
  have hE_int : Integrable E P :=
    (integrable_const B).mono' hE_meas (hE_bdd.mono fun _ hω ↦ by
      rw [Real.norm_of_nonneg hω.1]; exact hω.2)
  have hEp_meas : AEStronglyMeasurable (fun ω ↦ E ω ^ p) P :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp_aestronglyMeasurable hE_meas
  have hEp_int : Integrable (fun ω ↦ E ω ^ p) P :=
    (integrable_const (B ^ p)).mono' hEp_meas (hE_bdd.mono fun _ hω ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hω.1 _)]
      exact Real.rpow_le_rpow hω.1 hω.2 (by linarith))
  have hE_nn : 0 ≤ ∫ ω, E ω ∂P := integral_nonneg_of_ae (hE_bdd.mono fun _ hω ↦ hω.1)
  have hEp_le : ∫ ω, E ω ^ p ∂P ≤ B ^ (p - 1) * ∫ ω, E ω ∂P := by
    calc ∫ ω, E ω ^ p ∂P
        ≤ ∫ ω, B ^ (p - 1) * E ω ∂P := by
          refine integral_mono_ae hEp_int (hE_int.const_mul _) (hE_bdd.mono fun ω hω ↦ ?_)
          dsimp only
          rcases hω.1.eq_or_lt with h0 | hpos
          · rw [← h0, Real.zero_rpow (by linarith : p ≠ 0), mul_zero]
          · have heq : E ω ^ p = E ω ^ (1 + (p - 1)) := by ring_nf
            rw [heq, Real.rpow_add hpos, Real.rpow_one, mul_comm]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hω.1 hω.2 (by linarith)) hω.1
      _ = B ^ (p - 1) * ∫ ω, E ω ∂P := integral_const_mul _ _
  have h1p : 1 / p = 1 - ε := by simp [p]
  have h1q : 1 / q = ε := by simp [q]
  have hp1_mul : (p - 1) * (1 - ε) = ε := by dsimp [p]; field_simp [h1ε_pos.ne']; ring
  have hpow : (∫ ω, E ω ^ p ∂P) ^ (1 / p) ≤ B ^ ε * (∫ ω, E ω ∂P) ^ (1 - ε) := by
    rw [h1p]
    calc (∫ ω, E ω ^ p ∂P) ^ (1 - ε)
        ≤ (B ^ (p - 1) * ∫ ω, E ω ∂P) ^ (1 - ε) :=
          Real.rpow_le_rpow (integral_nonneg_of_ae (hE_bdd.mono fun _ hω ↦
            Real.rpow_nonneg hω.1 _)) hEp_le h1ε_pos.le
      _ = (B ^ (p - 1)) ^ (1 - ε) * (∫ ω, E ω ∂P) ^ (1 - ε) :=
          Real.mul_rpow (Real.rpow_nonneg hB _) hE_nn
      _ = B ^ ε * (∫ ω, E ω ∂P) ^ (1 - ε) := by rw [← Real.rpow_mul hB, hp1_mul]
  rw [h1q] at hholder
  exact hholder.trans (mul_le_mul_of_nonneg_right hpow
    (Real.rpow_nonneg (integral_nonneg_of_ae (hW_nn.mono fun _ hω ↦ Real.rpow_nonneg hω _)) _))

/-- Sample-size transfer for $n \phi_n$: for `0 < β i`, `n ↦ n * compositeHolderRate n q t β`
is monotone on `1 ≤ n`. -/
theorem mul_compositeHolderRate_mono {q : ℕ} {t : Fin (q + 1) → ℕ} {β : Fin (q + 1) → ℝ}
    (hβ : ∀ i, 0 < β i) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (h12 : n₁ ≤ n₂) :
    (n₁ : ℝ) * compositeHolderRate n₁ q t β ≤ (n₂ : ℝ) * compositeHolderRate n₂ q t β := by
  have hn1_pos : (0 : ℝ) < n₁ := by exact_mod_cast (zero_lt_one.trans_le hn₁)
  have hn2_pos : (0 : ℝ) < n₂ := hn1_pos.trans_le (by exact_mod_cast h12)
  rw [compositeHolderRate_def, compositeHolderRate_def]
  have h1 : (n₁ : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun i ↦
      (n₁ : ℝ) ^ (-(2 * effectiveHolderExponent β i) /
        (2 * effectiveHolderExponent β i + (t i : ℝ)))) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦
        (n₂ : ℝ) * (n₂ : ℝ) ^ (-(2 * effectiveHolderExponent β i) /
          (2 * effectiveHolderExponent β i + (t i : ℝ)))) := by
    rw [← le_div_iff₀' hn1_pos]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [le_div_iff₀' hn1_pos]
    refine le_trans ?_ (Finset.le_sup' (f := fun j ↦ (n₂ : ℝ) *
      (n₂ : ℝ) ^ (-(2 * effectiveHolderExponent β j) /
        (2 * effectiveHolderExponent β j + (t j : ℝ)))) (Finset.mem_univ i))
    have heff : 0 < effectiveHolderExponent β i := effectiveHolderExponent_pos hβ i
    have hden : 0 < 2 * effectiveHolderExponent β i + (t i : ℝ) := by positivity
    have hexp : 1 + -(2 * effectiveHolderExponent β i) /
        (2 * effectiveHolderExponent β i + (t i : ℝ)) =
        (t i : ℝ) / (2 * effectiveHolderExponent β i + (t i : ℝ)) := by
      field_simp [hden.ne']; ring
    calc (n₁ : ℝ) * (n₁ : ℝ) ^ (-(2 * effectiveHolderExponent β i) /
          (2 * effectiveHolderExponent β i + (t i : ℝ)))
        = (n₁ : ℝ) ^ (1 + -(2 * effectiveHolderExponent β i) /
          (2 * effectiveHolderExponent β i + (t i : ℝ))) := by
            rw [Real.rpow_add hn1_pos, Real.rpow_one]
      _ = (n₁ : ℝ) ^ ((t i : ℝ) / (2 * effectiveHolderExponent β i + (t i : ℝ))) := by rw [hexp]
      _ ≤ (n₂ : ℝ) ^ ((t i : ℝ) / (2 * effectiveHolderExponent β i + (t i : ℝ))) :=
          Real.rpow_le_rpow hn1_pos.le (by exact_mod_cast h12) (by positivity)
      _ = (n₂ : ℝ) ^ (1 + -(2 * effectiveHolderExponent β i) /
          (2 * effectiveHolderExponent β i + (t i : ℝ))) := by rw [hexp]
      _ = (n₂ : ℝ) * (n₂ : ℝ) ^ (-(2 * effectiveHolderExponent β i) /
          (2 * effectiveHolderExponent β i + (t i : ℝ))) := by
            rw [Real.rpow_add hn2_pos, Real.rpow_one]
  refine h1.trans (Finset.sup'_le _ _ fun i _ ↦ ?_)
  exact mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun j ↦
    (n₂ : ℝ) ^ (-(2 * effectiveHolderExponent β j) /
      (2 * effectiveHolderExponent β j + (t j : ℝ)))) (Finset.mem_univ i)) hn2_pos.le

/-- Antitonicity of `compositeHolderRate`: `1 ≤ n₁ ≤ n₂` implies
`compositeHolderRate n₂ q t β ≤ compositeHolderRate n₁ q t β`. -/
theorem compositeHolderRate_antitone {q : ℕ} {t : Fin (q + 1) → ℕ} {β : Fin (q + 1) → ℝ}
    (hβ : ∀ i, 0 < β i) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (h12 : n₁ ≤ n₂) :
    compositeHolderRate n₂ q t β ≤ compositeHolderRate n₁ q t β := by
  have hn1_pos : (0 : ℝ) < n₁ := by exact_mod_cast (zero_lt_one.trans_le hn₁)
  rw [compositeHolderRate_def, compositeHolderRate_def]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  refine le_trans ?_ (Finset.le_sup' (f := fun j ↦
    (n₁ : ℝ) ^ (-(2 * effectiveHolderExponent β j) /
      (2 * effectiveHolderExponent β j + (t j : ℝ)))) (Finset.mem_univ i))
  have heff : 0 < effectiveHolderExponent β i := effectiveHolderExponent_pos hβ i
  have hden : 0 < 2 * effectiveHolderExponent β i + (t i : ℝ) := by positivity
  exact Real.rpow_le_rpow_of_nonpos hn1_pos (by exact_mod_cast h12)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)

/-- Multiplicative comparison `compositeHolderRate n₁ q t β ≤ K * compositeHolderRate n₂ q t β`
whenever `1 ≤ n₁`, `1 ≤ n₂`, `1 ≤ K`, and `n₂ ≤ K * n₁`. -/
theorem compositeHolderRate_le_mul_of_le_mul {q : ℕ} {t : Fin (q + 1) → ℕ}
    {β : Fin (q + 1) → ℝ} (hβ : ∀ i, 0 < β i) {n₁ n₂ : ℕ} {K : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hK : 1 ≤ K) (hle : (n₂ : ℝ) ≤ K * (n₁ : ℝ)) :
    compositeHolderRate n₁ q t β ≤ K * compositeHolderRate n₂ q t β := by
  have hn1_pos : (0 : ℝ) < n₁ := by exact_mod_cast (zero_lt_one.trans_le hn₁)
  have hn2_pos : (0 : ℝ) < n₂ := by exact_mod_cast (zero_lt_one.trans_le hn₂)
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  rw [compositeHolderRate_def, compositeHolderRate_def]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun j ↦
    (n₂ : ℝ) ^ (-(2 * effectiveHolderExponent β j) /
      (2 * effectiveHolderExponent β j + (t j : ℝ)))) (Finset.mem_univ i)) hK_pos.le)
  have heff : 0 < effectiveHolderExponent β i := effectiveHolderExponent_pos hβ i
  have hden : 0 < 2 * effectiveHolderExponent β i + (t i : ℝ) := by positivity
  let r : ℝ := (2 * effectiveHolderExponent β i) / (2 * effectiveHolderExponent β i + (t i : ℝ))
  have hr_nn : 0 ≤ r := by dsimp [r]; positivity
  have hr_le : r ≤ 1 := by
    dsimp [r]; rw [div_le_one hden]; linarith [(Nat.cast_nonneg (t i) : (0 : ℝ) ≤ t i)]
  have hexp : -(2 * effectiveHolderExponent β i) /
      (2 * effectiveHolderExponent β i + (t i : ℝ)) = -r := by dsimp [r]; ring
  rw [hexp]
  have hn_div : (n₂ : ℝ) / K ≤ (n₁ : ℝ) :=
    (div_le_iff₀ hK_pos).mpr (by simpa [mul_comm] using hle)
  calc (n₁ : ℝ) ^ (-r)
      ≤ ((n₂ : ℝ) / K) ^ (-r) :=
        Real.rpow_le_rpow_of_nonpos (div_pos hn2_pos hK_pos) hn_div (neg_nonpos.mpr hr_nn)
    _ = K ^ r * (n₂ : ℝ) ^ (-r) := by
        rw [Real.rpow_neg (div_pos hn2_pos hK_pos).le, Real.div_rpow hn2_pos.le hK_pos.le,
          inv_div, div_eq_mul_inv, Real.rpow_neg hn2_pos.le]
    _ ≤ K * (n₂ : ℝ) ^ (-r) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn2_pos.le _)
        calc K ^ r ≤ K ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK hr_le
          _ = K := Real.rpow_one K

/-- For `2 ≤ n` and `0 < ε ≤ 1 / 4`, `(compositeHolderRate n q t β * Real.log n ^ 3)` raised to
`((1 - 2 * ε) / 2)` is bounded by
`(Real.log 2) ^ (-1 / 2 : ℝ) * compositeHolderRate n q t β ^ (1 / 2 - ε) *`
`Real.log n ^ (3 / 2 - ε)`. -/
theorem rpow_compositeHolderRate_mul_log_le {n q : ℕ} (hn : 2 ≤ n)
    {t : Fin (q + 1) → ℕ} {β : Fin (q + 1) → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    (compositeHolderRate n q t β * Real.log (n : ℝ) ^ 3) ^ ((1 - 2 * ε) / 2) ≤
      (Real.log 2) ^ (-(1 / 2 : ℝ)) *
        (compositeHolderRate n q t β ^ (1 / 2 - ε) * Real.log (n : ℝ) ^ (3 / 2 - ε)) := by
  have hφ_pos : 0 < compositeHolderRate n q t β := compositeHolderRate_pos (by omega) q t β
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlog_pos : 0 < Real.log (n : ℝ) := hlog2_pos.trans_le hlog2_le
  have hlog2_lt_one : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hsum : ∑ i ∈ Finset.range 3, (1 : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp 1 :=
      Real.sum_le_exp_of_nonneg (by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_ofNat, div_one] at hsum
    linarith
  have hexp_eq : (1 - 2 * ε) / 2 = 1 / 2 - ε := by ring
  have hexp3_eq : 3 * (1 / 2 - ε) = (3 / 2 - ε) + -(2 * ε) := by ring
  have hlog_pow : Real.log (n : ℝ) ^ (-(2 * ε)) ≤ Real.log 2 ^ (-(1 / 2 : ℝ)) :=
    (Real.rpow_le_rpow_of_nonpos hlog2_pos hlog2_le (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_ge hlog2_pos hlog2_lt_one.le (by linarith))
  calc (compositeHolderRate n q t β * Real.log (n : ℝ) ^ 3) ^ ((1 - 2 * ε) / 2)
      = compositeHolderRate n q t β ^ (1 / 2 - ε) *
          (Real.log (n : ℝ) ^ (3 / 2 - ε) * Real.log (n : ℝ) ^ (-(2 * ε))) := by
        rw [Real.mul_rpow hφ_pos.le (pow_nonneg hlog_pos.le 3),
          ← Real.rpow_natCast (Real.log (n : ℝ)) 3, ← Real.rpow_mul hlog_pos.le,
          hexp_eq, Nat.cast_ofNat, hexp3_eq, Real.rpow_add hlog_pos]
    _ = Real.log (n : ℝ) ^ (-(2 * ε)) *
          (compositeHolderRate n q t β ^ (1 / 2 - ε) * Real.log (n : ℝ) ^ (3 / 2 - ε)) := by ring
    _ ≤ Real.log 2 ^ (-(1 / 2 : ℝ)) *
          (compositeHolderRate n q t β ^ (1 / 2 - ε) * Real.log (n : ℝ) ^ (3 / 2 - ε)) :=
        mul_le_mul_of_nonneg_right hlog_pow
          (mul_nonneg (Real.rpow_nonneg hφ_pos.le _) (Real.rpow_nonneg hlog_pos.le _))

/-- Logarithmic comparison `Real.log n ≤ (1 + Real.logb 2 K) * Real.log n_k` whenever
`2 ≤ n_k`, `1 ≤ K`, `1 ≤ n`, and `n ≤ K * n_k`. -/
theorem log_le_mul_log_of_le_mul {n n_k : ℕ} {K : ℝ}
    (hn : 1 ≤ n) (hnk : 2 ≤ n_k) (hK : 1 ≤ K) (hle : (n : ℝ) ≤ K * (n_k : ℝ)) :
    Real.log (n : ℝ) ≤ (1 + Real.logb 2 K) * Real.log (n_k : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hnk_pos : (0 : ℝ) < n_k := by exact_mod_cast (by omega : 0 < n_k)
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_nn : 0 ≤ Real.logb 2 K := Real.logb_nonneg (by norm_num) hK
  have hlog2_le : Real.log 2 ≤ Real.log (n_k : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hnk)
  calc Real.log (n : ℝ)
      ≤ Real.log (K * (n_k : ℝ)) := Real.log_le_log hn_pos hle
    _ = Real.log K + Real.log (n_k : ℝ) := Real.log_mul hK_pos.ne' hnk_pos.ne'
    _ = Real.logb 2 K * Real.log 2 + Real.log (n_k : ℝ) := by
        rw [Real.logb, div_mul_cancel₀ _ hlog2_pos.ne']
    _ ≤ Real.logb 2 K * Real.log (n_k : ℝ) + Real.log (n_k : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hlog2_le hlogb_nn) le_rfl
    _ = (1 + Real.logb 2 K) * Real.log (n_k : ℝ) := by ring

end DriftEstimationError

end ProbabilityTheory
