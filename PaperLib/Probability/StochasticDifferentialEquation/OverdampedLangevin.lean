module

public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.EulerPerturbation
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Overdamped Langevin SDE, Unadjusted Langevin Algorithm, and Annealed Chains

This module specializes the general multivariate additive-noise SDE and Euler–Maruyama framework
to the canonical isotropic diffusion matrix `√2 · I_d` arising in overdamped Langevin dynamics,
the unadjusted Langevin algorithm (ULA), reverse-time diffusion SDEs, and multi-stage annealed
Langevin sampling chains on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* **Langevin diffusion matrix**: `ProbabilityTheory.langevinDiffusionMatrix`,
  `ProbabilityTheory.langevinDiffusionMatrix_def`,
  `ProbabilityTheory.langevinDiffusionMatrix_apply`,
  `ProbabilityTheory.langevinDiffusionMatrix_eq_diffSqrt_one`,
  `ProbabilityTheory.toEuclideanLin_langevinDiffusionMatrix`,
  `ProbabilityTheory.transpose_langevinDiffusionMatrix_mul_self`,
  `ProbabilityTheory.trace_transpose_langevinDiffusionMatrix_mul_self`.
* **Overdamped and discretized Langevin SDEs**: `ProbabilityTheory.IsOverdampedLangevin`,
  `ProbabilityTheory.isOverdampedLangevin_def`, `ProbabilityTheory.isOverdampedLangevin_iff`,
  `ProbabilityTheory.IsOverdampedLangevin.continuousOn_path`,
  `ProbabilityTheory.IsOverdampedLangevin.eq_add_integral`,
  `ProbabilityTheory.IsOverdampedLangevin.eval_zero`,
  `ProbabilityTheory.isOverdampedLangevin_zero_drift`,
  `ProbabilityTheory.exists_not_isOverdampedLangevin`,
  `ProbabilityTheory.IsDiscretizedLangevin`, `ProbabilityTheory.isDiscretizedLangevin_def`,
  `ProbabilityTheory.isDiscretizedLangevin_iff`,
  `ProbabilityTheory.IsDiscretizedLangevin.continuousOn_path`,
  `ProbabilityTheory.IsDiscretizedLangevin.eq_add_integral`,
  `ProbabilityTheory.IsDiscretizedLangevin.eval_zero`,
  `ProbabilityTheory.isDiscretizedLangevin_zero_drift`,
  `ProbabilityTheory.isAdditiveNoiseEuler_langevinDiffusionMatrix_iff`,
  `ProbabilityTheory.rpow_integral_norm_sub_eulerGridFloor_le_of_isDiscretizedLangevin`,
  `ProbabilityTheory.rpow_integral_norm_sub_le_of_isOverdampedLangevin_isDiscretizedLangevin`.
* **Constructive ULA path, process, and Markov transition kernel**:
  `ProbabilityTheory.ulaGridState`, `ProbabilityTheory.ulaGridState_def`,
  `ProbabilityTheory.ulaGridState_zero`, `ProbabilityTheory.ulaGridState_succ`,
  `ProbabilityTheory.ulaProcessPath`, `ProbabilityTheory.ulaProcessPath_def`,
  `ProbabilityTheory.ulaProcessPath_apply`, `ProbabilityTheory.ulaProcessPath_nat_mul`,
  `ProbabilityTheory.ulaProcessPath_eulerGridFloor`, `ProbabilityTheory.ulaProcessPath_zero`,
  `ProbabilityTheory.measurable_ulaProcessPath`, `ProbabilityTheory.ulaProcess`,
  `ProbabilityTheory.ulaProcess_def`, `ProbabilityTheory.ulaProcess_apply`,
  `ProbabilityTheory.isDiscretizedLangevin_ulaProcess`,
  `ProbabilityTheory.eq_ulaProcess_of_isDiscretizedLangevin`,
  `ProbabilityTheory.measurable_uncurry_ulaProcess_eval`,
  `ProbabilityTheory.measurable_uncurry_ulaProcess`,
  `ProbabilityTheory.ulaTransitionKernel`, `ProbabilityTheory.ulaTransitionKernel_def`,
  `ProbabilityTheory.ulaTransitionKernel_apply`,
  `ProbabilityTheory.isMarkovKernel_ulaTransitionKernel`,
  `ProbabilityTheory.instIsMarkovKernelUlaTransitionKernel`,
  `ProbabilityTheory.ulaTransitionKernel_zero_time`,
  `ProbabilityTheory.ulaTransitionKernel_zero_drift`.
* **Reverse-time diffusion SDE and multi-stage annealed Langevin chain**:
  `ProbabilityTheory.IsReverseDiffusionSDE`, `ProbabilityTheory.isReverseDiffusionSDE_def`,
  `ProbabilityTheory.isReverseDiffusionSDE_iff`,
  `ProbabilityTheory.IsReverseDiffusionSDE.continuousOn_path`,
  `ProbabilityTheory.IsReverseDiffusionSDE.eq_add_integral`,
  `ProbabilityTheory.IsReverseDiffusionSDE.eval_zero`,
  `ProbabilityTheory.isReverseDiffusionSDE_neg_half_id`,
  `ProbabilityTheory.exists_not_isReverseDiffusionSDE`,
  `ProbabilityTheory.annealedLangevinChain`, `ProbabilityTheory.annealedLangevinChain_zero`,
  `ProbabilityTheory.annealedLangevinChain_succ`,
  `ProbabilityTheory.isProbabilityMeasure_annealedLangevinChain`,
  `ProbabilityTheory.annealedLangevinChain_zero_times`,
  `ProbabilityTheory.annealedLangevinChain_zero_drifts_gaussian`,
  `ProbabilityTheory.annealedLangevinChain_zero_drifts`,
  `ProbabilityTheory.exists_annealedLangevinChain_zero_drifts`.
-/

public section

open MeasureTheory Matrix Set
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### Langevin diffusion matrix `√2 • I_d` -/

section DiffusionMatrix

/-- The canonical isotropic overdamped Langevin diffusion matrix `√2 • I_d` on `ℝ^d`. -/
noncomputable def langevinDiffusionMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Real.sqrt 2 • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional unfolding of `langevinDiffusionMatrix`. -/
theorem langevinDiffusionMatrix_def (d : ℕ) :
    langevinDiffusionMatrix d = Real.sqrt 2 • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rfl

/-- Entrywise evaluation of `langevinDiffusionMatrix`. -/
@[simp, grind =]
theorem langevinDiffusionMatrix_apply (d : ℕ) (i j : Fin d) :
    langevinDiffusionMatrix d i j = if i = j then Real.sqrt 2 else 0 := by
  rw [langevinDiffusionMatrix_def, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- `langevinDiffusionMatrix d` coincides with the diffusion square root `diffSqrt 1`. -/
theorem langevinDiffusionMatrix_eq_diffSqrt_one (d : ℕ) :
    langevinDiffusionMatrix d = diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [langevinDiffusionMatrix_def, diffSqrt_one]

/-- Linear action of `langevinDiffusionMatrix d` on `EuclideanSpace ℝ (Fin d)`. -/
@[simp, grind =]
theorem toEuclideanLin_langevinDiffusionMatrix {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (langevinDiffusionMatrix d) w = Real.sqrt 2 • w := by
  rw [langevinDiffusionMatrix_def, map_smul, LinearMap.smul_apply]
  congr 1
  ext i
  simp [Matrix.toEuclideanLin]

/-- Quadratic diffusion covariance identity `(√2 • I_d)ᵀ * (√2 • I_d) = 2 • I_d`. -/
@[simp, grind =]
theorem transpose_langevinDiffusionMatrix_mul_self (d : ℕ) :
    (langevinDiffusionMatrix d)ᵀ * langevinDiffusionMatrix d =
      (2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [langevinDiffusionMatrix_eq_diffSqrt_one, transpose_diffSqrt_mul_self Matrix.PosSemidef.one]

/-- Trace of the quadratic diffusion matrix: `tr ((√2 • I_d)ᵀ * (√2 • I_d)) = 2 * d`. -/
theorem trace_transpose_langevinDiffusionMatrix_mul_self (d : ℕ) :
    Matrix.trace ((langevinDiffusionMatrix d)ᵀ * langevinDiffusionMatrix d) = 2 * (d : ℝ) := by
  rw [transpose_langevinDiffusionMatrix_mul_self, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]

end DiffusionMatrix

/-! ### Overdamped and discretized Langevin SDEs -/

section LangevinProcesses

variable {Ω : Type*} {d : ℕ}

/-- Pathwise overdamped Langevin SDE on `[0, T]` with drift `b`, initial condition `ξ`, and
`d`-dimensional driver `W`: `dX_t = b(X_t) dt + √2 dW_t`. -/
def IsOverdampedLangevin (T : ℝ) (ξ : Ω → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsAdditiveNoiseProcess T ξ b id (langevinDiffusionMatrix d) W X

/-- Definitional unfolding of `IsOverdampedLangevin`. -/
theorem isOverdampedLangevin_def (T : ℝ) (ξ : Ω → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) :
    IsOverdampedLangevin T ξ b W X =
      IsAdditiveNoiseProcess T ξ b id (langevinDiffusionMatrix d) W X := by
  rfl

/-- Explicit integral characterization of `IsOverdampedLangevin`. -/
@[simp, grind =]
theorem isOverdampedLangevin_iff {T : ℝ} {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {W X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} :
    IsOverdampedLangevin T ξ b W X ↔
      (∀ ω, ContinuousOn (fun t ↦ X t ω) (Icc 0 T)) ∧
      ∀ t ∈ Icc 0 T, ∀ ω,
        X t ω = ξ ω + (∫ s in (0 : ℝ)..t, b (X s ω)) + Real.sqrt 2 • W t ω := by
  rw [isOverdampedLangevin_def, isAdditiveNoiseProcess_iff]
  simp only [id_eq, toEuclideanLin_langevinDiffusionMatrix]

/-- Sample paths of an overdamped Langevin process are continuous on `[0, T]`. -/
theorem IsOverdampedLangevin.continuousOn_path {T : ℝ} {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {W X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsOverdampedLangevin T ξ b W X) (ω : Ω) :
    ContinuousOn (fun t ↦ X t ω) (Icc 0 T) :=
  (isOverdampedLangevin_iff.mp hX).1 ω

/-- Integral equation satisfied by an overdamped Langevin process on `[0, T]`. -/
theorem IsOverdampedLangevin.eq_add_integral {T : ℝ} {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {W X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsOverdampedLangevin T ξ b W X)
    {t : ℝ} (ht : t ∈ Icc 0 T) (ω : Ω) :
    X t ω = ξ ω + (∫ s in (0 : ℝ)..t, b (X s ω)) + Real.sqrt 2 • W t ω :=
  (isOverdampedLangevin_iff.mp hX).2 t ht ω

/-- At `t = 0`, an overdamped Langevin process matches its initial condition when `W 0 ω = 0`. -/
theorem IsOverdampedLangevin.eval_zero {T : ℝ} (hT : 0 ≤ T) {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {W X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsOverdampedLangevin T ξ b W X)
    {ω : Ω} (hW0 : W 0 ω = 0) :
    X 0 ω = ξ ω :=
  IsAdditiveNoiseProcess.eval_zero hT hX hW0

/-- For zero drift `b = 0` and continuous driver `W`, `ξ + √2 • W` solves the overdamped
Langevin SDE. -/
theorem isOverdampedLangevin_zero_drift (T : ℝ) (ξ : Ω → EuclideanSpace ℝ (Fin d))
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : ∀ ω, Continuous (fun t ↦ W t ω)) :
    IsOverdampedLangevin T ξ 0 W (fun t ω ↦ ξ ω + Real.sqrt 2 • W t ω) := by
  rw [isOverdampedLangevin_def]
  have h := isAdditiveNoiseProcess_zero_drift T ξ id (langevinDiffusionMatrix d) hW
  simpa only [toEuclideanLin_langevinDiffusionMatrix] using h

/-- Non-vacuity negative witness for `IsOverdampedLangevin` when `d ≥ 1` and `T ≥ 0`. -/
theorem exists_not_isOverdampedLangevin (hd : 0 < d) {T : ℝ} (hT : 0 ≤ T) :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (ξ : Ω → EuclideanSpace ℝ (Fin d))
      (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)),
      (∀ ω, Continuous (fun t ↦ X t ω)) ∧
      ¬ IsOverdampedLangevin T ξ 0 (fun _ _ ↦ 0) X := by
  refine ⟨Bool, inferInstance, fun _ ↦ 0,
    fun _ _ ↦ EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), fun _ ↦ continuous_const, ?_⟩
  intro hX
  have h0 := hX.eval_zero hT (ω := true) rfl
  have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h0
  simp at hcoord

/-- Pathwise piecewise-interpolated Euler–Maruyama (ULA) discretization of the overdamped Langevin
SDE on `[0, T]` with step size `h`: `dY_t = b(Y_{⌊t/h⌋ h}) dt + √2 dW_t`. -/
def IsDiscretizedLangevin (T h : ℝ) (ξ : Ω → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsAdditiveNoiseProcess T ξ b (eulerGridFloor h) (langevinDiffusionMatrix d) W Y

/-- Definitional unfolding of `IsDiscretizedLangevin`. -/
theorem isDiscretizedLangevin_def (T h : ℝ) (ξ : Ω → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)) :
    IsDiscretizedLangevin T h ξ b W Y =
      IsAdditiveNoiseProcess T ξ b (eulerGridFloor h) (langevinDiffusionMatrix d) W Y := by
  rfl

/-- Explicit integral characterization of `IsDiscretizedLangevin`. -/
@[simp, grind =]
theorem isDiscretizedLangevin_iff {T h : ℝ} {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {W Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)} :
    IsDiscretizedLangevin T h ξ b W Y ↔
      (∀ ω, ContinuousOn (fun t ↦ Y t ω) (Icc 0 T)) ∧
      ∀ t ∈ Icc 0 T, ∀ ω,
        Y t ω = ξ ω + (∫ s in (0 : ℝ)..t, b (Y (eulerGridFloor h s) ω)) +
          Real.sqrt 2 • W t ω := by
  rw [isDiscretizedLangevin_def, isAdditiveNoiseProcess_iff]
  simp only [toEuclideanLin_langevinDiffusionMatrix]

/-- Sample paths of a discretized Langevin process are continuous on `[0, T]`. -/
theorem IsDiscretizedLangevin.continuousOn_path {T h : ℝ} {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {W Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hY : IsDiscretizedLangevin T h ξ b W Y) (ω : Ω) :
    ContinuousOn (fun t ↦ Y t ω) (Icc 0 T) :=
  (isDiscretizedLangevin_iff.mp hY).1 ω

/-- Integral equation satisfied by a discretized Langevin process on `[0, T]`. -/
theorem IsDiscretizedLangevin.eq_add_integral {T h : ℝ} {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {W Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hY : IsDiscretizedLangevin T h ξ b W Y)
    {t : ℝ} (ht : t ∈ Icc 0 T) (ω : Ω) :
    Y t ω = ξ ω + (∫ s in (0 : ℝ)..t, b (Y (eulerGridFloor h s) ω)) + Real.sqrt 2 • W t ω :=
  (isDiscretizedLangevin_iff.mp hY).2 t ht ω

/-- At `t = 0`, a discretized Langevin process matches its initial condition when `W 0 ω = 0`. -/
theorem IsDiscretizedLangevin.eval_zero {T h : ℝ} (hT : 0 ≤ T) {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {W Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hY : IsDiscretizedLangevin T h ξ b W Y)
    {ω : Ω} (hW0 : W 0 ω = 0) :
    Y 0 ω = ξ ω :=
  IsAdditiveNoiseProcess.eval_zero hT hY hW0

/-- For zero drift `b = 0` and continuous driver `W`, `ξ + √2 • W` solves the discretized
Langevin SDE for any step size `h`. -/
theorem isDiscretizedLangevin_zero_drift (T h : ℝ) (ξ : Ω → EuclideanSpace ℝ (Fin d))
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : ∀ ω, Continuous (fun t ↦ W t ω)) :
    IsDiscretizedLangevin T h ξ 0 W (fun t ω ↦ ξ ω + Real.sqrt 2 • W t ω) := by
  rw [isDiscretizedLangevin_def]
  have hproc :=
    isAdditiveNoiseProcess_zero_drift T ξ (eulerGridFloor h) (langevinDiffusionMatrix d) hW
  simpa only [toEuclideanLin_langevinDiffusionMatrix] using hproc

/-- Equivalence between `IsAdditiveNoiseEuler` with `langevinDiffusionMatrix d` and a coupled pair
of overdamped and discretized Langevin processes. -/
theorem isAdditiveNoiseEuler_langevinDiffusionMatrix_iff {T h : ℝ}
    {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {W X Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)} :
    IsAdditiveNoiseEuler T h ξ b (langevinDiffusionMatrix d) W X Y ↔
      0 < h ∧ h ≤ T ∧ IsOverdampedLangevin T ξ b W X ∧ IsDiscretizedLangevin T h ξ b W Y := by
  rw [isAdditiveNoiseEuler_iff, isOverdampedLangevin_def, isDiscretizedLangevin_def]

/-- `L^q` one-step increment bound for a discretized Langevin process under linear-growth drift,
with explicit dimension factor `√(2 * d)`. -/
theorem rpow_integral_norm_sub_eulerGridFloor_le_of_isDiscretizedLangevin
    [MeasurableSpace Ω] {P : Measure Ω} {T h C₀ C₁ q : ℝ} (hT : 0 ≤ T) (hh : 0 < h)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hq : 1 ≤ q) {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_mem : MemLp (fun ω ↦ ‖ξ ω‖) (ENNReal.ofReal q) P)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb_meas : Measurable b) (hb_growth : ∀ x, ‖b x‖ ≤ C₀ + C₁ * ‖x‖)
    {W Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (hY : IsDiscretizedLangevin T h ξ b W Y) (hY_meas : Measurable (Function.uncurry Y))
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    (∫ ω, ‖Y s ω - Y (eulerGridFloor h s) ω‖ ^ q ∂P) ^ (1 / q) ≤
      h * (C₀ + C₁ * sSup ((fun r ↦ (∫ ω, ‖Y r ω‖ ^ q ∂P) ^ (1 / q)) '' Icc 0 T)) +
        √(max 1 (q - 1)) * √(2 * (d : ℝ)) * √h := by
  have hbound := rpow_integral_norm_sub_eulerGridFloor_le_of_isAdditiveNoiseProcess
    (B := langevinDiffusionMatrix d) hT hh hC₀ hC₁ hq hξ_mem hb_meas hb_growth hW hY
    hY_meas hs
  rwa [trace_transpose_langevinDiffusionMatrix_mul_self] at hbound

/-- Strong `L^q` discretization error bound between an overdamped Langevin SDE and its
Euler–Maruyama (ULA) discretization under `L₁`-Lipschitz drift, with explicit dimension factor
`√(2 * d)`. -/
theorem rpow_integral_norm_sub_le_of_isOverdampedLangevin_isDiscretizedLangevin
    [MeasurableSpace Ω] {P : Measure Ω} {T h L₁ q : ℝ} (hh : 0 < h) (hhT : h ≤ T)
    (hL₁ : 0 ≤ L₁) (hq : 1 ≤ q) {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_mem : MemLp (fun ω ↦ ‖ξ ω‖) (ENNReal.ofReal q) P)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb_lip : ∀ x y, ‖b x - b y‖ ≤ L₁ * ‖x - y‖)
    {W X Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (hX : IsOverdampedLangevin T ξ b W X) (hY : IsDiscretizedLangevin T h ξ b W Y)
    (hX_meas : Measurable (Function.uncurry X)) (hY_meas : Measurable (Function.uncurry Y))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ ω, ‖X t ω - Y t ω‖ ^ q ∂P) ^ (1 / q) ≤
      Real.exp (L₁ * t) * L₁ * t *
        (h * (‖b 0‖ + L₁ * sSup ((fun r ↦ (∫ ω, ‖Y r ω‖ ^ q ∂P) ^ (1 / q)) '' Icc 0 T)) +
          √(max 1 (q - 1)) * √(2 * (d : ℝ)) * √h) := by
  have hEuler : IsAdditiveNoiseEuler T h ξ b (langevinDiffusionMatrix d) W X Y :=
    isAdditiveNoiseEuler_langevinDiffusionMatrix_iff.mpr ⟨hh, hhT, hX, hY⟩
  have hbound := rpow_integral_norm_sub_le_of_isAdditiveNoiseEuler
    hL₁ hq hξ_mem hb_lip hW hEuler hX_meas hY_meas ht
  rwa [trace_transpose_langevinDiffusionMatrix_mul_self] at hbound

end LangevinProcesses

/-! ### Constructive ULA path, process, and Markov transition kernel -/

section ULAProcess

variable {d : ℕ}

/-- Discrete-time unadjusted Langevin algorithm (ULA) grid recursion at step `k : ℕ`:
`x_{k+1} = x_k + h b(x_k) + √2 (w((k+1) h) - w(k h))`. -/
noncomputable def ulaGridState (h : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : ℝ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) :=
  eulerGridState h b (langevinDiffusionMatrix d) w x

/-- Definitional unfolding of `ulaGridState`. -/
theorem ulaGridState_def (h : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : ℝ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ulaGridState h b w x = eulerGridState h b (langevinDiffusionMatrix d) w x := by
  rfl

/-- Initial value of the ULA grid recursion. -/
@[simp, grind =]
theorem ulaGridState_zero (h : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : ℝ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ulaGridState h b w x 0 = x := by
  rw [ulaGridState_def, eulerGridState_zero]

/-- One-step recursion for the ULA grid state. -/
@[simp, grind =]
theorem ulaGridState_succ (h : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : ℝ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ulaGridState h b w x (k + 1) =
      ulaGridState h b w x k + h • b (ulaGridState h b w x k) +
        Real.sqrt 2 • (w (((k : ℝ) + 1) * h) - w ((k : ℝ) * h)) := by
  rw [ulaGridState_def, eulerGridState_succ, toEuclideanLin_langevinDiffusionMatrix]

/-- Continuous-time piecewise-interpolated ULA path functional at time `t : ℝ`. -/
noncomputable def ulaProcessPath (h : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : ℝ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  eulerProcessPath h b (langevinDiffusionMatrix d) w x t

/-- Definitional unfolding of `ulaProcessPath`. -/
theorem ulaProcessPath_def (h : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : ℝ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ulaProcessPath h b w x = eulerProcessPath h b (langevinDiffusionMatrix d) w x := by
  rfl

/-- Pointwise evaluation formula for `ulaProcessPath`. -/
theorem ulaProcessPath_apply (h : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : ℝ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ulaProcessPath h b w x t =
      ulaGridState h b w x ⌊t / h⌋₊ +
        (t - eulerGridFloor h t) • b (ulaGridState h b w x ⌊t / h⌋₊) +
        Real.sqrt 2 • (w t - w (eulerGridFloor h t)) := by
  rw [ulaProcessPath_def, eulerProcessPath_def, ulaGridState_def,
    toEuclideanLin_langevinDiffusionMatrix]

/-- On grid points `k * h` (`0 < h`), `ulaProcessPath` agrees with `ulaGridState`. -/
@[simp, grind =]
theorem ulaProcessPath_nat_mul {h : ℝ} (hh : 0 < h)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : ℝ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ulaProcessPath h b w x ((k : ℝ) * h) = ulaGridState h b w x k :=
  eulerProcessPath_nat_mul hh b (langevinDiffusionMatrix d) w x k

/-- At the grid floor `eulerGridFloor h t` (`0 < h`), `ulaProcessPath` equals the grid state at
step `⌊t / h⌋₊`. -/
@[simp, grind =]
theorem ulaProcessPath_eulerGridFloor {h : ℝ} (hh : 0 < h)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : ℝ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ulaProcessPath h b w x (eulerGridFloor h t) = ulaGridState h b w x ⌊t / h⌋₊ :=
  eulerProcessPath_eulerGridFloor hh b (langevinDiffusionMatrix d) w x t

/-- At time `t = 0`, `ulaProcessPath` returns the initial point `x` for every step size `h`. -/
@[simp, grind =]
theorem ulaProcessPath_zero (h : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : ℝ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ulaProcessPath h b w x 0 = x := by
  rw [ulaProcessPath_apply]
  simp [eulerGridFloor_zero]

/-- Measurability of `w ↦ ulaProcessPath h b w x t` on path space. -/
theorem measurable_ulaProcessPath (h : ℝ)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hb : Measurable b)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Measurable (fun w : ℝ → EuclideanSpace ℝ (Fin d) ↦ ulaProcessPath h b w x t) :=
  measurable_eulerProcessPath h hb (langevinDiffusionMatrix d) x t

/-- Continuous-time ULA process driven by `W : ℝ → Ω → EuclideanSpace ℝ (Fin d)` starting at `x`. -/
noncomputable def ulaProcess {Ω : Type*} (h : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  eulerProcess h b (langevinDiffusionMatrix d) W x t ω

/-- Definitional unfolding of `ulaProcess`. -/
theorem ulaProcess_def {Ω : Type*} (h : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ulaProcess h b W x = eulerProcess h b (langevinDiffusionMatrix d) W x := by
  rfl

/-- Pointwise evaluation of `ulaProcess` via `ulaProcessPath`. -/
@[simp, grind =]
theorem ulaProcess_apply {Ω : Type*} (h : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (ω : Ω) :
    ulaProcess h b W x t ω = ulaProcessPath h b (fun s ↦ W s ω) x t := by
  rw [ulaProcess_def, ulaProcessPath_def, eulerProcess_apply]

/-- Pathwise existence for the discretized Langevin SDE: `ulaProcess h b W x` satisfies
`IsDiscretizedLangevin` whenever `0 < h`, `W 0 ω = 0`, and `W` has continuous paths. -/
theorem isDiscretizedLangevin_ulaProcess {Ω : Type*} {T h : ℝ} (hh : 0 < h)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW0 : ∀ ω, W 0 ω = 0)
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (x : EuclideanSpace ℝ (Fin d)) :
    IsDiscretizedLangevin T h (fun _ ↦ x) b W (ulaProcess h b W x) :=
  isAdditiveNoiseProcess_eulerProcess hh b (langevinDiffusionMatrix d) hW0 hW_cont x

/-- Pathwise uniqueness for the discretized Langevin SDE on `[0, T]`. -/
theorem eq_ulaProcess_of_isDiscretizedLangevin {Ω : Type*} {T h : ℝ} (hh : 0 < h)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {W Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hY : IsDiscretizedLangevin T h (fun _ ↦ x) b W Y)
    {ω : Ω} (hW0 : W 0 ω = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Y t ω = ulaProcess h b W x t ω :=
  eq_eulerProcess_of_isAdditiveNoiseProcess hh hY hW0 ht

/-- Joint measurability of `(x, ω) ↦ ulaProcess h b W x t ω` at any fixed time `t`. -/
theorem measurable_uncurry_ulaProcess_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (h : ℝ) {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hb : Measurable b)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P) (t : ℝ) :
    Measurable (Function.uncurry fun x ω ↦ ulaProcess h b W x t ω) :=
  measurable_uncurry_eulerProcess_eval h hb (langevinDiffusionMatrix d) hW t

/-- Joint measurability of `(t, ω) ↦ ulaProcess h b W x t ω` for any fixed starting point `x`. -/
theorem measurable_uncurry_ulaProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (h : ℝ) {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hb : Measurable b)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (Function.uncurry (ulaProcess h b W x)) :=
  measurable_uncurry_eulerProcess h hb (langevinDiffusionMatrix d) hW x

private lemma ulaGridState_zero_drift (h : ℝ) (w : ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ulaGridState h (fun _ ↦ 0) w x k = x + Real.sqrt 2 • (w ((k : ℝ) * h) - w 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ulaGridState_succ, ih, smul_zero, add_zero, Nat.cast_add, Nat.cast_one]
    rw [add_assoc, ← smul_add, sub_add_sub_cancel']

private lemma ulaProcessPath_zero_drift (h : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {w : ℝ → EuclideanSpace ℝ (Fin d)} (hw0 : w 0 = 0) (x : EuclideanSpace ℝ (Fin d)) :
    ulaProcessPath h (fun _ ↦ 0) w x T = x + Real.sqrt 2 • w T := by
  rw [ulaProcessPath_apply, ulaGridState_zero_drift, smul_zero, add_zero, hw0, sub_zero]
  by_cases hh : 0 < h
  · rw [eulerGridFloor_of_pos hh, mul_comm h, add_assoc, ← smul_add, add_sub_cancel]
  · have hh' : h ≤ 0 := not_lt.mp hh
    have hfloor : ⌊T / h⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr (lt_of_le_of_lt (div_nonpos_of_nonneg_of_nonpos hT hh') zero_lt_one)
    rw [eulerGridFloor_of_nonpos hh', hfloor, Nat.cast_zero, zero_mul, hw0, sub_zero, smul_zero,
      add_zero]

private lemma measurable_map_ulaProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (h T : ℝ) {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hb : Measurable b) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ P.map (fun ω ↦ ulaProcess h b W x T ω)) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hmeas_xy : Measurable (Function.uncurry fun x ω ↦ ulaProcess h b W x T ω) :=
    measurable_uncurry_ulaProcess_eval h hb hW T
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have heq : (fun x ↦ P.map (fun ω ↦ ulaProcess h b W x T ω) s) =
      fun x ↦ ∫⁻ ω, s.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
        (ulaProcess h b W x T ω) ∂P := by
    funext x
    have hx : Measurable (fun ω ↦ ulaProcess h b W x T ω) :=
      hmeas_xy.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hx hs, ← lintegral_indicator_one (hx hs)]
    rfl
  rw [heq]
  exact ((measurable_const.indicator hs).comp hmeas_xy).lintegral_prod_right'

/-- Markov transition kernel of the continuous-time ULA process over horizon `T` with step size
`h` and measurable drift `b`, sending `x` to the law of `ulaProcess h b W x T`. -/
noncomputable def ulaTransitionKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (h T : ℝ) {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hb : Measurable b) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  Kernel.mk (fun x ↦ P.map (fun ω ↦ ulaProcess h b W x T ω))
    (measurable_map_ulaProcess hW h T hb)

/-- Definitional unfolding of `ulaTransitionKernel` as a function into measures. -/
theorem ulaTransitionKernel_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (h T : ℝ) {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hb : Measurable b) :
    (ulaTransitionKernel hW h T hb :
      EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) =
      fun x ↦ P.map (fun ω ↦ ulaProcess h b W x T ω) := by
  rfl

/-- Evaluation of `ulaTransitionKernel` at a starting point `x`. -/
@[simp, grind =]
theorem ulaTransitionKernel_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (h T : ℝ) {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hb : Measurable b)
    (x : EuclideanSpace ℝ (Fin d)) :
    ulaTransitionKernel hW h T hb x = P.map (fun ω ↦ ulaProcess h b W x T ω) := by
  rfl

/-- `ulaTransitionKernel` is a Markov kernel. -/
theorem isMarkovKernel_ulaTransitionKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (h T : ℝ) {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hb : Measurable b) :
    IsMarkovKernel (ulaTransitionKernel hW h T hb) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hmeas := measurable_uncurry_ulaProcess_eval h hb hW T
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [ulaTransitionKernel_apply]
  have hx : Measurable (fun ω ↦ ulaProcess h b W x T ω) :=
    hmeas.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hx MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- Typeclass instance witnessing that `ulaTransitionKernel` is a Markov kernel. -/
instance instIsMarkovKernelUlaTransitionKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (h T : ℝ) {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hb : Measurable b) :
    IsMarkovKernel (ulaTransitionKernel hW h T hb) :=
  isMarkovKernel_ulaTransitionKernel hW h T hb

/-- At horizon `T = 0`, `ulaTransitionKernel` reduces to the identity kernel `Kernel.id`. -/
theorem ulaTransitionKernel_zero_time {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (h : ℝ) {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hb : Measurable b) :
    ulaTransitionKernel hW h 0 hb = Kernel.id := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  ext x s hs
  rw [ulaTransitionKernel_apply, Kernel.id_apply]
  have hconst : (fun ω ↦ ulaProcess h b W x 0 ω) = fun _ ↦ x := by
    funext ω
    rw [ulaProcess_apply, ulaProcessPath_zero]
  rw [hconst, Measure.map_const, measure_univ, one_smul]

/-- For zero drift `b = fun _ ↦ 0` and nonnegative horizon `T ≥ 0`, `ulaTransitionKernel` maps
`x` to the isotropic multivariate Gaussian `𝒩(x, 2 T I_d)`. -/
theorem ulaTransitionKernel_zero_drift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (h : ℝ) {T : ℝ} (hT : 0 ≤ T) (x : EuclideanSpace ℝ (Fin d)) :
    ulaTransitionKernel hW h T (b := fun _ ↦ 0) measurable_const x =
      multivariateGaussian x ((2 * T) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [ulaTransitionKernel_apply]
  have hpath : (fun ω ↦ ulaProcess h (fun _ ↦ 0) W x T ω) = fun ω ↦ x + Real.sqrt 2 • W T ω := by
    funext ω
    rw [ulaProcess_apply, ulaProcessPath_zero_drift h hT (hW.init_zero ω)]
  rw [hpath]
  have hcomp : (fun ω ↦ x + Real.sqrt 2 • W T ω) = (fun z ↦ x + Real.sqrt 2 • z) ∘ W T := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (hW.measurable_eval T), (hW.hasLaw_eval hT).map_eq]
  have hpsd : (T • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hT
  rw [TauCeti.Probability.map_add_smul_multivariateGaussian 0 hpsd x (Real.sqrt 2)]
  simp [Real.sq_sqrt zero_le_two, smul_smul]

end ULAProcess

/-! ### Reverse-time diffusion SDE and multi-stage annealed Langevin chain -/

section ReverseAndAnnealed

variable {Ω : Type*} {d : ℕ}

/-- Pathwise reverse-time Ornstein–Uhlenbeck diffusion SDE on `[0, T]` driven by a time-dependent
score field `s : ℝ → ℝ^d → ℝ^d`: `dX_t = (X_t + 2 s(t, X_t)) dt + √2 dW_t`. -/
def IsReverseDiffusionSDE (T : ℝ) (ξ : Ω → EuclideanSpace ℝ (Fin d))
    (s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ ω, ContinuousOn (fun t ↦ X t ω) (Icc 0 T)) ∧
    ∀ t ∈ Icc 0 T, ∀ ω,
      X t ω = ξ ω + (∫ u in (0 : ℝ)..t, (X u ω + (2 : ℝ) • s u (X u ω))) + Real.sqrt 2 • W t ω

/-- Definitional unfolding of `IsReverseDiffusionSDE`. -/
theorem isReverseDiffusionSDE_def (T : ℝ) (ξ : Ω → EuclideanSpace ℝ (Fin d))
    (s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) :
    IsReverseDiffusionSDE T ξ s W X =
      ((∀ ω, ContinuousOn (fun t ↦ X t ω) (Icc 0 T)) ∧
        ∀ t ∈ Icc 0 T, ∀ ω,
          X t ω = ξ ω + (∫ u in (0 : ℝ)..t, (X u ω + (2 : ℝ) • s u (X u ω))) +
            Real.sqrt 2 • W t ω) := by
  rfl

/-- Explicit equivalence characterizing `IsReverseDiffusionSDE`. -/
@[simp, grind =]
theorem isReverseDiffusionSDE_iff {T : ℝ} {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    {s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {W X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} :
    IsReverseDiffusionSDE T ξ s W X ↔
      (∀ ω, ContinuousOn (fun t ↦ X t ω) (Icc 0 T)) ∧
      ∀ t ∈ Icc 0 T, ∀ ω,
        X t ω = ξ ω + (∫ u in (0 : ℝ)..t, (X u ω + (2 : ℝ) • s u (X u ω))) +
          Real.sqrt 2 • W t ω := by
  rfl

/-- Sample paths of a reverse-time diffusion SDE solution are continuous on `[0, T]`. -/
theorem IsReverseDiffusionSDE.continuousOn_path {T : ℝ} {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    {s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {W X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsReverseDiffusionSDE T ξ s W X) (ω : Ω) :
    ContinuousOn (fun t ↦ X t ω) (Icc 0 T) :=
  hX.1 ω

/-- Integral equation satisfied by a reverse-time diffusion SDE solution on `[0, T]`. -/
theorem IsReverseDiffusionSDE.eq_add_integral {T : ℝ} {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    {s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {W X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsReverseDiffusionSDE T ξ s W X)
    {t : ℝ} (ht : t ∈ Icc 0 T) (ω : Ω) :
    X t ω = ξ ω + (∫ u in (0 : ℝ)..t, (X u ω + (2 : ℝ) • s u (X u ω))) + Real.sqrt 2 • W t ω :=
  hX.2 t ht ω

/-- At `t = 0`, a reverse-time diffusion SDE solution matches its initial condition when
`W 0 ω = 0`. -/
theorem IsReverseDiffusionSDE.eval_zero {T : ℝ} (hT : 0 ≤ T) {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    {s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {W X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsReverseDiffusionSDE T ξ s W X)
    {ω : Ω} (hW0 : W 0 ω = 0) :
    X 0 ω = ξ ω := by
  simpa [hW0] using hX.eq_add_integral ⟨le_rfl, hT⟩ ω

/-- For the cancelling score `s(t, x) = -(1 / 2) • x`, the reverse-time drift vanishes identically
and `ξ + √2 • W` solves `IsReverseDiffusionSDE`. -/
theorem isReverseDiffusionSDE_neg_half_id (T : ℝ) (ξ : Ω → EuclideanSpace ℝ (Fin d))
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : ∀ ω, Continuous (fun t ↦ W t ω)) :
    IsReverseDiffusionSDE T ξ (fun _ x ↦ (-(1 / 2 : ℝ)) • x) W
      (fun t ω ↦ ξ ω + Real.sqrt 2 • W t ω) := by
  refine ⟨fun ω ↦ (continuous_const.add ((hW ω).const_smul (Real.sqrt 2))).continuousOn,
    fun t _ ω ↦ ?_⟩
  have hzero : ∀ u : ℝ,
      (ξ ω + Real.sqrt 2 • W u ω) + (2 : ℝ) • ((-(1 / 2 : ℝ)) • (ξ ω + Real.sqrt 2 • W u ω)) =
        0 := by
    intro u
    rw [smul_smul, show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, neg_one_smul, add_neg_cancel]
  simp_rw [hzero]
  simp

/-- Non-vacuity negative witness for `IsReverseDiffusionSDE` when `d ≥ 1` and `T ≥ 0`. -/
theorem exists_not_isReverseDiffusionSDE (hd : 0 < d) {T : ℝ} (hT : 0 ≤ T) :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (ξ : Ω → EuclideanSpace ℝ (Fin d))
      (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)),
      (∀ ω, Continuous (fun t ↦ X t ω)) ∧
      ¬ IsReverseDiffusionSDE T ξ (fun _ _ ↦ 0) (fun _ _ ↦ 0) X := by
  refine ⟨Bool, inferInstance, fun _ ↦ 0,
    fun _ _ ↦ EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), fun _ ↦ continuous_const, ?_⟩
  intro hX
  have h0 := hX.eval_zero hT (ω := true) rfl
  have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h0
  simp at hcoord

/-- Multi-stage annealed Langevin chain starting from initial distribution `μ₀`, sequentially
composing `n` ULA transition kernels with step sizes `hs`, horizons `Ts`, and measurable drifts
`drifts`. -/
noncomputable def annealedLangevinChain [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    ∀ (n : ℕ), (Fin n → ℝ) → (Fin n → ℝ) →
      (drifts : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →
      (∀ i, Measurable (drifts i)) → Measure (EuclideanSpace ℝ (Fin d))
  | 0, _, _, _, _ => μ₀
  | n + 1, hs, Ts, drifts, hmeas =>
      ulaTransitionKernel hW (hs (Fin.last n)) (Ts (Fin.last n)) (hmeas (Fin.last n)) ∘ₘ
        annealedLangevinChain hW μ₀ n (fun i ↦ hs i.castSucc) (fun i ↦ Ts i.castSucc)
          (fun i ↦ drifts i.castSucc) (fun i ↦ hmeas i.castSucc)

/-- Zero-stage annealed Langevin chain equals the initial distribution `μ₀`. -/
@[simp, grind =]
theorem annealedLangevinChain_zero [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (hs Ts : Fin 0 → ℝ)
    (drifts : Fin 0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hmeas : ∀ i, Measurable (drifts i)) :
    annealedLangevinChain hW μ₀ 0 hs Ts drifts hmeas = μ₀ := by
  rfl

/-- One-stage recursion for `annealedLangevinChain`. -/
@[simp, grind =]
theorem annealedLangevinChain_succ [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) (hs Ts : Fin (n + 1) → ℝ)
    (drifts : Fin (n + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hmeas : ∀ i, Measurable (drifts i)) :
    annealedLangevinChain hW μ₀ (n + 1) hs Ts drifts hmeas =
      ulaTransitionKernel hW (hs (Fin.last n)) (Ts (Fin.last n)) (hmeas (Fin.last n)) ∘ₘ
        annealedLangevinChain hW μ₀ n (fun i ↦ hs i.castSucc) (fun i ↦ Ts i.castSucc)
          (fun i ↦ drifts i.castSucc) (fun i ↦ hmeas i.castSucc) := by
  rfl

/-- Every multi-stage annealed Langevin chain starting from a probability measure produces a
probability measure. -/
theorem isProbabilityMeasure_annealedLangevinChain [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀]
    (n : ℕ) (hs Ts : Fin n → ℝ)
    (drifts : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hmeas : ∀ i, Measurable (drifts i)) :
    IsProbabilityMeasure (annealedLangevinChain hW μ₀ n hs Ts drifts hmeas) := by
  induction n with
  | zero => simpa using ‹IsProbabilityMeasure μ₀›
  | succ n ih =>
    rw [annealedLangevinChain_succ]
    have : IsProbabilityMeasure
        (annealedLangevinChain hW μ₀ n (fun i ↦ hs i.castSucc) (fun i ↦ Ts i.castSucc)
          (fun i ↦ drifts i.castSucc) (fun i ↦ hmeas i.castSucc)) :=
      ih _ _ _ _
    infer_instance

/-- If all stage horizons vanish, `annealedLangevinChain` leaves `μ₀` unchanged. -/
theorem annealedLangevinChain_zero_times [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) (hs Ts : Fin n → ℝ)
    (hT : ∀ i, Ts i = 0)
    (drifts : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hmeas : ∀ i, Measurable (drifts i)) :
    annealedLangevinChain hW μ₀ n hs Ts drifts hmeas = μ₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [annealedLangevinChain_succ, hT (Fin.last n), ulaTransitionKernel_zero_time,
      ih (fun i ↦ hs i.castSucc) (fun i ↦ Ts i.castSucc) (fun i ↦ hT i.castSucc)
        (fun i ↦ drifts i.castSucc) (fun i ↦ hmeas i.castSucc)]
    exact Measure.id_comp

private lemma ulaTransitionKernel_zero_drift_comp_gaussian [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (h : ℝ) {T s : ℝ} (hT : 0 ≤ T) (hs : 0 ≤ s) (m : EuclideanSpace ℝ (Fin d)) :
    ulaTransitionKernel hW h T (b := fun _ ↦ 0) measurable_const ∘ₘ
        multivariateGaussian m (s • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      multivariateGaussian m ((s + 2 * T) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  let κ := ulaTransitionKernel hW h T (b := fun _ ↦ 0) measurable_const
  let μ := multivariateGaussian m (s • (1 : Matrix (Fin d) (Fin d) ℝ))
  have : IsMarkovKernel κ := isMarkovKernel_ulaTransitionKernel hW h T measurable_const
  have : IsProbabilityMeasure μ := inferInstance
  have hS_s : (s • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hs
  have hS_T : ((2 * T) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by linarith)
  have hS_sum : ((s + 2 * T) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by linarith)
  apply Measure.ext_of_charFun
  funext ξ
  have hchar_comp : charFun (κ ∘ₘ μ) ξ = ∫ x, charFun (κ x) ξ ∂μ := by
    rw [charFun_apply, Measure.comp_eq_comp_const_apply]
    have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp ((inner ℝ z ξ : ℝ) * Complex.I)) ((κ ∘ₖ Kernel.const Unit μ) ()) := by
      refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [Complex.norm_exp_ofReal_mul_I]
    rw [Kernel.integral_comp hint, Kernel.const_apply]
    simp_rw [charFun_apply]
  rw [hchar_comp, charFun_multivariateGaussian hS_sum ξ]
  have hintegrand : (fun x : EuclideanSpace ℝ (Fin d) ↦ charFun (κ x) ξ) =
      fun x ↦ Complex.exp (-(((2 * T : ℝ) * (ξ ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ ξ)) / 2 : ℂ)) *
        Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I) := by
    funext x
    rw [show κ x = multivariateGaussian x ((2 * T) • (1 : Matrix (Fin d) (Fin d) ℝ)) from
      ulaTransitionKernel_zero_drift hW h hT x, charFun_multivariateGaussian hS_T ξ,
      ← Complex.exp_add]
    congr 1
    rw [real_inner_comm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    push_cast
    ring
  rw [hintegrand, integral_const_mul]
  have hchar_μ : (∫ x, Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I) ∂μ) = charFun μ ξ := by
    rw [charFun_apply]
  rw [hchar_μ, charFun_multivariateGaussian hS_s ξ, ← Complex.exp_add]
  congr 1
  rw [Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  push_cast
  ring

/-- With zero drifts and nonnegative stage horizons, an annealed Langevin chain starting from
`𝒩(m, s I_d)` yields `𝒩(m, (s + 2 ∑ᵢ Tᵢ) I_d)`. -/
theorem annealedLangevinChain_zero_drifts_gaussian [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (m : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs₀ : 0 ≤ s) (n : ℕ) (hs Ts : Fin n → ℝ)
    (hT : ∀ i, 0 ≤ Ts i) :
    annealedLangevinChain hW
        (multivariateGaussian m (s • (1 : Matrix (Fin d) (Fin d) ℝ)))
        n hs Ts (fun _ _ ↦ 0) (fun _ ↦ measurable_const) =
      multivariateGaussian m ((s + 2 * ∑ i : Fin n, Ts i) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [annealedLangevinChain_succ, ih (fun i ↦ hs i.castSucc) (fun i ↦ Ts i.castSucc)
      (fun i ↦ hT i.castSucc)]
    have hsum_nonneg : 0 ≤ s + 2 * ∑ i : Fin n, Ts i.castSucc :=
      add_nonneg hs₀ (mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦ hT i.castSucc))
    rw [ulaTransitionKernel_zero_drift_comp_gaussian hW (hs (Fin.last n)) (hT (Fin.last n))
      hsum_nonneg m, Fin.sum_univ_castSucc]
    congr 2
    ring

/-- With zero drifts and nonnegative stage horizons, an annealed Langevin chain starting from a
point mass `δ_{x₀}` yields the isotropic multivariate Gaussian `𝒩(x₀, (2 ∑ᵢ Tᵢ) I_d)`. -/
theorem annealedLangevinChain_zero_drifts [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (x₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (hs Ts : Fin n → ℝ) (hT : ∀ i, 0 ≤ Ts i) :
    annealedLangevinChain hW (Measure.dirac x₀) n hs Ts (fun _ _ ↦ 0)
        (fun _ ↦ measurable_const) =
      multivariateGaussian x₀ ((2 * ∑ i : Fin n, Ts i) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hdirac : Measure.dirac x₀ =
      multivariateGaussian x₀ ((0 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [zero_smul, TauCeti.Probability.multivariateGaussian_zero_right]
  rw [hdirac, annealedLangevinChain_zero_drifts_gaussian hW x₀ le_rfl n hs Ts hT, zero_add]

/-- Unconditional existence witness for multi-stage annealed Langevin chains on `ℝ^d`: there exists
a standard `d`-dimensional Brownian motion whose zero-drift annealed chain from any point mass
`δ_{x₀}` produces the exact isotropic Gaussian `𝒩(x₀, (2 ∑ᵢ Tᵢ) I_d)`. -/
theorem exists_annealedLangevinChain_zero_drifts (d : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (hW : IsStandardBrownianVec W P),
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (hs Ts : Fin n → ℝ), (∀ i, 0 ≤ Ts i) →
        annealedLangevinChain hW (Measure.dirac x₀) n hs Ts (fun _ _ ↦ 0)
            (fun _ ↦ measurable_const) =
          multivariateGaussian x₀ ((2 * ∑ i : Fin n, Ts i) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  obtain ⟨Ω, mΩ, P, W, hW⟩ := exists_isStandardBrownianVec d
  exact ⟨Ω, mΩ, P, W, hW, fun x₀ n hs Ts hT ↦
    annealedLangevinChain_zero_drifts hW x₀ n hs Ts hT⟩

end ReverseAndAnnealed

end ProbabilityTheory
