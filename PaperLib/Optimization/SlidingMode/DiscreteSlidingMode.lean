module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Discrete-Time Sliding Mode Control for Affine Euler-Discretized Plants

This module develops the foundational algebra and convergence theory for discrete-time sliding mode
control (DSMC) of scalar and multi-input multi-output (MIMO) forward-Euler affine plants, including
uncertainty-damped modifications and multiplicative/additive model-mismatch dynamics:

1. **Sliding surface and reaching contraction**:
   the tracking error `SlidingMode.slidingVar` and the geometric reaching condition
   `SlidingMode.IsSlidingReaching`, together with exponential decay, convergence to zero,
   absolute summability, eventual tolerance bounds, and nontrivial positive/negative witnesses.
2. **Scalar forward-Euler affine discrete plant and baseline/modified DSMC**:
   the forward-Euler step `SlidingMode.eulerAffineStep`, the baseline control law
   `SlidingMode.baselineDSMC` (characterizing exact geometric sliding decay via an equivalence),
   the uncertainty-damped modification `SlidingMode.modifiedDSMC` (achieving strictly faster
   contraction under a positive damping gain below $2\rho$), and the dual-control propagation
   formula under state/drift perturbations.
3. **MIMO forward-Euler affine discrete plant**:
   the vector step `SlidingMode.mimoEulerAffineStep` and nonsingular baseline feedback law
   `SlidingMode.mimoBaselineDSMC` on `n → ℝ` for any finite index type `n`.
4. **Uncertain multiplicative and additive Euler plants**:
   the uncertain plant steps `SlidingMode.multiplicativeEulerStep` and
   `SlidingMode.additiveEulerStep`, their exact mutual reparameterizations, adaptive DSMC feedback
   laws `SlidingMode.multiplicativeAdaptiveDSMC` and `SlidingMode.additiveAdaptiveDSMC`, residual
   error dynamics, and nominal recovery when the parameter estimate matches the true parameter.

## Main declarations

- `SlidingMode.slidingVar`, `SlidingMode.IsSlidingReaching`,
  `SlidingMode.IsSlidingReaching.abs_le_pow`, `SlidingMode.IsSlidingReaching.tendsto_zero`,
  `SlidingMode.IsSlidingReaching.summable_abs`,
  `SlidingMode.IsSlidingReaching.exists_abs_le_of_pos`,
  `SlidingMode.exists_isSlidingReaching_nontrivial`, `SlidingMode.exists_not_isSlidingReaching`.
- `SlidingMode.eulerAffineStep`, `SlidingMode.baselineDSMC`, `SlidingMode.modifiedDSMC`,
  `SlidingMode.baselineDSMC_eq_sliding_form`, `SlidingMode.eulerAffineStep_baselineDSMC_sub_eq`,
  `SlidingMode.eulerAffineStep_sub_eq_mul_iff`, `SlidingMode.modifiedDSMC_zero_uncertainty`,
  `SlidingMode.eulerAffineStep_modifiedDSMC_sub_eq`,
  `SlidingMode.abs_eulerAffineStep_modifiedDSMC_sub_eq`,
  `SlidingMode.abs_eulerAffineStep_modifiedDSMC_lt_baseline`,
  `SlidingMode.dualControlPropagation_eq`.
- `SlidingMode.mimoEulerAffineStep`, `SlidingMode.mimoBaselineDSMC`,
  `SlidingMode.mimoEulerAffineStep_baselineDSMC_sub_eq`.
- `SlidingMode.multiplicativeEulerStep`, `SlidingMode.additiveEulerStep`,
  `SlidingMode.multiplicativeAdaptiveDSMC`, `SlidingMode.additiveAdaptiveDSMC`,
  `SlidingMode.multiplicativeEulerStep_eq_additiveEulerStep`,
  `SlidingMode.additiveEulerStep_eq_multiplicativeEulerStep`,
  `SlidingMode.multiplicativeEulerStep_adaptive_sub_eq`,
  `SlidingMode.additiveEulerStep_adaptive_sub_eq`,
  `SlidingMode.multiplicativeEulerStep_adaptive_sub_eq_nominal`,
  `SlidingMode.additiveEulerStep_adaptive_sub_eq_nominal`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix

namespace SlidingMode

/-! ### Sliding surface and reaching contraction -/

section SlidingReaching

/-- The discrete-time sliding variable (tracking error) $s_i = x_i - x_{d,i}$ associated with
a state trajectory `x` and reference trajectory `x_d`. -/
def slidingVar (x x_d : ℕ → ℝ) (i : ℕ) : ℝ :=
  x i - x_d i

/-- Definitional unfolding of `SlidingMode.slidingVar`. -/
theorem slidingVar_def (x x_d : ℕ → ℝ) :
    slidingVar x x_d = fun i ↦ x i - x_d i := rfl

/-- Evaluation formula `slidingVar x x_d i = x i - x_d i`. -/
@[simp, grind =]
theorem slidingVar_apply (x x_d : ℕ → ℝ) (i : ℕ) :
    slidingVar x x_d i = x i - x_d i := rfl

/-- The geometric discrete-time sliding reaching condition with rate `ρ`:
`|s (i + 1)| ≤ ρ * |s i|` for every time index `i : ℕ`. -/
def IsSlidingReaching (ρ : ℝ) (s : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, |s (i + 1)| ≤ ρ * |s i|

/-- Definitional unfolding of `SlidingMode.IsSlidingReaching`. -/
theorem isSlidingReaching_def (ρ : ℝ) (s : ℕ → ℝ) :
    IsSlidingReaching ρ s = ∀ i : ℕ, |s (i + 1)| ≤ ρ * |s i| := rfl

/-- Characterization of `SlidingMode.IsSlidingReaching` as a pointwise one-step contraction. -/
@[simp, grind =]
theorem isSlidingReaching_iff {ρ : ℝ} {s : ℕ → ℝ} :
    IsSlidingReaching ρ s ↔ ∀ i : ℕ, |s (i + 1)| ≤ ρ * |s i| := Iff.rfl

/-- Iterated geometric decay bound `|s i| ≤ ρ ^ i * |s 0|` under the sliding reaching condition
with `0 ≤ ρ`. -/
theorem IsSlidingReaching.abs_le_pow {ρ : ℝ} {s : ℕ → ℝ} (h : IsSlidingReaching ρ s)
    (hρ : 0 ≤ ρ) (i : ℕ) :
    |s i| ≤ ρ ^ i * |s 0| := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc |s (i + 1)| ≤ ρ * |s i| := h i
      _ ≤ ρ * (ρ ^ i * |s 0|) := mul_le_mul_of_nonneg_left ih hρ
      _ = ρ ^ (i + 1) * |s 0| := by rw [pow_succ', mul_assoc]

/-- Any sequence satisfying `IsSlidingReaching ρ s` with `0 ≤ ρ < 1` converges to `0`. -/
theorem IsSlidingReaching.tendsto_zero {ρ : ℝ} {s : ℕ → ℝ} (h : IsSlidingReaching ρ s)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Tendsto s atTop (𝓝 0) := by
  have hgeom : Tendsto (fun i : ℕ ↦ ρ ^ i * |s 0|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const |s 0|
  have habs : Tendsto (fun i : ℕ ↦ |s i|) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _) (h.abs_le_pow hρ0) hgeom
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using habs.neg) habs
    (fun i ↦ neg_abs_le (s i)) (fun i ↦ le_abs_self (s i))

/-- Any sequence satisfying `IsSlidingReaching ρ s` with `0 ≤ ρ < 1` is absolutely summable. -/
theorem IsSlidingReaching.summable_abs {ρ : ℝ} {s : ℕ → ℝ} (h : IsSlidingReaching ρ s)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun i : ℕ ↦ |s i|) := by
  have hgeom : Summable (fun i : ℕ ↦ ρ ^ i * |s 0|) :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_right |s 0|
  exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (h.abs_le_pow hρ0) hgeom

/-- Eventual tolerance bound: under `IsSlidingReaching ρ s` with `0 ≤ ρ < 1`, for every `ε > 0`
there exists `N : ℕ` such that `|s i| ≤ ε` for all `i ≥ N`. -/
theorem IsSlidingReaching.exists_abs_le_of_pos {ρ : ℝ} {s : ℕ → ℝ} (h : IsSlidingReaching ρ s)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i ≥ N, |s i| ≤ ε := by
  have hgeom : Tendsto (fun i : ℕ ↦ ρ ^ i * |s 0|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const |s 0|
  have hlim : Tendsto (fun i : ℕ ↦ |s i|) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _) (h.abs_le_pow hρ0) hgeom
  have hev : ∀ᶠ i in atTop, |s i| ∈ Set.Iio ε :=
    hlim.eventually (isOpen_Iio.mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  exact ⟨N, fun i hi ↦ (hN i hi).le⟩

/-- Non-vacuity witness: there exists a nonzero sequence `s : ℕ → ℝ` with `s 0 ≠ 0` satisfying
`IsSlidingReaching (1 / 2) s`. -/
theorem exists_isSlidingReaching_nontrivial :
    ∃ s : ℕ → ℝ, s 0 ≠ 0 ∧ IsSlidingReaching (1 / 2 : ℝ) s := by
  refine ⟨fun i ↦ (1 / 2 : ℝ) ^ i, by norm_num, fun i ↦ ?_⟩
  dsimp only
  rw [pow_succ', abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Non-tautology witness: there exists a sequence `s : ℕ → ℝ` that violates
`IsSlidingReaching (1 / 2) s`. -/
theorem exists_not_isSlidingReaching :
    ∃ s : ℕ → ℝ, ¬ IsSlidingReaching (1 / 2 : ℝ) s := by
  refine ⟨fun _ ↦ 1, fun h ↦ ?_⟩
  have h0 := h 0
  norm_num at h0

end SlidingReaching

/-! ### Scalar forward-Euler affine discrete plant and baseline/modified DSMC -/

section ScalarDSMC

/-- One step of a scalar forward-Euler discretized control-affine plant:
$x_{i+1} = x_i + f T + g u T$. -/
def eulerAffineStep (T f g x u : ℝ) : ℝ :=
  x + f * T + g * u * T

/-- Definitional unfolding of `SlidingMode.eulerAffineStep`. -/
theorem eulerAffineStep_def (T f g x u : ℝ) :
    eulerAffineStep T f g x u = x + f * T + g * u * T := rfl

/-- Baseline discrete-time sliding mode control law for a scalar forward-Euler affine plant
with contraction factor `ρ` and sampling period `T`:
$u = \frac{(\rho - 1) x - \rho x_d - f T + x_{d,\mathrm{next}}}{g T}$. -/
noncomputable def baselineDSMC (ρ T f g x x_d x_d_next : ℝ) : ℝ :=
  ((ρ - 1) * x - ρ * x_d - f * T + x_d_next) / (g * T)

/-- Definitional unfolding of `SlidingMode.baselineDSMC`. -/
theorem baselineDSMC_def (ρ T f g x x_d x_d_next : ℝ) :
    baselineDSMC ρ T f g x x_d x_d_next =
      ((ρ - 1) * x - ρ * x_d - f * T + x_d_next) / (g * T) := rfl

/-- Uncertainty-damped modified discrete-time sliding mode control law subtracting `μ * (x - x_d)`
from the baseline DSMC input. -/
noncomputable def modifiedDSMC (ρ T f g μ x x_d x_d_next : ℝ) : ℝ :=
  baselineDSMC ρ T f g x x_d x_d_next - μ * (x - x_d)

/-- Definitional unfolding of `SlidingMode.modifiedDSMC`. -/
theorem modifiedDSMC_def (ρ T f g μ x x_d x_d_next : ℝ) :
    modifiedDSMC ρ T f g μ x x_d x_d_next =
      baselineDSMC ρ T f g x x_d x_d_next - μ * (x - x_d) := rfl

/-- Sliding-error form of `baselineDSMC`, expressing the numerator in terms of the tracking error
`x - x_d` and the reference increment `x_d_next - x_d`. -/
theorem baselineDSMC_eq_sliding_form (ρ T f g x x_d x_d_next : ℝ) :
    baselineDSMC ρ T f g x x_d x_d_next =
      ((ρ - 1) * (x - x_d) + (x_d_next - x_d) - f * T) / (g * T) := by
  rw [baselineDSMC_def]
  congr 1
  ring

/-- Closed-loop one-step tracking error under `baselineDSMC`: whenever `g ≠ 0` and `T ≠ 0`,
`eulerAffineStep T f g x (baselineDSMC ρ T f g x x_d x_d_next) - x_d_next = ρ * (x - x_d)`. -/
theorem eulerAffineStep_baselineDSMC_sub_eq {ρ T f g x x_d x_d_next : ℝ}
    (hg : g ≠ 0) (hT : T ≠ 0) :
    eulerAffineStep T f g x (baselineDSMC ρ T f g x x_d x_d_next) - x_d_next =
      ρ * (x - x_d) := by
  rw [eulerAffineStep_def, baselineDSMC_def]
  have hgT : g * T ≠ 0 := mul_ne_zero hg hT
  field_simp [hgT]
  ring

/-- Exact characterization of `baselineDSMC`: for `g ≠ 0` and `T ≠ 0`, an input `u` achieves the
one-step geometric sliding decay `eulerAffineStep T f g x u - x_d_next = ρ * (x - x_d)` if and
only if `u = baselineDSMC ρ T f g x x_d x_d_next`. -/
theorem eulerAffineStep_sub_eq_mul_iff {ρ T f g x x_d x_d_next u : ℝ}
    (hg : g ≠ 0) (hT : T ≠ 0) :
    eulerAffineStep T f g x u - x_d_next = ρ * (x - x_d) ↔
      u = baselineDSMC ρ T f g x x_d x_d_next := by
  constructor
  · intro h
    rw [eulerAffineStep_def] at h
    rw [baselineDSMC_def]
    have hgT : g * T ≠ 0 := mul_ne_zero hg hT
    have hmul : g * T * u = (ρ - 1) * x - ρ * x_d - f * T + x_d_next := by linarith
    exact (eq_div_iff hgT).mpr (by linarith)
  · rintro rfl
    exact eulerAffineStep_baselineDSMC_sub_eq hg hT

/-- Setting the damping gain `μ = 0` recovers `baselineDSMC` from `modifiedDSMC`. -/
@[simp, grind =]
theorem modifiedDSMC_zero_uncertainty (ρ T f g x x_d x_d_next : ℝ) :
    modifiedDSMC ρ T f g 0 x x_d x_d_next = baselineDSMC ρ T f g x x_d x_d_next := by
  rw [modifiedDSMC_def, zero_mul, sub_zero]

/-- Closed-loop one-step tracking error under `modifiedDSMC`: whenever `g ≠ 0` and `T ≠ 0`,
`eulerAffineStep T f g x (modifiedDSMC ...) - x_d_next = (ρ - g * T * μ) * (x - x_d)`. -/
theorem eulerAffineStep_modifiedDSMC_sub_eq {ρ T f g μ x x_d x_d_next : ℝ}
    (hg : g ≠ 0) (hT : T ≠ 0) :
    eulerAffineStep T f g x (modifiedDSMC ρ T f g μ x x_d x_d_next) - x_d_next =
      (ρ - g * T * μ) * (x - x_d) := by
  have hbase := eulerAffineStep_baselineDSMC_sub_eq (ρ := ρ) (T := T) (f := f) (g := g)
    (x := x) (x_d := x_d) (x_d_next := x_d_next) hg hT
  rw [eulerAffineStep_def] at hbase ⊢
  rw [modifiedDSMC_def]
  linarith

/-- Magnitude of the closed-loop one-step tracking error under `modifiedDSMC`. -/
theorem abs_eulerAffineStep_modifiedDSMC_sub_eq {ρ T f g μ x x_d x_d_next : ℝ}
    (hg : g ≠ 0) (hT : T ≠ 0) :
    |eulerAffineStep T f g x (modifiedDSMC ρ T f g μ x x_d x_d_next) - x_d_next| =
      |ρ - g * T * μ| * |x - x_d| := by
  rw [eulerAffineStep_modifiedDSMC_sub_eq hg hT, abs_mul]

/-- Strict contraction improvement of `modifiedDSMC` over `baselineDSMC`: whenever `g ≠ 0`,
`T ≠ 0`, `0 < g * T * μ < 2 * ρ`, and `x ≠ x_d`, the one-step sliding error magnitude is strictly
smaller than `ρ * |x - x_d|`. -/
theorem abs_eulerAffineStep_modifiedDSMC_lt_baseline {ρ T f g μ x x_d x_d_next : ℝ}
    (hg : g ≠ 0) (hT : T ≠ 0) (hpos : 0 < g * T * μ) (hlt : g * T * μ < 2 * ρ)
    (hne : x ≠ x_d) :
    |eulerAffineStep T f g x (modifiedDSMC ρ T f g μ x x_d x_d_next) - x_d_next| <
      ρ * |x - x_d| := by
  rw [abs_eulerAffineStep_modifiedDSMC_sub_eq hg hT]
  have habs_lt : |ρ - g * T * μ| < ρ := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hx_pos : 0 < |x - x_d| := abs_pos.mpr (sub_ne_zero.mpr hne)
  exact mul_lt_mul_of_pos_right habs_lt hx_pos

/-- Dual-control propagation formula: comparing `baselineDSMC` evaluated at perturbed state
`x + μ_x` and drift `f_ideal` against `(x, f)` yields
`((ρ - 1) * μ_x - (f_ideal - f) * T) / (g * T)`. -/
theorem dualControlPropagation_eq {ρ T f f_ideal g x μ_x x_d x_d_next : ℝ}
    (hg : g ≠ 0) (hT : T ≠ 0) :
    baselineDSMC ρ T f_ideal g (x + μ_x) x_d x_d_next -
        baselineDSMC ρ T f g x x_d x_d_next =
      ((ρ - 1) * μ_x - (f_ideal - f) * T) / (g * T) := by
  rw [baselineDSMC_def, baselineDSMC_def]
  have hgT : g * T ≠ 0 := mul_ne_zero hg hT
  field_simp [hgT]
  ring

end ScalarDSMC

/-! ### MIMO forward-Euler affine discrete plant -/

section MimoDSMC

variable {n : Type*} [Fintype n]

/-- One step of a multi-input multi-output (MIMO) forward-Euler discretized control-affine plant:
$x_{i+1} = x_i + T f + T G u$. -/
def mimoEulerAffineStep (T : ℝ) (f : n → ℝ) (G : Matrix n n ℝ) (x u : n → ℝ) : n → ℝ :=
  x + T • f + T • (G *ᵥ u)

/-- Definitional unfolding of `SlidingMode.mimoEulerAffineStep`. -/
theorem mimoEulerAffineStep_def (T : ℝ) (f : n → ℝ) (G : Matrix n n ℝ) (x u : n → ℝ) :
    mimoEulerAffineStep T f G x u = x + T • f + T • (G *ᵥ u) := rfl

section MimoControl

variable [DecidableEq n]

/-- Baseline MIMO discrete-time sliding mode control law for a nonsingular input matrix `G` and
sampling period `T`. -/
noncomputable def mimoBaselineDSMC (ρ T : ℝ) (f : n → ℝ) (G : Matrix n n ℝ)
    (x x_d x_d_next : n → ℝ) : n → ℝ :=
  T⁻¹ • (G⁻¹ *ᵥ ((ρ - 1) • x - ρ • x_d - T • f + x_d_next))

/-- Definitional unfolding of `SlidingMode.mimoBaselineDSMC`. -/
theorem mimoBaselineDSMC_def (ρ T : ℝ) (f : n → ℝ) (G : Matrix n n ℝ)
    (x x_d x_d_next : n → ℝ) :
    mimoBaselineDSMC ρ T f G x x_d x_d_next =
      T⁻¹ • (G⁻¹ *ᵥ ((ρ - 1) • x - ρ • x_d - T • f + x_d_next)) := rfl

/-- Closed-loop one-step MIMO tracking error under `mimoBaselineDSMC`: whenever `IsUnit G.det`
and `T ≠ 0`, the tracking error contracts componentwise by `ρ`. -/
theorem mimoEulerAffineStep_baselineDSMC_sub_eq {ρ T : ℝ} {f : n → ℝ} {G : Matrix n n ℝ}
    {x x_d x_d_next : n → ℝ} (hG : IsUnit G.det) (hT : T ≠ 0) :
    mimoEulerAffineStep T f G x (mimoBaselineDSMC ρ T f G x x_d x_d_next) - x_d_next =
      ρ • (x - x_d) := by
  rw [mimoEulerAffineStep_def, mimoBaselineDSMC_def]
  rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hT, one_smul,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hG, Matrix.one_mulVec]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end MimoControl

end MimoDSMC

/-! ### Uncertain multiplicative and additive Euler plants -/

section UncertainPlants

/-- One step of a scalar forward-Euler affine plant with multiplicative drift uncertainty `β` and
input disturbance `δ`: $x_{i+1} = x_i + T (\beta f) + T g (u + \delta)$. -/
def multiplicativeEulerStep (T β f g x u δ : ℝ) : ℝ :=
  x + T * (β * f) + T * g * (u + δ)

/-- Definitional unfolding of `SlidingMode.multiplicativeEulerStep`. -/
theorem multiplicativeEulerStep_def (T β f g x u δ : ℝ) :
    multiplicativeEulerStep T β f g x u δ = x + T * (β * f) + T * g * (u + δ) := rfl

/-- One step of a scalar forward-Euler affine plant with additive drift uncertainty `α` and input
disturbance `δ`: $x_{i+1} = x_i + T (f + \alpha) + T g (u + \delta)$. -/
def additiveEulerStep (T α f g x u δ : ℝ) : ℝ :=
  x + T * (f + α) + T * g * (u + δ)

/-- Definitional unfolding of `SlidingMode.additiveEulerStep`. -/
theorem additiveEulerStep_def (T α f g x u δ : ℝ) :
    additiveEulerStep T α f g x u δ = x + T * (f + α) + T * g * (u + δ) := rfl

/-- Adaptive modified DSMC input using the multiplicative drift estimate `βHat`. -/
noncomputable def multiplicativeAdaptiveDSMC (ρ T f g βHat μ x x_d x_d_next : ℝ) : ℝ :=
  modifiedDSMC ρ T (βHat * f) g μ x x_d x_d_next

/-- Definitional unfolding of `SlidingMode.multiplicativeAdaptiveDSMC`. -/
theorem multiplicativeAdaptiveDSMC_def (ρ T f g βHat μ x x_d x_d_next : ℝ) :
    multiplicativeAdaptiveDSMC ρ T f g βHat μ x x_d x_d_next =
      modifiedDSMC ρ T (βHat * f) g μ x x_d x_d_next := rfl

/-- Adaptive modified DSMC input using the additive drift estimate `αHat`. -/
noncomputable def additiveAdaptiveDSMC (ρ T f g αHat μ x x_d x_d_next : ℝ) : ℝ :=
  modifiedDSMC ρ T (f + αHat) g μ x x_d x_d_next

/-- Definitional unfolding of `SlidingMode.additiveAdaptiveDSMC`. -/
theorem additiveAdaptiveDSMC_def (ρ T f g αHat μ x x_d x_d_next : ℝ) :
    additiveAdaptiveDSMC ρ T f g αHat μ x x_d x_d_next =
      modifiedDSMC ρ T (f + αHat) g μ x x_d x_d_next := rfl

/-- Every multiplicative drift uncertainty `β` is equivalent to an additive drift uncertainty
`(β - 1) * f`. -/
theorem multiplicativeEulerStep_eq_additiveEulerStep (T β f g x u δ : ℝ) :
    multiplicativeEulerStep T β f g x u δ =
      additiveEulerStep T ((β - 1) * f) f g x u δ := by
  rw [multiplicativeEulerStep_def, additiveEulerStep_def]
  ring

/-- Whenever `f ≠ 0`, every additive drift uncertainty `α` is equivalent to a multiplicative drift
uncertainty `1 + α / f`. -/
theorem additiveEulerStep_eq_multiplicativeEulerStep {T α f g x u δ : ℝ} (hf : f ≠ 0) :
    additiveEulerStep T α f g x u δ =
      multiplicativeEulerStep T (1 + α / f) f g x u δ := by
  rw [additiveEulerStep_def, multiplicativeEulerStep_def]
  field_simp [hf]

/-- Closed-loop one-step sliding error for a disturbance-free (`δ = 0`) multiplicative uncertain
plant under `multiplicativeAdaptiveDSMC`. -/
theorem multiplicativeEulerStep_adaptive_sub_eq {ρ T β βHat f g μ x x_d x_d_next : ℝ}
    (hg : g ≠ 0) (hT : T ≠ 0) :
    multiplicativeEulerStep T β f g x
        (multiplicativeAdaptiveDSMC ρ T f g βHat μ x x_d x_d_next) 0 - x_d_next =
      (ρ - g * T * μ) * (x - x_d) + T * (β - βHat) * f := by
  have hmod := eulerAffineStep_modifiedDSMC_sub_eq (ρ := ρ) (T := T) (f := βHat * f) (g := g)
    (μ := μ) (x := x) (x_d := x_d) (x_d_next := x_d_next) hg hT
  rw [eulerAffineStep_def] at hmod
  rw [multiplicativeEulerStep_def, multiplicativeAdaptiveDSMC_def]
  linarith

/-- Closed-loop one-step sliding error for a disturbance-free (`δ = 0`) additive uncertain plant
under `additiveAdaptiveDSMC`. -/
theorem additiveEulerStep_adaptive_sub_eq {ρ T α αHat f g μ x x_d x_d_next : ℝ}
    (hg : g ≠ 0) (hT : T ≠ 0) :
    additiveEulerStep T α f g x
        (additiveAdaptiveDSMC ρ T f g αHat μ x x_d x_d_next) 0 - x_d_next =
      (ρ - g * T * μ) * (x - x_d) + T * (α - αHat) := by
  have hmod := eulerAffineStep_modifiedDSMC_sub_eq (ρ := ρ) (T := T) (f := f + αHat) (g := g)
    (μ := μ) (x := x) (x_d := x_d) (x_d_next := x_d_next) hg hT
  rw [eulerAffineStep_def] at hmod
  rw [additiveEulerStep_def, additiveAdaptiveDSMC_def]
  linarith

/-- Exact nominal recovery for the multiplicative uncertain plant when the estimate `βHat` matches
the true parameter `β`. -/
theorem multiplicativeEulerStep_adaptive_sub_eq_nominal {ρ T β f g μ x x_d x_d_next : ℝ}
    (hg : g ≠ 0) (hT : T ≠ 0) :
    multiplicativeEulerStep T β f g x
        (multiplicativeAdaptiveDSMC ρ T f g β μ x x_d x_d_next) 0 - x_d_next =
      (ρ - g * T * μ) * (x - x_d) := by
  rw [multiplicativeEulerStep_adaptive_sub_eq hg hT]
  ring

/-- Exact nominal recovery for the additive uncertain plant when the estimate `αHat` matches the
true parameter `α`. -/
theorem additiveEulerStep_adaptive_sub_eq_nominal {ρ T α f g μ x x_d x_d_next : ℝ}
    (hg : g ≠ 0) (hT : T ≠ 0) :
    additiveEulerStep T α f g x
        (additiveAdaptiveDSMC ρ T f g α μ x x_d x_d_next) 0 - x_d_next =
      (ρ - g * T * μ) * (x - x_d) := by
  rw [additiveEulerStep_adaptive_sub_eq hg hT]
  ring

end UncertainPlants

end SlidingMode
