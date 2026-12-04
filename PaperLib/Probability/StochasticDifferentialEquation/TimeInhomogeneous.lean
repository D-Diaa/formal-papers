module

public import PaperLib.Probability.StochasticDifferentialEquation.MultidimLipschitz

/-!
# Time-Inhomogeneous Multivariate Itô SDEs: Coefficient Regimes and Adaptive Time-Stepping

Canonical definitions and structural estimates for time-inhomogeneous multivariate Itô stochastic
differential equations driven by continuous filtered pre-Brownian motions
$W = (W^{(1)}, \dots, W^{(m)})$ on a filtered probability space
$(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, P)$:
$$dX_t = b(X_t, t)\,dt + \sigma(X_t, t)\,dW_t, \qquad X_0 = \xi_0,$$
with matrix-valued dispersion
$\sigma : \mathbb{R}^d \times \mathbb{R}_{\ge 0} \to \mathbb{R}^{d \times m}$ measured in the
Frobenius norm, together with global Lipschitz, linear growth, and adaptive time-stepping
conditions on finite time horizons $[0, T]$.

All results are proved under standard Lean axioms.

## Main declarations

- Time-inhomogeneous strong $L^2$ solutions: `ProbabilityTheory.IsTimeInhomogItoSDESolution`
  (`_def`, `_iff`), projections (`isVectorMultiItoProcess`, `stronglyMeasurable_init`,
  `memLp_init`, `isStronglyPredictable`, `ae_continuous`, `memLp`, `zero_ae_eq`,
  `brownianIntegrable_drift`, `brownianIntegrable_diff`, `isVectorMultiItoProcess_sub_init`), and
  time-homogeneous bridges (`isTimeInhomogItoSDESolution_of_timeHomog`,
  `isTimeInhomogItoSDESolution_of_timeHomog_cols`).
- Global Lipschitz and linear growth regimes: `ProbabilityTheory.IsGloballyLipschitzSDECoeff`
  (`_def`, `_iff`, `.lip_pos`, `.drift_lip`, `.diff_lip`,
  `.sum_norm_matrixColVec_sub_sq_le`, `.mono_T`, `.mono_L`),
  `ProbabilityTheory.HasLinearGrowthSDECoeff` (`_def`, `_iff`, `.const_pos`,
  `.drift_norm_sq_le`, `.diff_norm_sq_le`, `.mono_T`, `.mono_K`), and the Lipschitz-to-growth
  implications `hasLinearGrowthSDECoeff_of_lipschitz_bdd_zero_explicit` and
  `hasLinearGrowthSDECoeff_of_lipschitz_bdd_zero`.
- Adaptive time-stepping conditions: `ProbabilityTheory.HasAdaptiveTimeStepDriftBound` (`_def`,
  `_iff`, `.continuous_step`, `.step_pos`, `.alpha_pos`, `.beta_pos`, `.drift_bound`, `.of_le`,
  `.mono_T`, `.mono_params`, `.one_sided_linear_growth`, `.of_rescaled`),
  `ProbabilityTheory.HasPolyLowerBoundTimeStep` (`_def`, `_iff`, `.a_pos`, `.b_pos`, `.q_pos`,
  `.lower_bound`, `.step_pos`, `.of_ge`), and `ProbabilityTheory.IsRescaledAdaptiveTimeStep`
  (`_def`, `_iff`, `.horizon_pos`, `.scale_pos`, `.lower_bound`, `.upper_bound`,
  `.le_scale_horizon`, `.le_step`, `.step_pos`, `isRescaledAdaptiveTimeStep_mul_min`,
  `isRescaledAdaptiveTimeStep_const`).
- Non-vacuity and sharpness witnesses: `isGloballyLipschitzSDECoeff_linear_fin_two`,
  `hasLinearGrowthSDECoeff_linear_fin_two`, `not_isGloballyLipschitzSDECoeff_quadraticDrift`,
  `not_hasLinearGrowthSDECoeff_quadraticDrift`, `hasPolyLowerBoundTimeStep_inv_one_add_norm`,
  and `hasAdaptiveTimeStepDriftBound_dissipativeQuadratic`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace Matrix.Norms.Frobenius

namespace ProbabilityTheory

/-! ### 1. Time-Inhomogeneous Multivariate Itô SDE Solutions -/

section TimeInhomogSDESolution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d m : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
  {b : EuclideanSpace ℝ (Fin d) → ℝ≥0 → EuclideanSpace ℝ (Fin d)}
  {σ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Matrix (Fin d) (Fin m) ℝ}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {X₀ : Ω → EuclideanSpace ℝ (Fin d)}

/-- `IsTimeInhomogItoSDESolution ℱ W P hW b σ X X₀` states that
`X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)` is a strong $L^2$ solution of the time-inhomogeneous
Itô SDE $dX_t = b(X_t, t)\,dt + \sigma(X_t, t)\,dW_t$, $X_0 = X_0$. -/
@[expose] def IsTimeInhomogItoSDESolution (ℱ : Filtration ℝ≥0 mΩ)
    (W : Fin m → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P)
    (b : EuclideanSpace ℝ (Fin d) → ℝ≥0 → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Matrix (Fin d) (Fin m) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (X₀ : Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsVectorMultiItoProcess ℱ W P hW X X₀
    (fun s ω ↦ b (X s ω) s) (fun j s ω ↦ matrixColVec (σ (X s ω) s) j)

/-- Definitional unfolding of `ProbabilityTheory.IsTimeInhomogItoSDESolution`. -/
theorem isTimeInhomogItoSDESolution_def (ℱ : Filtration ℝ≥0 mΩ)
    (W : Fin m → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P)
    (b : EuclideanSpace ℝ (Fin d) → ℝ≥0 → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Matrix (Fin d) (Fin m) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (X₀ : Ω → EuclideanSpace ℝ (Fin d)) :
    IsTimeInhomogItoSDESolution ℱ W P hW b σ X X₀ =
      IsVectorMultiItoProcess ℱ W P hW X X₀
        (fun s ω ↦ b (X s ω) s) (fun j s ω ↦ matrixColVec (σ (X s ω) s) j) := rfl

/-- Characterization of `ProbabilityTheory.IsTimeInhomogItoSDESolution`. -/
@[simp, grind =] theorem isTimeInhomogItoSDESolution_iff :
    IsTimeInhomogItoSDESolution ℱ W P hW b σ X X₀ ↔
      IsVectorMultiItoProcess ℱ W P hW X X₀
        (fun s ω ↦ b (X s ω) s) (fun j s ω ↦ matrixColVec (σ (X s ω) s) j) := Iff.rfl

section Projections

variable (hX : IsTimeInhomogItoSDESolution ℱ W P hW b σ X X₀)
include hX

/-- Extract the underlying `IsVectorMultiItoProcess` from `IsTimeInhomogItoSDESolution`. -/
theorem IsTimeInhomogItoSDESolution.isVectorMultiItoProcess :
    IsVectorMultiItoProcess ℱ W P hW X X₀
      (fun s ω ↦ b (X s ω) s) (fun j s ω ↦ matrixColVec (σ (X s ω) s) j) := hX

/-- Initial condition `X₀` of a time-inhomogeneous Itô SDE solution is `ℱ 0`-strongly
measurable. -/
theorem IsTimeInhomogItoSDESolution.stronglyMeasurable_init : StronglyMeasurable[ℱ 0] X₀ :=
  hX.isVectorMultiItoProcess.stronglyMeasurable_init

/-- Initial condition `X₀` of a time-inhomogeneous Itô SDE solution belongs to `L²(P)`. -/
theorem IsTimeInhomogItoSDESolution.memLp_init : MemLp X₀ 2 P :=
  hX.isVectorMultiItoProcess.memLp_init

/-- Solution process `X` of a time-inhomogeneous Itô SDE is strongly predictable. -/
theorem IsTimeInhomogItoSDESolution.isStronglyPredictable : IsStronglyPredictable ℱ X :=
  hX.isVectorMultiItoProcess.isStronglyPredictable

/-- Almost every sample path `t ↦ X t ω` of a time-inhomogeneous Itô SDE solution is
continuous. -/
theorem IsTimeInhomogItoSDESolution.ae_continuous :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := hX.isVectorMultiItoProcess.ae_continuous

/-- At every time `t : ℝ≥0`, `X t` belongs to `L²(P; EuclideanSpace ℝ (Fin d))`. -/
theorem IsTimeInhomogItoSDESolution.memLp (t : ℝ≥0) : MemLp (X t) 2 P :=
  hX.isVectorMultiItoProcess.memLp t

/-- At `t = 0`, `X 0 =ᵐ[P] X₀` in `EuclideanSpace ℝ (Fin d)`. -/
theorem IsTimeInhomogItoSDESolution.zero_ae_eq
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) : X 0 =ᵐ[P] X₀ :=
  hX.isVectorMultiItoProcess.zero_ae_eq hW_cont

/-- Every coordinate of the drift `s, ω ↦ b (X s ω) s` is `BrownianIntegrable ℱ P`. -/
theorem IsTimeInhomogItoSDESolution.brownianIntegrable_drift (i : Fin d) :
    BrownianIntegrable ℱ P (fun s ω ↦ (b (X s ω) s).ofLp i) := (hX i).brownianIntegrable_drift

/-- Every coordinate of the `j`-th diffusion column `s, ω ↦ matrixColVec (σ (X s ω) s) j` is
`BrownianIntegrable ℱ P`. -/
theorem IsTimeInhomogItoSDESolution.brownianIntegrable_diff (j : Fin m) (i : Fin d) :
    BrownianIntegrable ℱ P (fun s ω ↦ (matrixColVec (σ (X s ω) s) j).ofLp i) :=
  (hX i).brownianIntegrable_diff j

/-- The shifted process `t, ω ↦ X t ω - X₀ ω` is a vector $L^2$ multi-Brownian Itô process
with zero initial condition and the same drift and dispersion coefficients. -/
theorem IsTimeInhomogItoSDESolution.isVectorMultiItoProcess_sub_init :
    IsVectorMultiItoProcess ℱ W P hW (fun t ω ↦ X t ω - X₀ ω) 0
      (fun s ω ↦ b (X s ω) s) (fun j s ω ↦ matrixColVec (σ (X s ω) s) j) := by
  intro i
  rw [isMultiItoProcess_iff]
  refine ⟨stronglyMeasurable_const,
    ((hX i).memLp_init.sub (hX i).memLp_init).ae_eq (.of_forall fun _ ↦ sub_self _),
    (hX i).isStronglyPredictable_X.sub (StronglyAdapted.isStronglyPredictable_of_continuous
      (ℱ := ℱ) (fun t ↦ (hX i).stronglyMeasurable_init.mono (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t)))
      (fun _ ↦ continuous_const)),
    (hX i).ae_continuous_X.mono fun _ hω ↦ hω.sub continuous_const,
    fun t ↦ ((hX i).memLp_X t).sub (hX i).memLp_init,
    (hX i).brownianIntegrable_drift, (hX i).brownianIntegrable_diff,
    fun t ↦ ((hX i).ae_eq t).mono fun ω hω ↦ by
      simp only [Pi.zero_apply, WithLp.ofLp_zero, WithLp.ofLp_sub, Pi.sub_apply, zero_add]
      have hω' := hω
      dsimp only at hω'
      rw [hω']
      ring⟩

end Projections

/-- A time-homogeneous strong $L^2$ SDE solution with matrix dispersion `σ` is a
time-inhomogeneous strong $L^2$ SDE solution with time-independent coefficients. -/
theorem isTimeInhomogItoSDESolution_of_timeHomog
    {b₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ₀ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    (hX : IsMultidimItoSDESolution ℱ W P hW b₀ (fun j x ↦ matrixColVec (σ₀ x) j) X X₀) :
    IsTimeInhomogItoSDESolution ℱ W P hW (fun x _ ↦ b₀ x) (fun x _ ↦ σ₀ x) X X₀ := hX

/-- A time-homogeneous strong $L^2$ SDE solution with column-family dispersion `σ₀` is a
time-inhomogeneous strong $L^2$ SDE solution whose dispersion matrix has columns `σ₀ j x`. -/
theorem isTimeInhomogItoSDESolution_of_timeHomog_cols
    {b₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ₀ : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hX : IsMultidimItoSDESolution ℱ W P hW b₀ σ₀ X X₀) :
    IsTimeInhomogItoSDESolution ℱ W P hW (fun x _ ↦ b₀ x)
      (fun x _ ↦ Matrix.of fun i j ↦ (σ₀ j x).ofLp i) X X₀ := by
  rw [isTimeInhomogItoSDESolution_iff]
  have hcol : ∀ (j : Fin m) (x : EuclideanSpace ℝ (Fin d)),
      matrixColVec (Matrix.of fun i k ↦ (σ₀ k x).ofLp i) j = σ₀ j x := by
    intro j x
    ext i
    simp [matrixColVec_apply]
  simpa only [hcol] using hX.isVectorMultiItoProcess

end TimeInhomogSDESolution

/-! ### 2. Global Lipschitz and Linear Growth Coefficient Conditions -/

section CoeffConditions

variable {d m : ℕ} {T L K : ℝ}
  {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
  {σ : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}

/-- `IsGloballyLipschitzSDECoeff T L b σ` states that `L > 0` and the time-inhomogeneous drift `b`
and matrix-valued dispersion `σ` (in the Frobenius norm) satisfy the joint global Lipschitz bound
`‖b h t - b h' t‖ + ‖σ h t - σ h' t‖ ≤ L * ‖h - h'‖` uniformly for `t ∈ [0, T]`. -/
@[expose] def IsGloballyLipschitzSDECoeff {d m : ℕ} (T L : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ) : Prop :=
  0 < L ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ h h' : EuclideanSpace ℝ (Fin d),
    ‖b h t - b h' t‖ + ‖σ h t - σ h' t‖ ≤ L * ‖h - h'‖

/-- Definitional unfolding of `ProbabilityTheory.IsGloballyLipschitzSDECoeff`. -/
theorem isGloballyLipschitzSDECoeff_def (T L : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ) :
    IsGloballyLipschitzSDECoeff T L b σ =
      (0 < L ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ h h' : EuclideanSpace ℝ (Fin d),
        ‖b h t - b h' t‖ + ‖σ h t - σ h' t‖ ≤ L * ‖h - h'‖) := rfl

/-- Characterization of `ProbabilityTheory.IsGloballyLipschitzSDECoeff`. -/
@[simp, grind =] theorem isGloballyLipschitzSDECoeff_iff :
    IsGloballyLipschitzSDECoeff T L b σ ↔
      (0 < L ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ h h' : EuclideanSpace ℝ (Fin d),
        ‖b h t - b h' t‖ + ‖σ h t - σ h' t‖ ≤ L * ‖h - h'‖) := Iff.rfl

/-- Positivity of the Lipschitz constant in `IsGloballyLipschitzSDECoeff`. -/
theorem IsGloballyLipschitzSDECoeff.lip_pos (h : IsGloballyLipschitzSDECoeff T L b σ) : 0 < L :=
  h.1

/-- Drift Lipschitz bound extracted from `IsGloballyLipschitzSDECoeff`. -/
theorem IsGloballyLipschitzSDECoeff.drift_lip (h : IsGloballyLipschitzSDECoeff T L b σ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖b x t - b y t‖ ≤ L * ‖x - y‖ :=
  le_trans (le_add_of_nonneg_right (norm_nonneg _)) (h.2 t ht x y)

/-- Frobenius dispersion Lipschitz bound extracted from `IsGloballyLipschitzSDECoeff`. -/
theorem IsGloballyLipschitzSDECoeff.diff_lip (h : IsGloballyLipschitzSDECoeff T L b σ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖σ x t - σ y t‖ ≤ L * ‖x - y‖ :=
  le_trans (le_add_of_nonneg_left (norm_nonneg _)) (h.2 t ht x y)

/-- Sum of squared column-wise dispersion differences bounded via the Frobenius Lipschitz
constant. -/
theorem IsGloballyLipschitzSDECoeff.sum_norm_matrixColVec_sub_sq_le
    (h : IsGloballyLipschitzSDECoeff T L b σ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin m, ‖matrixColVec (σ x t) j - matrixColVec (σ y t) j‖ ^ 2 ≤
      L ^ 2 * ‖x - y‖ ^ 2 :=
  sum_norm_matrixColVec_sub_sq_le_of_frobenius_lip (h.diff_lip ht) x y

/-- Monotonicity of `IsGloballyLipschitzSDECoeff` under shrinking the time horizon `T`. -/
theorem IsGloballyLipschitzSDECoeff.mono_T (h : IsGloballyLipschitzSDECoeff T L b σ)
    {T' : ℝ} (hT' : T' ≤ T) : IsGloballyLipschitzSDECoeff T' L b σ :=
  ⟨h.1, fun t ht ↦ h.2 t ⟨ht.1, ht.2.trans hT'⟩⟩

/-- Monotonicity of `IsGloballyLipschitzSDECoeff` under enlarging the Lipschitz constant `L`. -/
theorem IsGloballyLipschitzSDECoeff.mono_L (h : IsGloballyLipschitzSDECoeff T L b σ)
    {L' : ℝ} (hL' : L ≤ L') : IsGloballyLipschitzSDECoeff T L' b σ :=
  ⟨h.1.trans_le hL', fun t ht x y ↦
    (h.2 t ht x y).trans (mul_le_mul_of_nonneg_right hL' (norm_nonneg _))⟩

/-- `HasLinearGrowthSDECoeff T K b σ` states that `K > 0` and the time-inhomogeneous drift `b`
and matrix-valued dispersion `σ` (in the Frobenius norm) satisfy the quadratic linear-growth bound
`‖b h t‖ ^ 2 + ‖σ h t‖ ^ 2 ≤ K * (1 + ‖h‖ ^ 2)` uniformly for `t ∈ [0, T]`. -/
@[expose] def HasLinearGrowthSDECoeff {d m : ℕ} (T K : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ) : Prop :=
  0 < K ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ h : EuclideanSpace ℝ (Fin d),
    ‖b h t‖ ^ 2 + ‖σ h t‖ ^ 2 ≤ K * (1 + ‖h‖ ^ 2)

/-- Definitional unfolding of `ProbabilityTheory.HasLinearGrowthSDECoeff`. -/
theorem hasLinearGrowthSDECoeff_def (T K : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ) :
    HasLinearGrowthSDECoeff T K b σ =
      (0 < K ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ h : EuclideanSpace ℝ (Fin d),
        ‖b h t‖ ^ 2 + ‖σ h t‖ ^ 2 ≤ K * (1 + ‖h‖ ^ 2)) := rfl

/-- Characterization of `ProbabilityTheory.HasLinearGrowthSDECoeff`. -/
@[simp, grind =] theorem hasLinearGrowthSDECoeff_iff :
    HasLinearGrowthSDECoeff T K b σ ↔
      (0 < K ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ h : EuclideanSpace ℝ (Fin d),
        ‖b h t‖ ^ 2 + ‖σ h t‖ ^ 2 ≤ K * (1 + ‖h‖ ^ 2)) := Iff.rfl

/-- Positivity of the growth constant in `HasLinearGrowthSDECoeff`. -/
theorem HasLinearGrowthSDECoeff.const_pos (h : HasLinearGrowthSDECoeff T K b σ) : 0 < K := h.1

/-- Drift squared-norm growth bound extracted from `HasLinearGrowthSDECoeff`. -/
theorem HasLinearGrowthSDECoeff.drift_norm_sq_le (h : HasLinearGrowthSDECoeff T K b σ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x : EuclideanSpace ℝ (Fin d)) :
    ‖b x t‖ ^ 2 ≤ K * (1 + ‖x‖ ^ 2) :=
  le_trans (le_add_of_nonneg_right (sq_nonneg _)) (h.2 t ht x)

/-- Dispersion squared Frobenius norm growth bound extracted from `HasLinearGrowthSDECoeff`. -/
theorem HasLinearGrowthSDECoeff.diff_norm_sq_le (h : HasLinearGrowthSDECoeff T K b σ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x : EuclideanSpace ℝ (Fin d)) :
    ‖σ x t‖ ^ 2 ≤ K * (1 + ‖x‖ ^ 2) :=
  le_trans (le_add_of_nonneg_left (sq_nonneg _)) (h.2 t ht x)

/-- Monotonicity of `HasLinearGrowthSDECoeff` under shrinking the time horizon `T`. -/
theorem HasLinearGrowthSDECoeff.mono_T (h : HasLinearGrowthSDECoeff T K b σ)
    {T' : ℝ} (hT' : T' ≤ T) : HasLinearGrowthSDECoeff T' K b σ :=
  ⟨h.1, fun t ht ↦ h.2 t ⟨ht.1, ht.2.trans hT'⟩⟩

/-- Monotonicity of `HasLinearGrowthSDECoeff` under enlarging the growth constant `K`. -/
theorem HasLinearGrowthSDECoeff.mono_K (h : HasLinearGrowthSDECoeff T K b σ)
    {K' : ℝ} (hK' : K ≤ K') : HasLinearGrowthSDECoeff T K' b σ :=
  ⟨h.1.trans_le hK', fun t ht x ↦
    (h.2 t ht x).trans (mul_le_mul_of_nonneg_right hK' (by positivity))⟩

/-- Quantitative Lipschitz-to-linear-growth bound: globally `L`-Lipschitz SDE coefficients whose
values at the origin are uniformly bounded on `[0, T]` by `C_b` and `C_σ` satisfy
`HasLinearGrowthSDECoeff` with explicit constant `2 * (L ^ 2 + C_b ^ 2 + C_σ ^ 2)`. -/
theorem hasLinearGrowthSDECoeff_of_lipschitz_bdd_zero_explicit
    (hlip : IsGloballyLipschitzSDECoeff T L b σ) {C_b C_σ : ℝ}
    (h0 : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖b 0 t‖ ≤ C_b ∧ ‖σ 0 t‖ ≤ C_σ) :
    HasLinearGrowthSDECoeff T (2 * (L ^ 2 + C_b ^ 2 + C_σ ^ 2)) b σ := by
  refine ⟨by nlinarith [hlip.lip_pos, sq_nonneg C_b, sq_nonneg C_σ], fun t ht h ↦ ?_⟩
  have hL : ‖b h t - b 0 t‖ + ‖σ h t - σ 0 t‖ ≤ L * ‖h‖ := by
    simpa only [sub_zero] using hlip.2 t ht h 0
  have hb_tri : ‖b h t‖ ≤ ‖b h t - b 0 t‖ + C_b := by
    have h1 : ‖b h t‖ ≤ ‖b h t - b 0 t‖ + ‖b 0 t‖ := by
      simpa only [sub_add_cancel] using norm_add_le (b h t - b 0 t) (b 0 t)
    linarith [(h0 t ht).1]
  have hσ_tri : ‖σ h t‖ ≤ ‖σ h t - σ 0 t‖ + C_σ := by
    have h1 : ‖σ h t‖ ≤ ‖σ h t - σ 0 t‖ + ‖σ 0 t‖ := by
      simpa only [sub_add_cancel] using norm_add_le (σ h t - σ 0 t) (σ 0 t)
    linarith [(h0 t ht).2]
  have hb_sq : ‖b h t‖ ^ 2 ≤ 2 * ‖b h t - b 0 t‖ ^ 2 + 2 * C_b ^ 2 := by
    nlinarith [norm_nonneg (b h t), sq_nonneg (‖b h t - b 0 t‖ - C_b)]
  have hσ_sq : ‖σ h t‖ ^ 2 ≤ 2 * ‖σ h t - σ 0 t‖ ^ 2 + 2 * C_σ ^ 2 := by
    nlinarith [norm_nonneg (σ h t), sq_nonneg (‖σ h t - σ 0 t‖ - C_σ)]
  have hsum_sq : ‖b h t - b 0 t‖ ^ 2 + ‖σ h t - σ 0 t‖ ^ 2 ≤ L ^ 2 * ‖h‖ ^ 2 := by
    have hu : 0 ≤ ‖b h t - b 0 t‖ := norm_nonneg _
    have hv : 0 ≤ ‖σ h t - σ 0 t‖ := norm_nonneg _
    have hsq : (‖b h t - b 0 t‖ + ‖σ h t - σ 0 t‖) ^ 2 ≤ (L * ‖h‖) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg hu hv) hL 2
    nlinarith [mul_nonneg hu hv]
  nlinarith [sq_nonneg L, sq_nonneg C_b, sq_nonneg C_σ, sq_nonneg ‖h‖]

/-- Globally Lipschitz time-inhomogeneous SDE coefficients whose values at the origin are
uniformly bounded on `[0, T]` satisfy the linear growth condition for some `K > 0`. -/
theorem hasLinearGrowthSDECoeff_of_lipschitz_bdd_zero
    (hlip : IsGloballyLipschitzSDECoeff T L b σ)
    (h0 : ∃ C_b C_σ : ℝ, 0 ≤ C_b ∧ 0 ≤ C_σ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ‖b 0 t‖ ≤ C_b ∧ ‖σ 0 t‖ ≤ C_σ) :
    ∃ K > 0, HasLinearGrowthSDECoeff T K b σ := by
  rcases h0 with ⟨C_b, C_σ, _, _, hbound⟩
  have hlg := hasLinearGrowthSDECoeff_of_lipschitz_bdd_zero_explicit hlip hbound
  exact ⟨_, hlg.const_pos, hlg⟩

end CoeffConditions

/-! ### 3. Adaptive Time-Stepping Drift and Scaling Conditions -/

section AdaptiveTimeStep

variable {d : ℕ} {T α β a b_c q ε : ℝ}
  {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
  {δ δ' δ_eps : EuclideanSpace ℝ (Fin d) → ℝ}

/-- `HasAdaptiveTimeStepDriftBound T α β b δ` states that the state-dependent time-step function
`δ : ℝ^d → ℝ` is continuous and strictly positive, `α > 0`, `β > 0`, and for all `t ∈ [0, T]`
and `h ∈ ℝ^d`, the explicit Euler drift quadratic form satisfies
`⟪h, b h t⟫_ℝ + (1 / 2) * δ h * ‖b h t‖ ^ 2 ≤ α * ‖h‖ ^ 2 + β`. -/
@[expose] def HasAdaptiveTimeStepDriftBound {d : ℕ} (T α β : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Continuous δ ∧ (∀ h, 0 < δ h) ∧ 0 < α ∧ 0 < β ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ h : EuclideanSpace ℝ (Fin d),
      ⟪h, b h t⟫_ℝ + (1 / 2 : ℝ) * δ h * ‖b h t‖ ^ 2 ≤ α * ‖h‖ ^ 2 + β

/-- Definitional unfolding of `ProbabilityTheory.HasAdaptiveTimeStepDriftBound`. -/
theorem hasAdaptiveTimeStepDriftBound_def (T α β : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasAdaptiveTimeStepDriftBound T α β b δ =
      (Continuous δ ∧ (∀ h, 0 < δ h) ∧ 0 < α ∧ 0 < β ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ h : EuclideanSpace ℝ (Fin d),
          ⟪h, b h t⟫_ℝ + (1 / 2 : ℝ) * δ h * ‖b h t‖ ^ 2 ≤ α * ‖h‖ ^ 2 + β) := rfl

/-- Characterization of `ProbabilityTheory.HasAdaptiveTimeStepDriftBound`. -/
@[simp, grind =] theorem hasAdaptiveTimeStepDriftBound_iff :
    HasAdaptiveTimeStepDriftBound T α β b δ ↔
      (Continuous δ ∧ (∀ h, 0 < δ h) ∧ 0 < α ∧ 0 < β ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ h : EuclideanSpace ℝ (Fin d),
          ⟪h, b h t⟫_ℝ + (1 / 2 : ℝ) * δ h * ‖b h t‖ ^ 2 ≤ α * ‖h‖ ^ 2 + β) := Iff.rfl

/-- Continuity of the adaptive step-size function in `HasAdaptiveTimeStepDriftBound`. -/
theorem HasAdaptiveTimeStepDriftBound.continuous_step
    (h : HasAdaptiveTimeStepDriftBound T α β b δ) : Continuous δ := h.1

/-- Strict positivity of the adaptive step-size function in `HasAdaptiveTimeStepDriftBound`. -/
theorem HasAdaptiveTimeStepDriftBound.step_pos
    (h : HasAdaptiveTimeStepDriftBound T α β b δ) (x : EuclideanSpace ℝ (Fin d)) : 0 < δ x :=
  h.2.1 x

/-- Positivity of `α` in `HasAdaptiveTimeStepDriftBound`. -/
theorem HasAdaptiveTimeStepDriftBound.alpha_pos
    (h : HasAdaptiveTimeStepDriftBound T α β b δ) : 0 < α := h.2.2.1

/-- Positivity of `β` in `HasAdaptiveTimeStepDriftBound`. -/
theorem HasAdaptiveTimeStepDriftBound.beta_pos
    (h : HasAdaptiveTimeStepDriftBound T α β b δ) : 0 < β := h.2.2.2.1

/-- The adaptive drift inequality extracted from `HasAdaptiveTimeStepDriftBound`. -/
theorem HasAdaptiveTimeStepDriftBound.drift_bound
    (h : HasAdaptiveTimeStepDriftBound T α β b δ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, b x t⟫_ℝ + (1 / 2 : ℝ) * δ x * ‖b x t‖ ^ 2 ≤ α * ‖x‖ ^ 2 + β :=
  h.2.2.2.2 t ht x

/-- Shrinking a continuous strictly positive step-size function preserves
`HasAdaptiveTimeStepDriftBound`. -/
theorem HasAdaptiveTimeStepDriftBound.of_le (h : HasAdaptiveTimeStepDriftBound T α β b δ)
    (hcont' : Continuous δ') (hpos' : ∀ x, 0 < δ' x) (hle : ∀ x, δ' x ≤ δ x) :
    HasAdaptiveTimeStepDriftBound T α β b δ' := by
  refine ⟨hcont', hpos', h.alpha_pos, h.beta_pos, fun t ht x ↦ ?_⟩
  have hstep : (1 / 2 : ℝ) * δ' x * ‖b x t‖ ^ 2 ≤ (1 / 2 : ℝ) * δ x * ‖b x t‖ ^ 2 := by
    have hcoeff : 0 ≤ (1 / 2 : ℝ) * ‖b x t‖ ^ 2 := by positivity
    nlinarith [hle x]
  linarith [h.drift_bound ht x]

/-- Monotonicity of `HasAdaptiveTimeStepDriftBound` under shrinking the time horizon `T`. -/
theorem HasAdaptiveTimeStepDriftBound.mono_T (h : HasAdaptiveTimeStepDriftBound T α β b δ)
    {T' : ℝ} (hT' : T' ≤ T) : HasAdaptiveTimeStepDriftBound T' α β b δ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun t ht ↦ h.2.2.2.2 t ⟨ht.1, ht.2.trans hT'⟩⟩

/-- Monotonicity of `HasAdaptiveTimeStepDriftBound` under enlarging `α` and `β`. -/
theorem HasAdaptiveTimeStepDriftBound.mono_params (h : HasAdaptiveTimeStepDriftBound T α β b δ)
    {α' β' : ℝ} (hα : α ≤ α') (hβ : β ≤ β') : HasAdaptiveTimeStepDriftBound T α' β' b δ := by
  refine ⟨h.1, h.2.1, h.alpha_pos.trans_le hα, h.beta_pos.trans_le hβ, fun t ht x ↦ ?_⟩
  have := h.drift_bound ht x
  nlinarith [sq_nonneg ‖x‖]

/-- Every drift satisfying `HasAdaptiveTimeStepDriftBound` satisfies the one-sided linear-growth
(coercivity) inequality `⟪x, b x t⟫_ℝ ≤ α * ‖x‖ ^ 2 + β`. -/
theorem HasAdaptiveTimeStepDriftBound.one_sided_linear_growth
    (h : HasAdaptiveTimeStepDriftBound T α β b δ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, b x t⟫_ℝ ≤ α * ‖x‖ ^ 2 + β := by
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * δ x * ‖b x t‖ ^ 2 := by
    have hpos := h.step_pos x
    positivity
  linarith [h.drift_bound ht x]

/-- `HasPolyLowerBoundTimeStep a b_c q δ` states that `a, b_c, q > 0` and the step-size function
`δ` is bounded below by the inverse polynomial `(a * ‖h‖ ^ q + b_c)⁻¹`. -/
@[expose] def HasPolyLowerBoundTimeStep {d : ℕ} (a b_c q : ℝ)
    (δ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < a ∧ 0 < b_c ∧ 0 < q ∧
    ∀ h : EuclideanSpace ℝ (Fin d), (a * ‖h‖ ^ q + b_c)⁻¹ ≤ δ h

/-- Definitional unfolding of `ProbabilityTheory.HasPolyLowerBoundTimeStep`. -/
theorem hasPolyLowerBoundTimeStep_def (a b_c q : ℝ)
    (δ : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasPolyLowerBoundTimeStep a b_c q δ =
      (0 < a ∧ 0 < b_c ∧ 0 < q ∧
        ∀ h : EuclideanSpace ℝ (Fin d), (a * ‖h‖ ^ q + b_c)⁻¹ ≤ δ h) := rfl

/-- Characterization of `ProbabilityTheory.HasPolyLowerBoundTimeStep`. -/
@[simp, grind =] theorem hasPolyLowerBoundTimeStep_iff :
    HasPolyLowerBoundTimeStep a b_c q δ ↔
      (0 < a ∧ 0 < b_c ∧ 0 < q ∧
        ∀ h : EuclideanSpace ℝ (Fin d), (a * ‖h‖ ^ q + b_c)⁻¹ ≤ δ h) := Iff.rfl

/-- Positivity of `a` in `HasPolyLowerBoundTimeStep`. -/
theorem HasPolyLowerBoundTimeStep.a_pos (h : HasPolyLowerBoundTimeStep a b_c q δ) : 0 < a := h.1

/-- Positivity of `b_c` in `HasPolyLowerBoundTimeStep`. -/
theorem HasPolyLowerBoundTimeStep.b_pos (h : HasPolyLowerBoundTimeStep a b_c q δ) : 0 < b_c :=
  h.2.1

/-- Positivity of the exponent `q` in `HasPolyLowerBoundTimeStep`. -/
theorem HasPolyLowerBoundTimeStep.q_pos (h : HasPolyLowerBoundTimeStep a b_c q δ) : 0 < q :=
  h.2.2.1

/-- Pointwise inverse-polynomial lower bound extracted from `HasPolyLowerBoundTimeStep`. -/
theorem HasPolyLowerBoundTimeStep.lower_bound (h : HasPolyLowerBoundTimeStep a b_c q δ)
    (x : EuclideanSpace ℝ (Fin d)) : (a * ‖x‖ ^ q + b_c)⁻¹ ≤ δ x := h.2.2.2 x

/-- Every step-size function satisfying `HasPolyLowerBoundTimeStep` is everywhere strictly
positive. -/
theorem HasPolyLowerBoundTimeStep.step_pos (h : HasPolyLowerBoundTimeStep a b_c q δ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < δ x := by
  have hden : 0 < a * ‖x‖ ^ q + b_c := by
    have ha := h.a_pos
    have hb := h.b_pos
    have hr : 0 ≤ ‖x‖ ^ q := Real.rpow_nonneg (norm_nonneg x) q
    nlinarith
  exact (inv_pos.mpr hden).trans_le (h.lower_bound x)

/-- Pointwise larger step-size functions inherit `HasPolyLowerBoundTimeStep`. -/
theorem HasPolyLowerBoundTimeStep.of_ge (h : HasPolyLowerBoundTimeStep a b_c q δ)
    (hge : ∀ x, δ x ≤ δ' x) : HasPolyLowerBoundTimeStep a b_c q δ' :=
  ⟨h.a_pos, h.b_pos, h.q_pos, fun x ↦ (h.lower_bound x).trans (hge x)⟩

/-- `IsRescaledAdaptiveTimeStep T ε δ δ_eps` states that `T > 0`, `ε > 0`, and the rescaled
adaptive step-size function `δ_eps` satisfies the two-sided sandwich
`ε * min T (δ h) ≤ δ_eps h ≤ min (ε * T) (δ h)` for all `h ∈ ℝ^d`. -/
@[expose] def IsRescaledAdaptiveTimeStep {d : ℕ} (T ε : ℝ)
    (δ δ_eps : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < T ∧ 0 < ε ∧ ∀ h : EuclideanSpace ℝ (Fin d),
    ε * min T (δ h) ≤ δ_eps h ∧ δ_eps h ≤ min (ε * T) (δ h)

/-- Definitional unfolding of `ProbabilityTheory.IsRescaledAdaptiveTimeStep`. -/
theorem isRescaledAdaptiveTimeStep_def (T ε : ℝ)
    (δ δ_eps : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsRescaledAdaptiveTimeStep T ε δ δ_eps =
      (0 < T ∧ 0 < ε ∧ ∀ h : EuclideanSpace ℝ (Fin d),
        ε * min T (δ h) ≤ δ_eps h ∧ δ_eps h ≤ min (ε * T) (δ h)) := rfl

/-- Characterization of `ProbabilityTheory.IsRescaledAdaptiveTimeStep`. -/
@[simp, grind =] theorem isRescaledAdaptiveTimeStep_iff :
    IsRescaledAdaptiveTimeStep T ε δ δ_eps ↔
      (0 < T ∧ 0 < ε ∧ ∀ h : EuclideanSpace ℝ (Fin d),
        ε * min T (δ h) ≤ δ_eps h ∧ δ_eps h ≤ min (ε * T) (δ h)) := Iff.rfl

/-- Positivity of the horizon `T` in `IsRescaledAdaptiveTimeStep`. -/
theorem IsRescaledAdaptiveTimeStep.horizon_pos (h : IsRescaledAdaptiveTimeStep T ε δ δ_eps) :
    0 < T := h.1

/-- Positivity of the scaling parameter `ε` in `IsRescaledAdaptiveTimeStep`. -/
theorem IsRescaledAdaptiveTimeStep.scale_pos (h : IsRescaledAdaptiveTimeStep T ε δ δ_eps) :
    0 < ε := h.2.1

/-- Lower bound `ε * min T (δ x) ≤ δ_eps x` from `IsRescaledAdaptiveTimeStep`. -/
theorem IsRescaledAdaptiveTimeStep.lower_bound (h : IsRescaledAdaptiveTimeStep T ε δ δ_eps)
    (x : EuclideanSpace ℝ (Fin d)) : ε * min T (δ x) ≤ δ_eps x := (h.2.2 x).1

/-- Upper bound `δ_eps x ≤ min (ε * T) (δ x)` from `IsRescaledAdaptiveTimeStep`. -/
theorem IsRescaledAdaptiveTimeStep.upper_bound (h : IsRescaledAdaptiveTimeStep T ε δ δ_eps)
    (x : EuclideanSpace ℝ (Fin d)) : δ_eps x ≤ min (ε * T) (δ x) := (h.2.2 x).2

/-- The rescaled step size is bounded above by `ε * T`. -/
theorem IsRescaledAdaptiveTimeStep.le_scale_horizon (h : IsRescaledAdaptiveTimeStep T ε δ δ_eps)
    (x : EuclideanSpace ℝ (Fin d)) : δ_eps x ≤ ε * T :=
  (h.upper_bound x).trans (min_le_left _ _)

/-- The rescaled step size never exceeds the base step size `δ`. -/
theorem IsRescaledAdaptiveTimeStep.le_step (h : IsRescaledAdaptiveTimeStep T ε δ δ_eps)
    (x : EuclideanSpace ℝ (Fin d)) : δ_eps x ≤ δ x :=
  (h.upper_bound x).trans (min_le_right _ _)

/-- Strict positivity of `δ_eps x` whenever `δ x > 0`. -/
theorem IsRescaledAdaptiveTimeStep.step_pos (h : IsRescaledAdaptiveTimeStep T ε δ δ_eps)
    {x : EuclideanSpace ℝ (Fin d)} (hδ : 0 < δ x) : 0 < δ_eps x :=
  (mul_pos h.scale_pos (lt_min h.horizon_pos hδ)).trans_le (h.lower_bound x)

/-- Any continuous rescaling `δ_eps` of a step-size function `δ` satisfying
`HasAdaptiveTimeStepDriftBound` inherits the same adaptive drift bound. -/
theorem HasAdaptiveTimeStepDriftBound.of_rescaled
    (hd : HasAdaptiveTimeStepDriftBound T α β b δ)
    (hr : IsRescaledAdaptiveTimeStep T ε δ δ_eps) (hcont : Continuous δ_eps) :
    HasAdaptiveTimeStepDriftBound T α β b δ_eps :=
  hd.of_le hcont (fun x ↦ hr.step_pos (hd.step_pos x)) hr.le_step

/-- For any non-negative step-size function `δ`, `T > 0`, and `0 < ε ≤ 1`, the canonical
rescaling `h ↦ ε * min T (δ h)` satisfies `IsRescaledAdaptiveTimeStep`. -/
theorem isRescaledAdaptiveTimeStep_mul_min (hT : 0 < T) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ δ x) :
    IsRescaledAdaptiveTimeStep T ε δ (fun x ↦ ε * min T (δ x)) := by
  refine ⟨hT, hε, fun x ↦ ⟨le_rfl, le_min ?_ ?_⟩⟩
  · exact mul_le_mul_of_nonneg_left (min_le_left T (δ x)) hε.le
  · have hmin0 : 0 ≤ min T (δ x) := le_min hT.le (hδ x)
    calc ε * min T (δ x) ≤ 1 * min T (δ x) := mul_le_mul_of_nonneg_right hε1 hmin0
      _ = min T (δ x) := one_mul _
      _ ≤ δ x := min_le_right _ _

/-- For a constant step-size function `fun _ ↦ c` with `0 < T`, `0 < c`, and `0 < ε ≤ 1`, the
constant rescaling `fun _ ↦ ε * min T c` satisfies `IsRescaledAdaptiveTimeStep`. -/
theorem isRescaledAdaptiveTimeStep_const {c : ℝ} (hT : 0 < T) (hc : 0 < c) (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    IsRescaledAdaptiveTimeStep (d := d) T ε (fun _ ↦ c) (fun _ ↦ ε * min T c) :=
  isRescaledAdaptiveTimeStep_mul_min hT hε hε1 (fun _ ↦ hc.le)

end AdaptiveTimeStep

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma frobenius_norm_diagonal_euclidean {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.diagonal (fun i : Fin d ↦ v.ofLp i)‖ = ‖v‖ := by
  have hsq : ‖Matrix.diagonal (fun i : Fin d ↦ v.ofLp i)‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_norm_matrixColVec_sq, sum_norm_matrixColVec_sq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.diagonal, Real.norm_eq_abs]
  nlinarith [norm_nonneg (Matrix.diagonal (fun i : Fin d ↦ v.ofLp i)), norm_nonneg v]

/-- Concrete time-inhomogeneous affine-drift, multiplicative-diffusion coefficients on `ℝ²`
with horizon `T = 1` satisfy `IsGloballyLipschitzSDECoeff` with Lipschitz constant `4`. -/
theorem isGloballyLipschitzSDECoeff_linear_fin_two :
    IsGloballyLipschitzSDECoeff (d := 2) (m := 2) 1 4
      (fun h t ↦ (1 + t) • h + WithLp.toLp 2 ![t, 0])
      (fun h t ↦ (1 + t) • Matrix.diagonal (fun i : Fin 2 ↦ h.ofLp i)) := by
  refine ⟨by norm_num, fun t ht h h' ↦ ?_⟩
  have ht0 : 0 ≤ 1 + t := by linarith [ht.1]
  have ht2 : 1 + t ≤ 2 := by linarith [ht.2]
  have hb : ‖((1 + t) • h + WithLp.toLp 2 ![t, 0]) -
      ((1 + t) • h' + WithLp.toLp 2 ![t, 0])‖ = (1 + t) * ‖h - h'‖ := by
    rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg ht0]
  have hσ_eq : (1 + t) • Matrix.diagonal (fun i : Fin 2 ↦ h.ofLp i) -
      (1 + t) • Matrix.diagonal (fun i : Fin 2 ↦ h'.ofLp i) =
      (1 + t) • Matrix.diagonal (fun i : Fin 2 ↦ (h - h').ofLp i) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal, mul_sub]
    · simp [Matrix.diagonal, hij]
  have hσ : ‖(1 + t) • Matrix.diagonal (fun i : Fin 2 ↦ h.ofLp i) -
      (1 + t) • Matrix.diagonal (fun i : Fin 2 ↦ h'.ofLp i)‖ = (1 + t) * ‖h - h'‖ := by
    rw [hσ_eq, norm_smul, Real.norm_of_nonneg ht0, frobenius_norm_diagonal_euclidean]
  rw [hb, hσ]
  nlinarith [norm_nonneg (h - h')]

/-- The concrete time-inhomogeneous coefficients on `ℝ²` from
`isGloballyLipschitzSDECoeff_linear_fin_two` satisfy `HasLinearGrowthSDECoeff` on `[0, 1]` with
explicit growth constant `34`. -/
theorem hasLinearGrowthSDECoeff_linear_fin_two :
    HasLinearGrowthSDECoeff (d := 2) (m := 2) 1 34
      (fun h t ↦ (1 + t) • h + WithLp.toLp 2 ![t, 0])
      (fun h t ↦ (1 + t) • Matrix.diagonal (fun i : Fin 2 ↦ h.ofLp i)) := by
  have h0 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(1 + t) • (0 : EuclideanSpace ℝ (Fin 2)) + WithLp.toLp 2 ![t, 0]‖ ≤ 1 ∧
      ‖(1 + t) • Matrix.diagonal (fun i : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 2)).ofLp i)‖ ≤ 0 := by
    intro t ht
    refine ⟨?_, ?_⟩
    · simp only [smul_zero, zero_add]
      have hsq : ‖(WithLp.toLp 2 ![t, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          add_zero]
        nlinarith [ht.1, ht.2]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![t, 0] : EuclideanSpace ℝ (Fin 2))]
    · have hmat : Matrix.diagonal (fun i : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 2)).ofLp i) = 0 := by
        ext i j
        simp [Matrix.diagonal]
      rw [hmat, smul_zero, norm_zero]
  have hlg := hasLinearGrowthSDECoeff_of_lipschitz_bdd_zero_explicit
    isGloballyLipschitzSDECoeff_linear_fin_two (C_b := 1) (C_σ := 0) h0
  simpa only [show (2 : ℝ) * (4 ^ 2 + 1 ^ 2 + 0 ^ 2) = 34 by norm_num] using hlg

private lemma norm_toLp_const_fin_one (c : ℝ) :
    ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ c) : EuclideanSpace ℝ (Fin 1))‖ = |c| := by
  have hsq : ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ c) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = |c| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 1 ↦ c) : EuclideanSpace ℝ (Fin 1)),
    abs_nonneg c]

/-- Sharpness counterexample: the quadratic drift `b h t = ‖h‖ • h` on `ℝ¹` fails
`IsGloballyLipschitzSDECoeff` on `[0, T]` for every `T ≥ 0`, `L : ℝ`, and dispersion `σ`. -/
theorem not_isGloballyLipschitzSDECoeff_quadraticDrift {m : ℕ} {T L : ℝ} (hT : 0 ≤ T)
    (σ : EuclideanSpace ℝ (Fin 1) → ℝ → Matrix (Fin 1) (Fin m) ℝ) :
    ¬ IsGloballyLipschitzSDECoeff T L (fun h _ ↦ ‖h‖ • h) σ := by
  intro hlip
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ L + 1)
  have hx : ‖x‖ = L + 1 := by
    rw [norm_toLp_const_fin_one, abs_of_pos (by linarith [hlip.lip_pos])]
  have hbound := hlip.drift_lip h0 x 0
  simp only [norm_zero, zero_smul, sub_zero, norm_smul, Real.norm_of_nonneg (norm_nonneg x)]
    at hbound
  rw [hx] at hbound
  nlinarith [hlip.lip_pos]

/-- Sharpness counterexample: the quadratic drift `b h t = ‖h‖ • h` on `ℝ¹` fails
`HasLinearGrowthSDECoeff` on `[0, T]` for every `T ≥ 0`, `K : ℝ`, and dispersion `σ`. -/
theorem not_hasLinearGrowthSDECoeff_quadraticDrift {m : ℕ} {T K : ℝ} (hT : 0 ≤ T)
    (σ : EuclideanSpace ℝ (Fin 1) → ℝ → Matrix (Fin 1) (Fin m) ℝ) :
    ¬ HasLinearGrowthSDECoeff T K (fun h _ ↦ ‖h‖ • h) σ := by
  intro hlg
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ K + 1)
  have hx : ‖x‖ = K + 1 := by
    rw [norm_toLp_const_fin_one, abs_of_pos (by linarith [hlg.const_pos])]
  have hbound := hlg.drift_norm_sq_le h0 x
  simp only [norm_smul, Real.norm_of_nonneg (norm_nonneg x)] at hbound
  rw [hx] at hbound
  have hK : 0 < K := hlg.const_pos
  nlinarith [sq_nonneg K, sq_nonneg (K + 1)]

/-- The adaptive drift-tamed step-size function `δ h = (1 + ‖h‖)⁻¹` satisfies
`HasPolyLowerBoundTimeStep` with parameters `a = 1`, `b_c = 1`, `q = 1`. -/
theorem hasPolyLowerBoundTimeStep_inv_one_add_norm {d : ℕ} :
    HasPolyLowerBoundTimeStep (d := d) 1 1 1 (fun h ↦ (1 + ‖h‖)⁻¹) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun h ↦ ?_⟩
  rw [Real.rpow_one, one_mul, add_comm]

/-- Non-vacuity of `HasAdaptiveTimeStepDriftBound` for a superlinear dissipative drift:
`b h t = -(‖h‖ • h)` with the adaptive step-size function `δ h = (1 + ‖h‖)⁻¹` satisfies
`HasAdaptiveTimeStepDriftBound T 1 1` on any horizon `T : ℝ`. -/
theorem hasAdaptiveTimeStepDriftBound_dissipativeQuadratic {d : ℕ} (T : ℝ) :
    HasAdaptiveTimeStepDriftBound (d := d) T 1 1
      (fun h _ ↦ -(‖h‖ • h)) (fun h ↦ (1 + ‖h‖)⁻¹) := by
  have hcont : Continuous (fun h : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖h‖)⁻¹) :=
    (continuous_const.add continuous_norm).inv₀ fun h ↦
      ne_of_gt (add_pos_of_pos_of_nonneg one_pos (norm_nonneg h))
  refine ⟨hcont, fun h ↦ by positivity, by norm_num, by norm_num, fun _ _ h ↦ ?_⟩
  have hinner : ⟪h, -(‖h‖ • h)⟫_ℝ = -‖h‖ ^ 3 := by
    rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hnorm_b : ‖-(‖h‖ • h)‖ ^ 2 = ‖h‖ ^ 4 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (norm_nonneg h)]
    ring
  rw [hinner, hnorm_b]
  have h1 : 0 < 1 + ‖h‖ := by positivity
  have hfrac : (1 + ‖h‖)⁻¹ * ‖h‖ ^ 4 ≤ ‖h‖ ^ 3 := by
    rw [inv_mul_le_iff₀ h1]
    nlinarith [norm_nonneg h, pow_nonneg (norm_nonneg h) 3]
  have h3 : 0 ≤ ‖h‖ ^ 3 := pow_nonneg (norm_nonneg h) 3
  nlinarith [sq_nonneg ‖h‖]

end Witnesses

end ProbabilityTheory
