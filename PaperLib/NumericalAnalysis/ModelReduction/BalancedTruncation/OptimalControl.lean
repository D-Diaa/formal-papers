module

public import PaperLib.NumericalAnalysis.ModelReduction.BalancedTruncation.Projection
public import PaperLib.NumericalAnalysis.ModelReduction.BalancedTruncation.ErrorBound
public import PaperLib.NumericalAnalysis.ModelReduction.BalancedTruncation.ControlOperator
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Generalized Balanced Truncation Error Bounds and Optimal Control Perturbation

Reusable foundations connecting continuous-time generalized (descriptor) linear
time-invariant (LTI) systems, generalized balanced truncation $L^2(0, T)$ output error bounds,
and convex linear-quadratic optimal control perturbation estimates:

1. **Generalized state-space LTI trajectories, control-to-output operators, and $L^2$ error bound**:
   Defines `NumericalAnalysis.genLtiState` and `NumericalAnalysis.genLtiOutput` for descriptor
   systems $M \dot{y}(t) = -K y(t) + M \Phi u(t)$, $y(0) = 0$, $y_{\mathrm{out}}(t) = C y(t)$,
   establishes descriptor ODE characterizations when `IsUnit M`, proves that full-order
   generalized balanced truncation realizations (`r = N`, `∀ i : Fin N, 0 < σ i`) satisfy
   `NumericalAnalysis.IsBalancedLTI` (`NumericalAnalysis.isBalancedLTI_btBalanced`) and preserve
   output trajectories unconditionally (`NumericalAnalysis.btBalanced_genLtiOutput_eq`), derives
   Glover's $L^2(0, T)$ output error bound both for continuous inputs
   (`NumericalAnalysis.l2Norm_genLtiOutput_sub_btReduced_le`) and for all
   `MemLp u 2 (volume.restrict (Set.Ioo 0 T))`
   (`NumericalAnalysis.l2Norm_genLtiOutput_sub_btReduced_le_of_memLp`),
   and constructs the canonical bounded linear operators `NumericalAnalysis.genLtiOutputCLM`,
   `NumericalAnalysis.GenBalancedTruncation.outputCLM`, and
   `NumericalAnalysis.GenBalancedTruncation.truncOutputCLM` on $L^2((0, T); \mathbb{R}^l)$
   satisfying `NumericalAnalysis.GenBalancedTruncation.norm_outputCLM_sub_truncOutputCLM_le`.
2. **Linear-quadratic optimal control perturbation bound (Antil et al., 2010)**:
   Over real inner-product spaces $H_U, H_Y$, defines the tracking objective
   `NumericalAnalysis.lqTrackingObjective`, proves exact quadratic convex-combination and
   directional increment identities (`NumericalAnalysis.lqTrackingObjective_convex_combo`,
   `NumericalAnalysis.lqTrackingObjective_add_smul`), strong convexity characterizations
   (`NumericalAnalysis.lqTrackingObjective_stronglyConvex_iff`,
   `NumericalAnalysis.lqTrackingObjective_strongConvexOn_iff`), first-order variational
   inequalities (`NumericalAnalysis.lqTrackingObjective_variational_ineq_of_isMinOn`), the
   abstract optimal control perturbation bound
   `NumericalAnalysis.norm_sub_le_of_lqTrackingObjective_min`,
   and the generalized balanced truncation optimal-control perturbation theorem
   `NumericalAnalysis.norm_sub_le_of_lqTrackingObjective_min_bt` directly on
   `bt.outputCLM T hT` and `bt.truncOutputCLM r hr T hT` over $L^2((0, T); \mathbb{R}^l)$.
3. **Concrete non-vacuity and sharpness examples**:
   Provides exact-equality optimal-control perturbation examples on `H_U = ℝ, H_Y = ℝ`
   (both with zero feedthrough and with nonzero feedthrough and nonzero minimizers) as well as a
   `Fin 2` non-identity mass generalized balanced truncation trajectory example.

## Main declarations

- **Generalized LTI trajectories, $L^2$ operators & error bound**:
  `NumericalAnalysis.genLtiState`, `NumericalAnalysis.genLtiOutput`,
  `NumericalAnalysis.hasDerivAt_mass_mulVec_genLtiState`,
  `NumericalAnalysis.eq_genLtiState_of_hasDerivAt`, `NumericalAnalysis.genLtiState_eq_iff`,
  `NumericalAnalysis.isBalancedLTI_btBalanced`, `NumericalAnalysis.btBalanced_genLtiOutput_eq`,
  `NumericalAnalysis.l2Norm_genLtiOutput_sub_btReduced_le`,
  `NumericalAnalysis.l2Norm_genLtiOutput_sub_btReduced_le_of_memLp`,
  `NumericalAnalysis.genLtiOutputCLM`,
  `NumericalAnalysis.GenBalancedTruncation.outputCLM`,
  `NumericalAnalysis.GenBalancedTruncation.truncOutputCLM`,
  `NumericalAnalysis.GenBalancedTruncation.outputCLM_eq`,
  `NumericalAnalysis.GenBalancedTruncation.l2Norm_genLtiOutput_sub_trunc_le`,
  `NumericalAnalysis.GenBalancedTruncation.l2Norm_genLtiOutput_sub_trunc_le_of_memLp`,
  `NumericalAnalysis.GenBalancedTruncation.norm_outputCLM_sub_truncOutputCLM_le`.
- **Optimal control perturbation bound**: `NumericalAnalysis.lqTrackingObjective`,
  `NumericalAnalysis.lqTrackingObjective_convex_combo`,
  `NumericalAnalysis.lqTrackingObjective_add_smul`,
  `NumericalAnalysis.lqTrackingObjective_stronglyConvex_iff`,
  `NumericalAnalysis.lqTrackingObjective_strongConvexOn_iff`,
  `NumericalAnalysis.lqTrackingObjective_variational_ineq_of_isMinOn`,
  `NumericalAnalysis.norm_sub_le_of_lqTrackingObjective_min`,
  `NumericalAnalysis.norm_sub_le_of_lqTrackingObjective_min_bt`.
- **Concrete examples**: `NumericalAnalysis.lqTrackingObjective_ocp_witness_real`,
  `NumericalAnalysis.lqTrackingObjective_ocp_sharpness_nonzero_witness_real`,
  `NumericalAnalysis.genLtiOutput_btReduced_witness_fin_two`.
-/

@[expose] public section

open Matrix MeasureTheory intervalIntegral
open scoped Matrix InnerProductSpace

namespace NumericalAnalysis

/-! ### 1. Generalized State-Space LTI Trajectories & Glover's $L^2(0, T)$ Error Bound -/

section GeneralizedLTITrajectories

/-- Continuous-time state trajectory `y` of the generalized (descriptor) LTI system
`M *ᵥ y'(t) = -K *ᵥ y(t) + M *ᵥ Φ *ᵥ u(t)` with initial condition `y(0) = 0`,
defined via `ltiState (-M⁻¹ * K) Φ u`. -/
noncomputable def genLtiState {N l : ℕ} (M K : Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin N) (Fin l) ℝ) (u : ℝ → Fin l → ℝ) (t : ℝ) : Fin N → ℝ :=
  ltiState (-M⁻¹ * K) Φ u t

/-- Definitional expansion of `NumericalAnalysis.genLtiState`. -/
theorem genLtiState_def {N l : ℕ} (M K : Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin N) (Fin l) ℝ) (u : ℝ → Fin l → ℝ) (t : ℝ) :
    genLtiState M K Φ u t = ltiState (-M⁻¹ * K) Φ u t := rfl

/-- Initial state `genLtiState M K Φ u 0 = 0`. -/
@[simp, grind =] theorem genLtiState_zero {N l : ℕ} (M K : Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin N) (Fin l) ℝ) (u : ℝ → Fin l → ℝ) :
    genLtiState M K Φ u 0 = 0 := by
  simp [genLtiState]

/-- Specialization of `NumericalAnalysis.genLtiState` to unit mass `M = 1`. -/
@[simp, grind =] theorem genLtiState_one_mass {N l : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin N) (Fin l) ℝ) (u : ℝ → Fin l → ℝ) (t : ℝ) :
    genLtiState (1 : Matrix (Fin N) (Fin N) ℝ) K Φ u t = ltiState (-K) Φ u t := by
  simp [genLtiState]

/-- Continuity of the generalized LTI state trajectory for a continuous input `u`. -/
theorem continuous_genLtiState {N l : ℕ} (M K : Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin N) (Fin l) ℝ) {u : ℝ → Fin l → ℝ} (hu : Continuous u) :
    Continuous (genLtiState M K Φ u) :=
  continuous_ltiState (-M⁻¹ * K) Φ hu

/-- Reduced-state derivative `HasDerivAt (genLtiState M K Φ u) ((-M⁻¹ * K) *ᵥ y t + Φ *ᵥ u t) t`
for a continuous input `u`. -/
theorem hasDerivAt_genLtiState {N l : ℕ} (M K : Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin N) (Fin l) ℝ) {u : ℝ → Fin l → ℝ} (hu : Continuous u) (t : ℝ) :
    HasDerivAt (genLtiState M K Φ u)
      ((-M⁻¹ * K) *ᵥ genLtiState M K Φ u t + Φ *ᵥ u t) t :=
  hasDerivAt_ltiState (-M⁻¹ * K) Φ hu t

/-- Descriptor ODE characterization `M *ᵥ y'(t) = -K *ᵥ y(t) + M *ᵥ Φ *ᵥ u(t)` when `M` is
invertible (`IsUnit M`). -/
theorem hasDerivAt_mass_mulVec_genLtiState {N l : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : IsUnit M)
    (K : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin N) (Fin l) ℝ)
    {u : ℝ → Fin l → ℝ} (hu : Continuous u) (t : ℝ) :
    HasDerivAt (fun s ↦ M *ᵥ genLtiState M K Φ u s)
      (-K *ᵥ genLtiState M K Φ u t + M *ᵥ Φ *ᵥ u t) t := by
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_det
  have hcomp := (LinearMap.toContinuousLinearMap M.mulVecLin).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_genLtiState M K Φ hu t)
  change HasDerivAt (fun s ↦ M *ᵥ genLtiState M K Φ u s)
    (M *ᵥ ((-M⁻¹ * K) *ᵥ genLtiState M K Φ u t + Φ *ᵥ u t)) t at hcomp
  have hMK : M * (-M⁻¹ * K) = -K := by
    calc M * (-M⁻¹ * K)
        = -(M * M⁻¹ * K) := by
            simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = -K := by rw [hMM, Matrix.one_mul]
  rw [mulVec_add, mulVec_mulVec, hMK] at hcomp
  exact hcomp

/-- Uniqueness of generalized LTI state trajectories solving
`M *ᵥ y'(t) = -K *ᵥ y(t) + M *ᵥ Φ *ᵥ u(t)` with `y(0) = 0` when `IsUnit M`. -/
theorem eq_genLtiState_of_hasDerivAt {N l : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : IsUnit M)
    (K : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin N) (Fin l) ℝ)
    {u : ℝ → Fin l → ℝ} (hu : Continuous u)
    {y : ℝ → Fin N → ℝ} (hy0 : y 0 = 0)
    (hy : ∀ t, HasDerivAt (fun s ↦ M *ᵥ y s) (-K *ᵥ y t + M *ᵥ Φ *ᵥ u t) t) (t : ℝ) :
    y t = genLtiState M K Φ u t := by
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_det
  refine eq_ltiState_of_hasDerivAt (-M⁻¹ * K) Φ hu hy0 (fun s ↦ ?_) t
  have hcomp := (LinearMap.toContinuousLinearMap M⁻¹.mulVecLin).hasFDerivAt.comp_hasDerivAt s
    (hy s)
  have hfn : (fun τ ↦ M⁻¹ *ᵥ (M *ᵥ y τ)) = y := by
    ext τ i
    rw [mulVec_mulVec, hMinvM, one_mulVec]
  change HasDerivAt (fun τ ↦ M⁻¹ *ᵥ (M *ᵥ y τ))
    (M⁻¹ *ᵥ (-K *ᵥ y s + M *ᵥ Φ *ᵥ u s)) s at hcomp
  rw [hfn, mulVec_add, mulVec_mulVec, mulVec_mulVec, hMinvM, one_mulVec] at hcomp
  have hMK : M⁻¹ * -K = -M⁻¹ * K := by
    simp only [Matrix.mul_neg, Matrix.neg_mul]
  rw [hMK] at hcomp
  exact hcomp

/-- Complete descriptor ODE characterization of `NumericalAnalysis.genLtiState` when `IsUnit M`. -/
theorem genLtiState_eq_iff {N l : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : IsUnit M)
    (K : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin N) (Fin l) ℝ)
    {u : ℝ → Fin l → ℝ} (hu : Continuous u) (y : ℝ → Fin N → ℝ) :
    y = genLtiState M K Φ u ↔
      y 0 = 0 ∧ ∀ t, HasDerivAt (fun s ↦ M *ᵥ y s) (-K *ᵥ y t + M *ᵥ Φ *ᵥ u t) t := by
  refine ⟨?_, fun ⟨hy0, hy⟩ ↦ funext fun t ↦ eq_genLtiState_of_hasDerivAt hM K Φ hu hy0 hy t⟩
  rintro rfl
  exact ⟨genLtiState_zero M K Φ u, fun t ↦ hasDerivAt_mass_mulVec_genLtiState hM K Φ hu t⟩

/-- Continuous-time output trajectory `y_out(t) = C *ᵥ genLtiState M K Φ u t` of the generalized
LTI descriptor system `(M, K, Φ, C)`. -/
noncomputable def genLtiOutput {N l p : ℕ} (M K : Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin N) (Fin l) ℝ) (C : Matrix (Fin p) (Fin N) ℝ)
    (u : ℝ → Fin l → ℝ) (t : ℝ) : Fin p → ℝ :=
  C *ᵥ genLtiState M K Φ u t

/-- Definitional expansion of `NumericalAnalysis.genLtiOutput`. -/
theorem genLtiOutput_def {N l p : ℕ} (M K : Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin N) (Fin l) ℝ) (C : Matrix (Fin p) (Fin N) ℝ)
    (u : ℝ → Fin l → ℝ) (t : ℝ) :
    genLtiOutput M K Φ C u t = C *ᵥ genLtiState M K Φ u t := rfl

/-- Equivalence between `NumericalAnalysis.genLtiOutput` and `NumericalAnalysis.ltiOutput` for
the reduced state matrix `-M⁻¹ * K`. -/
theorem genLtiOutput_eq_ltiOutput {N l p : ℕ} (M K : Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin N) (Fin l) ℝ) (C : Matrix (Fin p) (Fin N) ℝ)
    (u : ℝ → Fin l → ℝ) (t : ℝ) :
    genLtiOutput M K Φ C u t = ltiOutput (-M⁻¹ * K) Φ C u t := rfl

/-- Initial output `genLtiOutput M K Φ C u 0 = 0`. -/
@[simp, grind =] theorem genLtiOutput_zero {N l p : ℕ} (M K : Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin N) (Fin l) ℝ) (C : Matrix (Fin p) (Fin N) ℝ)
    (u : ℝ → Fin l → ℝ) :
    genLtiOutput M K Φ C u 0 = 0 := by
  simp [genLtiOutput]

/-- Specialization of `NumericalAnalysis.genLtiOutput` to unit mass `M = 1`. -/
@[simp, grind =] theorem genLtiOutput_one_mass {N l p : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin N) (Fin l) ℝ) (C : Matrix (Fin p) (Fin N) ℝ)
    (u : ℝ → Fin l → ℝ) (t : ℝ) :
    genLtiOutput (1 : Matrix (Fin N) (Fin N) ℝ) K Φ C u t = ltiOutput (-K) Φ C u t := by
  rw [genLtiOutput_def, ltiOutput_def, genLtiState_one_mass]

/-- Continuity of the generalized LTI output trajectory for a continuous input `u`. -/
theorem continuous_genLtiOutput {N l p : ℕ} (M K : Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin N) (Fin l) ℝ) (C : Matrix (Fin p) (Fin N) ℝ)
    {u : ℝ → Fin l → ℝ} (hu : Continuous u) :
    Continuous (genLtiOutput M K Φ C u) :=
  continuous_ltiOutput (-M⁻¹ * K) Φ C hu

/-- Canonical bounded linear control-to-output operator on
`Lp (EuclideanSpace ℝ (Fin l)) 2 (volume.restrict (Set.Ioo 0 T))` induced by the descriptor
system `(M, K, Φ, C)` (`0 ≤ T`). -/
noncomputable def genLtiOutputCLM {N l p : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (M K : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin N) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin N) ℝ) :
    Lp (EuclideanSpace ℝ (Fin l)) 2 (volume.restrict (Set.Ioo 0 T)) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin p)) 2 (volume.restrict (Set.Ioo 0 T)) :=
  ltiOutputCLM T hT (-M⁻¹ * K) Φ C

/-- Definitional equality `genLtiOutputCLM T hT M K Φ C = ltiOutputCLM T hT (-M⁻¹ * K) Φ C`. -/
theorem genLtiOutputCLM_def {N l p : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (M K : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin N) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin N) ℝ) :
    genLtiOutputCLM T hT M K Φ C = ltiOutputCLM T hT (-M⁻¹ * K) Φ C := rfl

/-- Any reduced-order generalized balanced truncation realization satisfies
`NumericalAnalysis.IsBalancedLTI` with diagonal Gramian `σ`. -/
theorem isBalancedLTI_btReduced {N l p kL kR kRem r : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin N) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin N) ℝ) (R : Matrix (Fin N) (Fin kR) ℝ)
    (L : Matrix (Fin N) (Fin kL) ℝ) (U₁ : Matrix (Fin kL) (Fin r) ℝ)
    (V₁ : Matrix (Fin kR) (Fin r) ℝ) (σ : Fin r → ℝ)
    (U₂ : Matrix (Fin kL) (Fin kRem) ℝ) (V₂ : Matrix (Fin kR) (Fin kRem) ℝ)
    (σ₂ : Fin kRem → ℝ)
    (hP : IsGenControllabilityGramian M K Φ (R * Rᵀ))
    (hQ : IsGenObservabilityGramian M K C (L * Lᵀ))
    (hSVD : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hV₁ : V₁ᵀ * V₁ = 1)
    (hU₁₂ : U₁ᵀ * U₂ = 0) (hV₁₂ : V₁ᵀ * V₂ = 0)
    (hσ : ∀ i : Fin r, 0 < σ i) :
    let T₁ := btProjLeft L U₁ σ;
    let T₂ := btProjRight R V₁ σ;
    IsBalancedLTI (-btReducedStiffness T₁ K T₂) (btReducedInput T₁ M Φ)
      (btReducedOutput C T₂) σ := by
  dsimp only
  set T₁ := btProjLeft L U₁ σ
  set T₂ := btProjRight R V₁ σ
  have hctrl := isGenControllabilityGramian_btReduced M K Φ R L U₁ V₁ σ U₂ V₂ σ₂
    hP hSVD hU₁ hU₁₂ hσ
  have hobs := isGenObservabilityGramian_btReduced M K C R L U₁ V₁ σ U₂ V₂ σ₂
    hQ hSVD hV₁ hV₁₂ hσ
  refine ⟨fun i ↦ (hσ i).le, ?_, ?_⟩
  · simpa only [Matrix.neg_mul, transpose_neg, Matrix.mul_neg, ← sub_eq_add_neg] using hctrl
  · simpa only [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, ← sub_eq_add_neg] using hobs

/-- Full-order generalized balanced realization (`r = N`, `∀ i : Fin N, 0 < σ i`) satisfies
`NumericalAnalysis.IsBalancedLTI` with diagonal Gramian `σ`. -/
theorem isBalancedLTI_btBalanced {N l p kL kR kRem : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin N) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin N) ℝ) (R : Matrix (Fin N) (Fin kR) ℝ)
    (L : Matrix (Fin N) (Fin kL) ℝ) (U₁ : Matrix (Fin kL) (Fin N) ℝ)
    (V₁ : Matrix (Fin kR) (Fin N) ℝ) (σ : Fin N → ℝ)
    (U₂ : Matrix (Fin kL) (Fin kRem) ℝ) (V₂ : Matrix (Fin kR) (Fin kRem) ℝ)
    (σ₂ : Fin kRem → ℝ)
    (hP : IsGenControllabilityGramian M K Φ (R * Rᵀ))
    (hQ : IsGenObservabilityGramian M K C (L * Lᵀ))
    (hSVD : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hV₁ : V₁ᵀ * V₁ = 1)
    (hU₁₂ : U₁ᵀ * U₂ = 0) (hV₁₂ : V₁ᵀ * V₂ = 0)
    (hσ : ∀ i : Fin N, 0 < σ i) :
    let T₁ := btProjLeft L U₁ σ;
    let T₂ := btProjRight R V₁ σ;
    IsBalancedLTI (-btReducedStiffness T₁ K T₂) (btReducedInput T₁ M Φ)
      (btReducedOutput C T₂) σ :=
  isBalancedLTI_btReduced M K Φ C R L U₁ V₁ σ U₂ V₂ σ₂ hP hQ hSVD hU₁ hV₁ hU₁₂ hV₁₂ hσ

/-- Full-order generalized balanced realization (`r = N`, `∀ i : Fin N, 0 < σ i`) preserves the
continuous-time output trajectory `genLtiOutput M K Φ C u t` unconditionally for every input
`u : ℝ → Fin l → ℝ` and time `t : ℝ`. -/
theorem btBalanced_genLtiOutput_eq {N l p kL kR kRem : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin N) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin N) ℝ) (R : Matrix (Fin N) (Fin kR) ℝ)
    (L : Matrix (Fin N) (Fin kL) ℝ) (U₁ : Matrix (Fin kL) (Fin N) ℝ)
    (V₁ : Matrix (Fin kR) (Fin N) ℝ) (σ : Fin N → ℝ)
    (U₂ : Matrix (Fin kL) (Fin kRem) ℝ) (V₂ : Matrix (Fin kR) (Fin kRem) ℝ)
    (σ₂ : Fin kRem → ℝ)
    (hSVD : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hV₁ : V₁ᵀ * V₁ = 1)
    (hU₁₂ : U₁ᵀ * U₂ = 0)
    (hσ : ∀ i : Fin N, 0 < σ i)
    (u : ℝ → Fin l → ℝ) (t : ℝ) :
    let T₁ := btProjLeft L U₁ σ;
    let T₂ := btProjRight R V₁ σ;
    genLtiOutput M K Φ C u t =
      ltiOutput (-btReducedStiffness T₁ K T₂) (btReducedInput T₁ M Φ)
        (btReducedOutput C T₂) u t := by
  dsimp only
  set T₁ := btProjLeft L U₁ σ
  set T₂ := btProjRight R V₁ σ
  obtain ⟨_, hU_T₂, _, _, hsim, hinp, hout⟩ :=
    btBalanced_state_similarity M K Φ C R L U₁ V₁ σ U₂ V₂ σ₂ hSVD hU₁ hV₁ hU₁₂ hσ
  change T₂ * btReducedInput T₁ M Φ = Φ at hinp
  have hT₂_det : IsUnit T₂.det := (Matrix.isUnit_iff_isUnit_det T₂).mp hU_T₂
  have hT₂_inv : T₂⁻¹ * T₂ = 1 := Matrix.nonsing_inv_mul T₂ hT₂_det
  have hT₂_inv' : T₂ * T₂⁻¹ = 1 := Matrix.mul_nonsing_inv T₂ hT₂_det
  have hA : T₂⁻¹ * (-M⁻¹ * K) = (-btReducedStiffness T₁ K T₂) * T₂⁻¹ := by
    rw [hsim, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hT₂_inv, Matrix.one_mul]
  have hB : T₂⁻¹ * Φ = btReducedInput T₁ M Φ := by
    calc T₂⁻¹ * Φ = T₂⁻¹ * (T₂ * btReducedInput T₁ M Φ) := by rw [hinp]
      _ = btReducedInput T₁ M Φ := by rw [← Matrix.mul_assoc, hT₂_inv, Matrix.one_mul]
  have hC : C = btReducedOutput C T₂ * T₂⁻¹ := hout.symm
  exact (ltiOutput_conj_equiv T₂⁻¹ T₂ hT₂_inv hT₂_inv' hA hB hC u t).symm

private lemma btProjLeft_submatrix_castLE {N kL r : ℕ} (hr : r ≤ N)
    (L : Matrix (Fin N) (Fin kL) ℝ) (U₁ : Matrix (Fin kL) (Fin N) ℝ)
    (σ : Fin N → ℝ) (i : Fin r) (j : Fin N) :
    btProjLeft L (U₁.submatrix id (Fin.castLE hr)) (σ ∘ Fin.castLE hr) i j =
      btProjLeft L U₁ σ (Fin.castLE hr i) j := by
  simp only [btProjLeft_def, Function.comp_apply, Matrix.mul_apply, diagonal_apply,
    transpose_apply, submatrix_apply, id_eq, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

private lemma btProjRight_submatrix_castLE {N kR r : ℕ} (hr : r ≤ N)
    (R : Matrix (Fin N) (Fin kR) ℝ) (V₁ : Matrix (Fin kR) (Fin N) ℝ)
    (σ : Fin N → ℝ) (i : Fin N) (j : Fin r) :
    btProjRight R (V₁.submatrix id (Fin.castLE hr)) (σ ∘ Fin.castLE hr) i j =
      btProjRight R V₁ σ i (Fin.castLE hr j) := by
  simp only [btProjRight_def, Function.comp_apply, Matrix.mul_apply, diagonal_apply,
    submatrix_apply, id_eq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma btReduced_trunc_eq {N l p kL kR : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin N) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin N) ℝ) (R : Matrix (Fin N) (Fin kR) ℝ)
    (L : Matrix (Fin N) (Fin kL) ℝ) (U₁ : Matrix (Fin kL) (Fin N) ℝ)
    (V₁ : Matrix (Fin kR) (Fin N) ℝ) (σ : Fin N → ℝ) (r : ℕ) (hr : r ≤ N) :
    let T₁ := btProjLeft L U₁ σ
    let T₂ := btProjRight R V₁ σ
    let U_r := U₁.submatrix id (Fin.castLE hr)
    let V_r := V₁.submatrix id (Fin.castLE hr)
    let σ_r := σ ∘ Fin.castLE hr
    let T₁_r := btProjLeft L U_r σ_r
    let T₂_r := btProjRight R V_r σ_r
    truncLeadingA r hr (-btReducedStiffness T₁ K T₂) = -btReducedStiffness T₁_r K T₂_r ∧
    truncLeadingB r hr (btReducedInput T₁ M Φ) = btReducedInput T₁_r M Φ ∧
    truncLeadingC r hr (btReducedOutput C T₂) = btReducedOutput C T₂_r := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [truncLeadingA_apply, Matrix.neg_apply, btReducedStiffness_def, Matrix.mul_apply]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [btProjRight_submatrix_castLE hr R V₁ σ a j]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [btProjLeft_submatrix_castLE hr L U₁ σ i b]
  · ext i j
    simp only [truncLeadingB_apply, btReducedInput_def, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [btProjLeft_submatrix_castLE hr L U₁ σ i b]
  · ext i j
    simp only [truncLeadingC_apply, btReducedOutput_def, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [btProjRight_submatrix_castLE hr R V₁ σ a j]

/-- **Glover's $L^2(0, T)$ output error bound for generalized balanced truncation** on arbitrary
square-integrable inputs `hu : MemLp u 2 (volume.restrict (Set.Ioo 0 T))` (`r ≤ N`, `0 ≤ T`). -/
theorem l2Norm_genLtiOutput_sub_btReduced_le_of_memLp {N l p kL kR kRem : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin N) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin N) ℝ) (R : Matrix (Fin N) (Fin kR) ℝ)
    (L : Matrix (Fin N) (Fin kL) ℝ) (U₁ : Matrix (Fin kL) (Fin N) ℝ)
    (V₁ : Matrix (Fin kR) (Fin N) ℝ) (σ : Fin N → ℝ)
    (U₂ : Matrix (Fin kL) (Fin kRem) ℝ) (V₂ : Matrix (Fin kR) (Fin kRem) ℝ)
    (σ₂ : Fin kRem → ℝ)
    (hP : IsGenControllabilityGramian M K Φ (R * Rᵀ))
    (hQ : IsGenObservabilityGramian M K C (L * Lᵀ))
    (hSVD : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hV₁ : V₁ᵀ * V₁ = 1)
    (hU₁₂ : U₁ᵀ * U₂ = 0) (hV₁₂ : V₁ᵀ * V₂ = 0)
    (hσ : ∀ i : Fin N, 0 < σ i)
    (r : ℕ) (hr : r ≤ N)
    {T : ℝ} {u : ℝ → Fin l → ℝ} (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 T))) (hT : 0 ≤ T) :
    let U_r := U₁.submatrix id (Fin.castLE hr);
    let V_r := V₁.submatrix id (Fin.castLE hr);
    let σ_r := σ ∘ Fin.castLE hr;
    let T₁_r := btProjLeft L U_r σ_r;
    let T₂_r := btProjRight R V_r σ_r;
    let K_red := btReducedStiffness T₁_r K T₂_r;
    let Φ_red := btReducedInput T₁_r M Φ;
    let C_red := btReducedOutput C T₂_r;
    ltiL2Norm T (fun t ↦ genLtiOutput M K Φ C u t -
      ltiOutput (-K_red) Φ_red C_red u t) ≤
      2 * (∑ j : Fin (N - r), σ ⟨r + j.1, by omega⟩) * ltiL2Norm T u := by
  dsimp only
  set T₁ := btProjLeft L U₁ σ
  set T₂ := btProjRight R V₁ σ
  set K_bal := btReducedStiffness T₁ K T₂
  set Φ_bal := btReducedInput T₁ M Φ
  set C_bal := btReducedOutput C T₂
  have hbal : IsBalancedLTI (-K_bal) Φ_bal C_bal σ :=
    isBalancedLTI_btBalanced M K Φ C R L U₁ V₁ σ U₂ V₂ σ₂ hP hQ hSVD hU₁ hV₁ hU₁₂ hV₁₂ hσ
  have hbound := l2Norm_ltiOutput_sub_trunc_le_of_memLp r hr hbal hu hT
  obtain ⟨hA_eq, hB_eq, hC_eq⟩ := btReduced_trunc_eq M K Φ C R L U₁ V₁ σ r hr
  have hout_eq : (fun t ↦ ltiOutput (-K_bal) Φ_bal C_bal u t) =
      fun t ↦ genLtiOutput M K Φ C u t := by
    ext t k
    exact congrFun (btBalanced_genLtiOutput_eq M K Φ C R L U₁ V₁ σ U₂ V₂ σ₂
      hSVD hU₁ hV₁ hU₁₂ hσ u t).symm k
  rw [hA_eq, hB_eq, hC_eq] at hbound
  simpa only [hout_eq] using hbound

/-- **Glover's $L^2(0, T)$ output error bound for generalized balanced truncation** on continuous
inputs `hu : Continuous u` (`r ≤ N`, `0 ≤ T`). -/
theorem l2Norm_genLtiOutput_sub_btReduced_le {N l p kL kR kRem : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin N) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin N) ℝ) (R : Matrix (Fin N) (Fin kR) ℝ)
    (L : Matrix (Fin N) (Fin kL) ℝ) (U₁ : Matrix (Fin kL) (Fin N) ℝ)
    (V₁ : Matrix (Fin kR) (Fin N) ℝ) (σ : Fin N → ℝ)
    (U₂ : Matrix (Fin kL) (Fin kRem) ℝ) (V₂ : Matrix (Fin kR) (Fin kRem) ℝ)
    (σ₂ : Fin kRem → ℝ)
    (hP : IsGenControllabilityGramian M K Φ (R * Rᵀ))
    (hQ : IsGenObservabilityGramian M K C (L * Lᵀ))
    (hSVD : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hV₁ : V₁ᵀ * V₁ = 1)
    (hU₁₂ : U₁ᵀ * U₂ = 0) (hV₁₂ : V₁ᵀ * V₂ = 0)
    (hσ : ∀ i : Fin N, 0 < σ i)
    (r : ℕ) (hr : r ≤ N)
    {u : ℝ → Fin l → ℝ} (hu : Continuous u) {T : ℝ} (hT : 0 ≤ T) :
    let U_r := U₁.submatrix id (Fin.castLE hr);
    let V_r := V₁.submatrix id (Fin.castLE hr);
    let σ_r := σ ∘ Fin.castLE hr;
    let T₁_r := btProjLeft L U_r σ_r;
    let T₂_r := btProjRight R V_r σ_r;
    let K_red := btReducedStiffness T₁_r K T₂_r;
    let Φ_red := btReducedInput T₁_r M Φ;
    let C_red := btReducedOutput C T₂_r;
    ltiL2Norm T (fun t ↦ genLtiOutput M K Φ C u t -
      ltiOutput (-K_red) Φ_red C_red u t) ≤
      2 * (∑ j : Fin (N - r), σ ⟨r + j.1, by omega⟩) * ltiL2Norm T u := by
  dsimp only
  set T₁ := btProjLeft L U₁ σ
  set T₂ := btProjRight R V₁ σ
  set K_bal := btReducedStiffness T₁ K T₂
  set Φ_bal := btReducedInput T₁ M Φ
  set C_bal := btReducedOutput C T₂
  have hbal : IsBalancedLTI (-K_bal) Φ_bal C_bal σ :=
    isBalancedLTI_btBalanced M K Φ C R L U₁ V₁ σ U₂ V₂ σ₂ hP hQ hSVD hU₁ hV₁ hU₁₂ hV₁₂ hσ
  have hbound := l2Norm_ltiOutput_sub_trunc_le r hr hbal hu hT
  obtain ⟨hA_eq, hB_eq, hC_eq⟩ := btReduced_trunc_eq M K Φ C R L U₁ V₁ σ r hr
  have hout_eq : (fun t ↦ ltiOutput (-K_bal) Φ_bal C_bal u t) =
      fun t ↦ genLtiOutput M K Φ C u t := by
    ext t k
    exact congrFun (btBalanced_genLtiOutput_eq M K Φ C R L U₁ V₁ σ U₂ V₂ σ₂
      hSVD hU₁ hV₁ hU₁₂ hσ u t).symm k
  rw [hA_eq, hB_eq, hC_eq] at hbound
  simpa only [hout_eq] using hbound

namespace GenBalancedTruncation

/-- Truncated order-`r` left projection matrix of a full-order `GenBalancedTruncation N l p N`. -/
noncomputable def truncProjLeft {N l p : ℕ} (bt : GenBalancedTruncation N l p N)
    (r : ℕ) (hr : r ≤ N) : Matrix (Fin r) (Fin N) ℝ :=
  btProjLeft bt.L (bt.U₁.submatrix id (Fin.castLE hr)) (bt.σ ∘ Fin.castLE hr)

/-- Definitional expansion of `NumericalAnalysis.GenBalancedTruncation.truncProjLeft`. -/
theorem truncProjLeft_def {N l p : ℕ} (bt : GenBalancedTruncation N l p N)
    (r : ℕ) (hr : r ≤ N) :
    bt.truncProjLeft r hr =
      btProjLeft bt.L (bt.U₁.submatrix id (Fin.castLE hr)) (bt.σ ∘ Fin.castLE hr) := rfl

/-- Truncated order-`r` right projection matrix of a full-order `GenBalancedTruncation N l p N`. -/
noncomputable def truncProjRight {N l p : ℕ} (bt : GenBalancedTruncation N l p N)
    (r : ℕ) (hr : r ≤ N) : Matrix (Fin N) (Fin r) ℝ :=
  btProjRight bt.R (bt.V₁.submatrix id (Fin.castLE hr)) (bt.σ ∘ Fin.castLE hr)

/-- Definitional expansion of `NumericalAnalysis.GenBalancedTruncation.truncProjRight`. -/
theorem truncProjRight_def {N l p : ℕ} (bt : GenBalancedTruncation N l p N)
    (r : ℕ) (hr : r ≤ N) :
    bt.truncProjRight r hr =
      btProjRight bt.R (bt.V₁.submatrix id (Fin.castLE hr)) (bt.σ ∘ Fin.castLE hr) := rfl

/-- Truncated order-`r` reduced stiffness matrix of a full-order
`GenBalancedTruncation N l p N`. -/
noncomputable def truncStiffness {N l p : ℕ} (bt : GenBalancedTruncation N l p N)
    (r : ℕ) (hr : r ≤ N) : Matrix (Fin r) (Fin r) ℝ :=
  btReducedStiffness (bt.truncProjLeft r hr) bt.K (bt.truncProjRight r hr)

/-- Definitional expansion of `NumericalAnalysis.GenBalancedTruncation.truncStiffness`. -/
theorem truncStiffness_def {N l p : ℕ} (bt : GenBalancedTruncation N l p N)
    (r : ℕ) (hr : r ≤ N) :
    bt.truncStiffness r hr =
      btReducedStiffness (bt.truncProjLeft r hr) bt.K (bt.truncProjRight r hr) := rfl

/-- Truncated order-`r` reduced input matrix of a full-order `GenBalancedTruncation N l p N`. -/
noncomputable def truncInput {N l p : ℕ} (bt : GenBalancedTruncation N l p N)
    (r : ℕ) (hr : r ≤ N) : Matrix (Fin r) (Fin l) ℝ :=
  btReducedInput (bt.truncProjLeft r hr) bt.M bt.Φ

/-- Definitional expansion of `NumericalAnalysis.GenBalancedTruncation.truncInput`. -/
theorem truncInput_def {N l p : ℕ} (bt : GenBalancedTruncation N l p N)
    (r : ℕ) (hr : r ≤ N) :
    bt.truncInput r hr = btReducedInput (bt.truncProjLeft r hr) bt.M bt.Φ := rfl

/-- Truncated order-`r` reduced output matrix of a full-order `GenBalancedTruncation N l p N`. -/
noncomputable def truncOutput {N l p : ℕ} (bt : GenBalancedTruncation N l p N)
    (r : ℕ) (hr : r ≤ N) : Matrix (Fin p) (Fin r) ℝ :=
  btReducedOutput bt.C (bt.truncProjRight r hr)

/-- Definitional expansion of `NumericalAnalysis.GenBalancedTruncation.truncOutput`. -/
theorem truncOutput_def {N l p : ℕ} (bt : GenBalancedTruncation N l p N)
    (r : ℕ) (hr : r ≤ N) :
    bt.truncOutput r hr = btReducedOutput bt.C (bt.truncProjRight r hr) := rfl

/-- Any bundled `GenBalancedTruncation N l p r` yields a balanced LTI realization
`(-bt.reducedStiffness, bt.reducedInput, bt.reducedOutput, bt.σ)`. -/
theorem isBalancedLTI {N l p r : ℕ} (bt : GenBalancedTruncation N l p r) :
    IsBalancedLTI (-bt.reducedStiffness) bt.reducedInput bt.reducedOutput bt.σ :=
  isBalancedLTI_btReduced bt.M bt.K bt.Φ bt.C bt.R bt.L bt.U₁ bt.V₁ bt.σ
    bt.U₂ bt.V₂ bt.σ₂ bt.controllability_gramian bt.observability_gramian
    bt.svd_eq bt.transpose_mul_U₁ bt.transpose_mul_V₁ bt.transpose_mul_U₁_U₂
    bt.transpose_mul_V₁_V₂ bt.σ_pos

/-- A full-order `GenBalancedTruncation N l p N` preserves the continuous-time output trajectory
`genLtiOutput bt.M bt.K bt.Φ bt.C u t`. -/
theorem genLtiOutput_eq {N l p : ℕ} (bt : GenBalancedTruncation N l p N)
    (u : ℝ → Fin l → ℝ) (t : ℝ) :
    genLtiOutput bt.M bt.K bt.Φ bt.C u t =
      ltiOutput (-bt.reducedStiffness) bt.reducedInput bt.reducedOutput u t :=
  btBalanced_genLtiOutput_eq bt.M bt.K bt.Φ bt.C bt.R bt.L bt.U₁ bt.V₁ bt.σ
    bt.U₂ bt.V₂ bt.σ₂ bt.svd_eq bt.transpose_mul_U₁ bt.transpose_mul_V₁
    bt.transpose_mul_U₁_U₂ bt.σ_pos u t

/-- Full-order $L^2((0, T); \mathbb{R}^l)$ control-to-output operator of `bt`. -/
noncomputable def outputCLM {N l p r : ℕ}
    (bt : GenBalancedTruncation N l p r) (T : ℝ) (hT : 0 ≤ T) :
    Lp (EuclideanSpace ℝ (Fin l)) 2 (volume.restrict (Set.Ioo 0 T)) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin p)) 2 (volume.restrict (Set.Ioo 0 T)) :=
  genLtiOutputCLM T hT bt.M bt.K bt.Φ bt.C

/-- Definitional equality for `NumericalAnalysis.GenBalancedTruncation.outputCLM`. -/
theorem outputCLM_def {N l p r : ℕ}
    (bt : GenBalancedTruncation N l p r) (T : ℝ) (hT : 0 ≤ T) :
    bt.outputCLM T hT = genLtiOutputCLM T hT bt.M bt.K bt.Φ bt.C := rfl

/-- Order-`r` truncated $L^2((0, T); \mathbb{R}^l)$ control-to-output operator of a full-order
`bt : GenBalancedTruncation N l p N` (`r ≤ N`). -/
noncomputable def truncOutputCLM {N l p : ℕ}
    (bt : GenBalancedTruncation N l p N) (r : ℕ) (hr : r ≤ N) (T : ℝ) (hT : 0 ≤ T) :
    Lp (EuclideanSpace ℝ (Fin l)) 2 (volume.restrict (Set.Ioo 0 T)) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin p)) 2 (volume.restrict (Set.Ioo 0 T)) :=
  ltiOutputCLM T hT (-bt.truncStiffness r hr) (bt.truncInput r hr) (bt.truncOutput r hr)

/-- Definitional equality for `NumericalAnalysis.GenBalancedTruncation.truncOutputCLM`. -/
theorem truncOutputCLM_def {N l p : ℕ}
    (bt : GenBalancedTruncation N l p N) (r : ℕ) (hr : r ≤ N) (T : ℝ) (hT : 0 ≤ T) :
    bt.truncOutputCLM r hr T hT =
      ltiOutputCLM T hT (-bt.truncStiffness r hr) (bt.truncInput r hr) (bt.truncOutput r hr) := rfl

/-- The full-order control-to-output operator `bt.outputCLM T hT` agrees identically with the
balanced realization operator `ltiOutputCLM T hT (-bt.reducedStiffness) ...`. -/
theorem outputCLM_eq {N l p : ℕ} (bt : GenBalancedTruncation N l p N) (T : ℝ) (hT : 0 ≤ T) :
    bt.outputCLM T hT =
      ltiOutputCLM T hT (-bt.reducedStiffness) bt.reducedInput bt.reducedOutput := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [coeFn_ltiOutputCLM T hT (-bt.M⁻¹ * bt.K) bt.Φ bt.C u,
    coeFn_ltiOutputCLM T hT (-bt.reducedStiffness) bt.reducedInput bt.reducedOutput u] with t h1 h2
  rw [outputCLM_def, genLtiOutputCLM_def]
  rw [show (ltiOutputCLM T hT (-bt.M⁻¹ * bt.K) bt.Φ bt.C u :
        ℝ → EuclideanSpace ℝ (Fin p)) t = _ from h1,
    h2, ← genLtiOutput_eq_ltiOutput, bt.genLtiOutput_eq]

/-- Glover's $L^2(0, T)$ output error bound on `bt : GenBalancedTruncation N l p N` truncated to
`r ≤ N` for all `MemLp u 2 (volume.restrict (Set.Ioo 0 T))`. -/
theorem l2Norm_genLtiOutput_sub_trunc_le_of_memLp {N l p : ℕ}
    (bt : GenBalancedTruncation N l p N) (r : ℕ) (hr : r ≤ N)
    {T : ℝ} {u : ℝ → Fin l → ℝ} (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 T))) (hT : 0 ≤ T) :
    ltiL2Norm T (fun t ↦ genLtiOutput bt.M bt.K bt.Φ bt.C u t -
      ltiOutput (-bt.truncStiffness r hr) (bt.truncInput r hr)
        (bt.truncOutput r hr) u t) ≤
      2 * (∑ j : Fin (N - r), bt.σ ⟨r + j.1, by omega⟩) * ltiL2Norm T u :=
  l2Norm_genLtiOutput_sub_btReduced_le_of_memLp bt.M bt.K bt.Φ bt.C bt.R bt.L bt.U₁ bt.V₁ bt.σ
    bt.U₂ bt.V₂ bt.σ₂ bt.controllability_gramian bt.observability_gramian
    bt.svd_eq bt.transpose_mul_U₁ bt.transpose_mul_V₁ bt.transpose_mul_U₁_U₂
    bt.transpose_mul_V₁_V₂ bt.σ_pos r hr hu hT

/-- Convenience wrapper for Glover's $L^2(0, T)$ output error bound on a full-order
`GenBalancedTruncation N l p N` truncated to order `r ≤ N` for continuous inputs `u`. -/
theorem l2Norm_genLtiOutput_sub_trunc_le {N l p : ℕ}
    (bt : GenBalancedTruncation N l p N) (r : ℕ) (hr : r ≤ N)
    {u : ℝ → Fin l → ℝ} (hu : Continuous u) {T : ℝ} (hT : 0 ≤ T) :
    ltiL2Norm T (fun t ↦ genLtiOutput bt.M bt.K bt.Φ bt.C u t -
      ltiOutput (-bt.truncStiffness r hr) (bt.truncInput r hr)
        (bt.truncOutput r hr) u t) ≤
      2 * (∑ j : Fin (N - r), bt.σ ⟨r + j.1, by omega⟩) * ltiL2Norm T u :=
  l2Norm_genLtiOutput_sub_btReduced_le bt.M bt.K bt.Φ bt.C bt.R bt.L bt.U₁ bt.V₁ bt.σ
    bt.U₂ bt.V₂ bt.σ₂ bt.controllability_gramian bt.observability_gramian
    bt.svd_eq bt.transpose_mul_U₁ bt.transpose_mul_V₁ bt.transpose_mul_U₁_U₂
    bt.transpose_mul_V₁_V₂ bt.σ_pos r hr hu hT

/-- Operator-form Glover $L^2(0, T)$ balanced truncation bound connecting `bt.outputCLM T hT` and
`bt.truncOutputCLM r hr T hT` on `Lp (EuclideanSpace ℝ (Fin l)) 2 (volume.restrict (Set.Ioo 0 T))`.
-/
theorem norm_outputCLM_sub_truncOutputCLM_le {N l p : ℕ}
    (bt : GenBalancedTruncation N l p N) (r : ℕ) (hr : r ≤ N) (T : ℝ) (hT : 0 ≤ T)
    (u : Lp (EuclideanSpace ℝ (Fin l)) 2 (volume.restrict (Set.Ioo 0 T))) :
    ‖bt.outputCLM T hT u - bt.truncOutputCLM r hr T hT u‖ ≤
      2 * (∑ j : Fin (N - r), bt.σ ⟨r + j.1, by omega⟩) * ‖u‖ := by
  obtain ⟨hA_eq, hB_eq, hC_eq⟩ := btReduced_trunc_eq bt.M bt.K bt.Φ bt.C bt.R bt.L bt.U₁ bt.V₁
    bt.σ r hr
  have hK_eq : bt.truncStiffness r hr =
      btReducedStiffness (btProjLeft bt.L (bt.U₁.submatrix id (Fin.castLE hr))
        (bt.σ ∘ Fin.castLE hr)) bt.K (btProjRight bt.R (bt.V₁.submatrix id (Fin.castLE hr))
        (bt.σ ∘ Fin.castLE hr)) := by
    rw [truncStiffness_def, truncProjLeft_def, truncProjRight_def]
  have hΦ_eq : bt.truncInput r hr =
      btReducedInput (btProjLeft bt.L (bt.U₁.submatrix id (Fin.castLE hr))
        (bt.σ ∘ Fin.castLE hr)) bt.M bt.Φ := by
    rw [truncInput_def, truncProjLeft_def]
  have hC_eq' : bt.truncOutput r hr =
      btReducedOutput bt.C (btProjRight bt.R (bt.V₁.submatrix id (Fin.castLE hr))
        (bt.σ ∘ Fin.castLE hr)) := by
    rw [truncOutput_def, truncProjRight_def]
  have hredA_eq : -bt.reducedStiffness =
      -btReducedStiffness (btProjLeft bt.L bt.U₁ bt.σ) bt.K (btProjRight bt.R bt.V₁ bt.σ) := rfl
  have hredB_eq : bt.reducedInput = btReducedInput (btProjLeft bt.L bt.U₁ bt.σ) bt.M bt.Φ := rfl
  have hredC_eq : bt.reducedOutput = btReducedOutput bt.C (btProjRight bt.R bt.V₁ bt.σ) := rfl
  rw [bt.outputCLM_eq T hT, truncOutputCLM_def, hK_eq, hΦ_eq, hC_eq', hredA_eq, hredB_eq,
    hredC_eq, ← hA_eq, ← hB_eq, ← hC_eq]
  exact norm_ltiOutputCLM_sub_trunc_le T hT r hr bt.isBalancedLTI u

end GenBalancedTruncation

end GeneralizedLTITrajectories

/-! ### 2. Linear-Quadratic Optimal Control Perturbation Bound -/

section OptimalControlPerturbation

/-- Linear-quadratic optimal control tracking objective
`lqTrackingObjective S D y_d β u = (1 / 2) * ‖(S + D) u - y_d‖ ^ 2 + (β / 2) * ‖u‖ ^ 2`
over real inner-product spaces `H_U` and `H_Y`. -/
noncomputable def lqTrackingObjective {H_U H_Y : Type*}
    [NormedAddCommGroup H_U] [InnerProductSpace ℝ H_U]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
    (S D : H_U →L[ℝ] H_Y) (y_d : H_Y) (β : ℝ) (u : H_U) : ℝ :=
  (1 / 2 : ℝ) * ‖(S + D) u - y_d‖ ^ 2 + (β / 2 : ℝ) * ‖u‖ ^ 2

/-- Definitional expansion of `NumericalAnalysis.lqTrackingObjective`. -/
theorem lqTrackingObjective_def {H_U H_Y : Type*}
    [NormedAddCommGroup H_U] [InnerProductSpace ℝ H_U]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
    (S D : H_U →L[ℝ] H_Y) (y_d : H_Y) (β : ℝ) (u : H_U) :
    lqTrackingObjective S D y_d β u =
      (1 / 2 : ℝ) * ‖(S + D) u - y_d‖ ^ 2 + (β / 2 : ℝ) * ‖u‖ ^ 2 := rfl

/-- Evaluation of `NumericalAnalysis.lqTrackingObjective` at `u = 0`. -/
@[simp, grind =] theorem lqTrackingObjective_zero {H_U H_Y : Type*}
    [NormedAddCommGroup H_U] [InnerProductSpace ℝ H_U]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
    (S D : H_U →L[ℝ] H_Y) (y_d : H_Y) (β : ℝ) :
    lqTrackingObjective S D y_d β 0 = (1 / 2 : ℝ) * ‖y_d‖ ^ 2 := by
  simp [lqTrackingObjective]

/-- Specialization of `NumericalAnalysis.lqTrackingObjective` with zero feedthrough `D = 0`. -/
@[simp, grind =] theorem lqTrackingObjective_zero_feedthrough {H_U H_Y : Type*}
    [NormedAddCommGroup H_U] [InnerProductSpace ℝ H_U]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
    (S : H_U →L[ℝ] H_Y) (y_d : H_Y) (β : ℝ) (u : H_U) :
    lqTrackingObjective S 0 y_d β u =
      (1 / 2 : ℝ) * ‖S u - y_d‖ ^ 2 + (β / 2 : ℝ) * ‖u‖ ^ 2 := by
  simp [lqTrackingObjective]

/-- Nonnegativity of `NumericalAnalysis.lqTrackingObjective` when `0 ≤ β`. -/
theorem lqTrackingObjective_nonneg {H_U H_Y : Type*}
    [NormedAddCommGroup H_U] [InnerProductSpace ℝ H_U]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
    (S D : H_U →L[ℝ] H_Y) (y_d : H_Y) {β : ℝ} (hβ : 0 ≤ β) (u : H_U) :
    0 ≤ lqTrackingObjective S D y_d β u := by
  rw [lqTrackingObjective_def]
  positivity

private lemma norm_sq_convex_combo_real {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) (θ : ℝ) :
    ‖(1 - θ) • x + θ • y‖ ^ 2 =
      (1 - θ) * ‖x‖ ^ 2 + θ * ‖y‖ ^ 2 - θ * (1 - θ) * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right]
  ring

private lemma norm_sq_add_smul_real {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x z : E) (θ : ℝ) :
    ‖x + θ • z‖ ^ 2 - ‖x‖ ^ 2 = 2 * θ * ⟪x, z⟫_ℝ + θ ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
  ring

/-- Exact quadratic convex-combination identity for `NumericalAnalysis.lqTrackingObjective`:
`J ((1 - θ) • u + θ • v) = (1 - θ) * J u + θ * J v - (θ * (1 - θ) / 2) * Q (u - v)`. -/
theorem lqTrackingObjective_convex_combo {H_U H_Y : Type*}
    [NormedAddCommGroup H_U] [InnerProductSpace ℝ H_U]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
    (S D : H_U →L[ℝ] H_Y) (y_d : H_Y) (β : ℝ) (u v : H_U) (θ : ℝ) :
    lqTrackingObjective S D y_d β ((1 - θ) • u + θ • v) =
      (1 - θ) * lqTrackingObjective S D y_d β u +
      θ * lqTrackingObjective S D y_d β v -
      (θ * (1 - θ) / 2) * (‖(S + D) (u - v)‖ ^ 2 + β * ‖u - v‖ ^ 2) := by
  have hSD : (S + D) ((1 - θ) • u + θ • v) - y_d =
      (1 - θ) • ((S + D) u - y_d) + θ • ((S + D) v - y_d) := by
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
    have hy : (1 - θ) • y_d + θ • y_d = y_d := by
      rw [← add_smul, sub_add_cancel, one_smul]
    calc (1 - θ) • (S + D) u + θ • (S + D) v - y_d
        = (1 - θ) • (S + D) u + θ • (S + D) v - ((1 - θ) • y_d + θ • y_d) := by rw [hy]
      _ = (1 - θ) • (S + D) u - (1 - θ) • y_d + (θ • (S + D) v - θ • y_d) := by abel
  have hdiff : ((S + D) u - y_d) - ((S + D) v - y_d) = (S + D) (u - v) := by
    rw [map_sub]
    abel
  rw [lqTrackingObjective_def, lqTrackingObjective_def, lqTrackingObjective_def, hSD,
    norm_sq_convex_combo_real ((S + D) u - y_d) ((S + D) v - y_d) θ,
    norm_sq_convex_combo_real u v θ, hdiff]
  ring

/-- Exact quadratic directional increment identity for `NumericalAnalysis.lqTrackingObjective`:
`J (u + θ • w) - J u = θ * L u w + (θ ^ 2 / 2) * Q w`. -/
theorem lqTrackingObjective_add_smul {H_U H_Y : Type*}
    [NormedAddCommGroup H_U] [InnerProductSpace ℝ H_U]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
    (S D : H_U →L[ℝ] H_Y) (y_d : H_Y) (β : ℝ) (u w : H_U) (θ : ℝ) :
    lqTrackingObjective S D y_d β (u + θ • w) - lqTrackingObjective S D y_d β u =
      θ * (⟪(S + D) u - y_d, (S + D) w⟫_ℝ + β * ⟪u, w⟫_ℝ) +
      (θ ^ 2 / 2) * (‖(S + D) w‖ ^ 2 + β * ‖w‖ ^ 2) := by
  have hSD : (S + D) (u + θ • w) - y_d = ((S + D) u - y_d) + θ • (S + D) w := by
    rw [map_add, map_smul]
    abel
  rw [lqTrackingObjective_def, lqTrackingObjective_def, hSD]
  calc (1 / 2 : ℝ) * ‖((S + D) u - y_d) + θ • (S + D) w‖ ^ 2 + (β / 2 : ℝ) * ‖u + θ • w‖ ^ 2 -
        ((1 / 2 : ℝ) * ‖(S + D) u - y_d‖ ^ 2 + (β / 2 : ℝ) * ‖u‖ ^ 2)
      = (1 / 2 : ℝ) * (‖((S + D) u - y_d) + θ • (S + D) w‖ ^ 2 - ‖(S + D) u - y_d‖ ^ 2) +
          (β / 2 : ℝ) * (‖u + θ • w‖ ^ 2 - ‖u‖ ^ 2) := by ring
    _ = (1 / 2 : ℝ) * (2 * θ * ⟪(S + D) u - y_d, (S + D) w⟫_ℝ + θ ^ 2 * ‖(S + D) w‖ ^ 2) +
          (β / 2 : ℝ) * (2 * θ * ⟪u, w⟫_ℝ + θ ^ 2 * ‖w‖ ^ 2) := by
          rw [norm_sq_add_smul_real, norm_sq_add_smul_real]
    _ = θ * (⟪(S + D) u - y_d, (S + D) w⟫_ℝ + β * ⟪u, w⟫_ℝ) +
          (θ ^ 2 / 2) * (‖(S + D) w‖ ^ 2 + β * ‖w‖ ^ 2) := by ring

/-- Characterization of `κ`-strong convexity of `NumericalAnalysis.lqTrackingObjective` on
`U_ad` via quadratic lower bounds on `‖(S + D) (u - v)‖ ^ 2 + β * ‖u - v‖ ^ 2`. -/
theorem lqTrackingObjective_stronglyConvex_iff {H_U H_Y : Type*}
    [NormedAddCommGroup H_U] [InnerProductSpace ℝ H_U]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
    (S D : H_U →L[ℝ] H_Y) (y_d : H_Y) (β : ℝ) (U_ad : Set H_U) (κ : ℝ) :
    (∀ u ∈ U_ad, ∀ v ∈ U_ad, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      lqTrackingObjective S D y_d β ((1 - θ) • u + θ • v) ≤
        (1 - θ) * lqTrackingObjective S D y_d β u +
        θ * lqTrackingObjective S D y_d β v -
        (κ / 2) * θ * (1 - θ) * ‖u - v‖ ^ 2) ↔
      ∀ u ∈ U_ad, ∀ v ∈ U_ad,
        κ * ‖u - v‖ ^ 2 ≤ ‖(S + D) (u - v)‖ ^ 2 + β * ‖u - v‖ ^ 2 := by
  constructor
  · intro hsc u hu v hv
    have hhalf := hsc u hu v hv (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [lqTrackingObjective_convex_combo] at hhalf
    linarith
  · intro hquad u hu v hv θ hθ
    rw [lqTrackingObjective_convex_combo]
    have hθ_nonneg : 0 ≤ θ * (1 - θ) / 2 := by
      rcases hθ with ⟨h0, h1⟩
      have h1' : 0 ≤ 1 - θ := sub_nonneg.mpr h1
      positivity
    have hmul := mul_le_mul_of_nonneg_left (hquad u hu v hv) hθ_nonneg
    have h1 : (θ * (1 - θ) / 2) * (κ * ‖u - v‖ ^ 2) = (κ / 2) * θ * (1 - θ) * ‖u - v‖ ^ 2 := by
      ring
    rw [h1] at hmul
    linarith

/-- Equivalence with Mathlib's `StrongConvexOn` for `NumericalAnalysis.lqTrackingObjective` on any
convex set `U_ad`. -/
theorem lqTrackingObjective_strongConvexOn_iff {H_U H_Y : Type*}
    [NormedAddCommGroup H_U] [InnerProductSpace ℝ H_U]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
    (S D : H_U →L[ℝ] H_Y) (y_d : H_Y) (β : ℝ) {U_ad : Set H_U}
    (hU_ad : Convex ℝ U_ad) (κ : ℝ) :
    StrongConvexOn U_ad κ (lqTrackingObjective S D y_d β) ↔
      ∀ u ∈ U_ad, ∀ v ∈ U_ad,
        κ * ‖u - v‖ ^ 2 ≤ ‖(S + D) (u - v)‖ ^ 2 + β * ‖u - v‖ ^ 2 := by
  rw [← lqTrackingObjective_stronglyConvex_iff S D y_d β U_ad κ]
  constructor
  · intro hsc u hu v hv θ hθ
    have h := hsc.2 hu hv (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ)
    simpa only [smul_eq_mul, mul_assoc, mul_left_comm] using h
  · intro hsc
    refine ⟨hU_ad, fun u hu v hv a b ha hb hab ↦ ?_⟩
    have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
    subst ha_eq
    have hb1 : b ≤ 1 := by linarith
    have h := hsc u hu v hv b ⟨hb, hb1⟩
    simpa only [smul_eq_mul, mul_assoc, mul_left_comm] using h

/-- Any `NumericalAnalysis.lqTrackingObjective` is `β`-strongly convex on every set `U_ad`. -/
theorem lqTrackingObjective_stronglyConvex_of_pos {H_U H_Y : Type*}
    [NormedAddCommGroup H_U] [InnerProductSpace ℝ H_U]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
    (S D : H_U →L[ℝ] H_Y) (y_d : H_Y) (β : ℝ) (U_ad : Set H_U) :
    ∀ u ∈ U_ad, ∀ v ∈ U_ad, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      lqTrackingObjective S D y_d β ((1 - θ) • u + θ • v) ≤
        (1 - θ) * lqTrackingObjective S D y_d β u +
        θ * lqTrackingObjective S D y_d β v -
        (β / 2) * θ * (1 - θ) * ‖u - v‖ ^ 2 := by
  rw [lqTrackingObjective_stronglyConvex_iff]
  intro u _ v _
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- First-order variational inequality for a minimizer `u_opt ∈ U_ad` of
`NumericalAnalysis.lqTrackingObjective S D y_d β` over a convex set `U_ad`:
`0 ≤ ⟪(S + D) u_opt - y_d, (S + D) (v - u_opt)⟫_ℝ + β * ⟪u_opt, v - u_opt⟫_ℝ` for all
`v ∈ U_ad`. -/
theorem lqTrackingObjective_variational_ineq_of_isMinOn {H_U H_Y : Type*}
    [NormedAddCommGroup H_U] [InnerProductSpace ℝ H_U]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
    (S D : H_U →L[ℝ] H_Y) (y_d : H_Y) (β : ℝ) {U_ad : Set H_U}
    (hU_ad : Convex ℝ U_ad) {u_opt v : H_U} (hu : u_opt ∈ U_ad) (hv : v ∈ U_ad)
    (hmin : IsMinOn (lqTrackingObjective S D y_d β) U_ad u_opt) :
    0 ≤ ⟪(S + D) u_opt - y_d, (S + D) (v - u_opt)⟫_ℝ + β * ⟪u_opt, v - u_opt⟫_ℝ := by
  set L : ℝ := ⟪(S + D) u_opt - y_d, (S + D) (v - u_opt)⟫_ℝ + β * ⟪u_opt, v - u_opt⟫_ℝ
  set Q : ℝ := ‖(S + D) (v - u_opt)‖ ^ 2 + β * ‖v - u_opt‖ ^ 2
  by_contra hL_not
  have hL : L < 0 := lt_of_not_ge hL_not
  set M : ℝ := |Q| + 1
  have hM_pos : 0 < M := by positivity
  have hQM : Q ≤ M := (le_abs_self Q).trans (lt_add_one |Q|).le
  set θ : ℝ := min (1 / 2) ((-L) / M)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos (neg_pos.mpr hL) hM_pos)
  have hθ_le_half : θ ≤ 1 / 2 := min_le_left _ _
  have hθ_le_div : θ ≤ (-L) / M := min_le_right _ _
  have hmem : (1 - θ) • u_opt + θ • v ∈ U_ad :=
    hU_ad hu hv (by linarith) hθ_pos.le (by ring)
  have hcombo_eq : (1 - θ) • u_opt + θ • v = u_opt + θ • (v - u_opt) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hdiff_nonneg : 0 ≤ lqTrackingObjective S D y_d β (u_opt + θ • (v - u_opt)) -
      lqTrackingObjective S D y_d β u_opt := sub_nonneg.mpr (hmin (hcombo_eq ▸ hmem))
  rw [lqTrackingObjective_add_smul] at hdiff_nonneg
  have hfactor : θ * L + (θ ^ 2 / 2) * Q = θ * (L + (θ / 2) * Q) := by ring
  rw [hfactor] at hdiff_nonneg
  have hlin_nonneg : 0 ≤ L + (θ / 2) * Q := nonneg_of_mul_nonneg_right hdiff_nonneg hθ_pos
  have hq_bound1 : (θ / 2) * Q ≤ (θ / 2) * M :=
    mul_le_mul_of_nonneg_left hQM (by positivity)
  have hq_bound2 : (θ / 2) * M ≤ (((-L) / M) / 2) * M :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hθ_le_div (by norm_num)) hM_pos.le
  have hq_simp : (((-L) / M) / 2) * M = (-L) / 2 := by
    have hM_ne : M ≠ 0 := hM_pos.ne'
    field_simp
  linarith

/-- **Linear-quadratic optimal control perturbation bound** (Antil, Heinkenschloss, Hoppe, and
Sorensen 2010, Corollary 1): if `U_ad` is convex, `u_opt ∈ U_ad` minimizes
`lqTrackingObjective S D y_d β` over `U_ad`, `u_red_opt ∈ U_ad` minimizes
`lqTrackingObjective S_red D y_d β` over `U_ad`, `lqTrackingObjective S D y_d β` is `κ`-strongly
convex on `U_ad` (`0 < κ`), `‖S + D‖ ≤ c`, and `‖S u - S_red u‖ ≤ δ * ‖u‖` for all `u` (`0 ≤ δ`),
then
`‖u_opt - u_red_opt‖ ≤ (δ / κ) * (c * ‖u_red_opt‖ + ‖(S_red + D) u_red_opt - y_d‖)`. -/
theorem norm_sub_le_of_lqTrackingObjective_min {H_U H_Y : Type*}
    [NormedAddCommGroup H_U] [InnerProductSpace ℝ H_U]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
    (S S_red D : H_U →L[ℝ] H_Y) (y_d : H_Y) (β : ℝ)
    {U_ad : Set H_U} (hU_ad : Convex ℝ U_ad)
    {u_opt u_red_opt : H_U} (hu_opt : u_opt ∈ U_ad) (hu_red_opt : u_red_opt ∈ U_ad)
    (hmin_opt : IsMinOn (lqTrackingObjective S D y_d β) U_ad u_opt)
    (hmin_red : IsMinOn (lqTrackingObjective S_red D y_d β) U_ad u_red_opt)
    {κ : ℝ} (hκ : 0 < κ)
    (hsc : ∀ u ∈ U_ad, ∀ v ∈ U_ad, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      lqTrackingObjective S D y_d β ((1 - θ) • u + θ • v) ≤
        (1 - θ) * lqTrackingObjective S D y_d β u +
        θ * lqTrackingObjective S D y_d β v -
        (κ / 2) * θ * (1 - θ) * ‖u - v‖ ^ 2)
    {c : ℝ} (hc : ‖S + D‖ ≤ c)
    {δ : ℝ} (hδ : 0 ≤ δ) (hdiff : ∀ u : H_U, ‖S u - S_red u‖ ≤ δ * ‖u‖) :
    ‖u_opt - u_red_opt‖ ≤
      (δ / κ) * (c * ‖u_red_opt‖ + ‖(S_red + D) u_red_opt - y_d‖) := by
  set w : H_U := u_opt - u_red_opt
  have hquad : κ * ‖w‖ ^ 2 ≤ ‖(S + D) w‖ ^ 2 + β * ‖w‖ ^ 2 :=
    (lqTrackingObjective_stronglyConvex_iff S D y_d β U_ad κ).mp hsc
      u_opt hu_opt u_red_opt hu_red_opt
  have hvi_opt : 0 ≤ ⟪(S + D) u_opt - y_d, (S + D) (-w)⟫_ℝ + β * ⟪u_opt, -w⟫_ℝ := by
    have hneg : u_red_opt - u_opt = -w := by simp [w]
    rw [← hneg]
    exact lqTrackingObjective_variational_ineq_of_isMinOn S D y_d β hU_ad hu_opt hu_red_opt hmin_opt
  have hvi_opt' : ⟪(S + D) u_opt - y_d, (S + D) w⟫_ℝ + β * ⟪u_opt, w⟫_ℝ ≤ 0 := by
    rw [map_neg, inner_neg_right, inner_neg_right] at hvi_opt
    linarith
  have hvi_red :
      0 ≤ ⟪(S_red + D) u_red_opt - y_d, (S_red + D) w⟫_ℝ + β * ⟪u_red_opt, w⟫_ℝ :=
    lqTrackingObjective_variational_ineq_of_isMinOn S_red D y_d β hU_ad
      hu_red_opt hu_opt hmin_red
  have hquad_eq : ‖(S + D) w‖ ^ 2 + β * ‖w‖ ^ 2 =
      (⟪(S + D) u_opt - y_d, (S + D) w⟫_ℝ + β * ⟪u_opt, w⟫_ℝ) -
      (⟪(S + D) u_red_opt - y_d, (S + D) w⟫_ℝ + β * ⟪u_red_opt, w⟫_ℝ) := by
    have h1 : ⟪(S + D) u_opt - y_d, (S + D) w⟫_ℝ -
        ⟪(S + D) u_red_opt - y_d, (S + D) w⟫_ℝ = ‖(S + D) w‖ ^ 2 := by
      rw [← inner_sub_left, ← real_inner_self_eq_norm_sq ((S + D) w)]
      congr 1
      rw [map_sub]
      abel
    have h2 : β * ⟪u_opt, w⟫_ℝ - β * ⟪u_red_opt, w⟫_ℝ = β * ‖w‖ ^ 2 := by
      rw [← mul_sub, ← inner_sub_left, ← real_inner_self_eq_norm_sq w]
    linarith
  have hinner_le : ‖(S + D) w‖ ^ 2 + β * ‖w‖ ^ 2 ≤
      ⟪(S_red + D) u_red_opt - y_d, (S_red + D) w⟫_ℝ -
      ⟪(S + D) u_red_opt - y_d, (S + D) w⟫_ℝ := by
    linarith
  have hsplit : ⟪(S_red + D) u_red_opt - y_d, (S_red + D) w⟫_ℝ -
      ⟪(S + D) u_red_opt - y_d, (S + D) w⟫_ℝ =
      ⟪S_red u_red_opt - S u_red_opt, (S + D) w⟫_ℝ +
      ⟪(S_red + D) u_red_opt - y_d, S_red w - S w⟫_ℝ := by
    have ha : ⟪(S_red + D) u_red_opt - y_d, (S + D) w⟫_ℝ -
        ⟪(S + D) u_red_opt - y_d, (S + D) w⟫_ℝ =
        ⟪S_red u_red_opt - S u_red_opt, (S + D) w⟫_ℝ := by
      rw [← inner_sub_left]
      congr 1
      simp only [add_apply]
      abel
    have hb : ⟪(S_red + D) u_red_opt - y_d, (S_red + D) w⟫_ℝ -
        ⟪(S_red + D) u_red_opt - y_d, (S + D) w⟫_ℝ =
        ⟪(S_red + D) u_red_opt - y_d, S_red w - S w⟫_ℝ := by
      rw [← inner_sub_right]
      congr 1
      simp only [add_apply]
      abel
    linarith
  have hcs1 : ⟪S_red u_red_opt - S u_red_opt, (S + D) w⟫_ℝ ≤
      (δ * ‖u_red_opt‖) * (c * ‖w‖) := by
    have hcs := real_inner_le_norm (S_red u_red_opt - S u_red_opt) ((S + D) w)
    have hd1 : ‖S_red u_red_opt - S u_red_opt‖ ≤ δ * ‖u_red_opt‖ := by
      rw [norm_sub_rev]
      exact hdiff u_red_opt
    have hd2 : ‖(S + D) w‖ ≤ c * ‖w‖ :=
      ((S + D).le_opNorm w).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg w))
    exact hcs.trans (mul_le_mul hd1 hd2 (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _)))
  have hcs2 : ⟪(S_red + D) u_red_opt - y_d, S_red w - S w⟫_ℝ ≤
      ‖(S_red + D) u_red_opt - y_d‖ * (δ * ‖w‖) := by
    have hcs := real_inner_le_norm ((S_red + D) u_red_opt - y_d) (S_red w - S w)
    have hd : ‖S_red w - S w‖ ≤ δ * ‖w‖ := by
      rw [norm_sub_rev]
      exact hdiff w
    exact hcs.trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  have hsq_bound : κ * ‖w‖ ^ 2 ≤
      δ * (c * ‖u_red_opt‖ + ‖(S_red + D) u_red_opt - y_d‖) * ‖w‖ := by
    calc κ * ‖w‖ ^ 2
        ≤ ‖(S + D) w‖ ^ 2 + β * ‖w‖ ^ 2 := hquad
      _ ≤ ⟪(S_red + D) u_red_opt - y_d, (S_red + D) w⟫_ℝ -
            ⟪(S + D) u_red_opt - y_d, (S + D) w⟫_ℝ := hinner_le
      _ = ⟪S_red u_red_opt - S u_red_opt, (S + D) w⟫_ℝ +
            ⟪(S_red + D) u_red_opt - y_d, S_red w - S w⟫_ℝ := hsplit
      _ ≤ (δ * ‖u_red_opt‖) * (c * ‖w‖) +
            ‖(S_red + D) u_red_opt - y_d‖ * (δ * ‖w‖) := add_le_add hcs1 hcs2
      _ = δ * (c * ‖u_red_opt‖ + ‖(S_red + D) u_red_opt - y_d‖) * ‖w‖ := by ring
  by_cases hw : ‖w‖ = 0
  · rw [hw]
    have hc_nonneg : 0 ≤ c := (norm_nonneg (S + D)).trans hc
    positivity
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    have hlin : κ * ‖w‖ ≤ δ * (c * ‖u_red_opt‖ + ‖(S_red + D) u_red_opt - y_d‖) := by
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
    linarith

/-- **Balanced truncation linear-quadratic optimal control perturbation bound**
(Antil, Heinkenschloss, Hoppe, and Sorensen 2010, Corollary 1): for any full-order generalized
balanced truncation decomposition `bt : GenBalancedTruncation N l p N`, truncation order `r ≤ N`,
horizon `0 ≤ T`, feedthrough operator `D`, tracking target `y_d`, regularization `β`, and convex
admissible control set `U_ad` in `Lp (EuclideanSpace ℝ (Fin l)) 2 (volume.restrict (Set.Ioo 0 T))`,
if `u_opt ∈ U_ad` minimizes the full-order objective for `bt.outputCLM T hT` (which is `κ`-strongly
convex on `U_ad`, `0 < κ`, with `‖bt.outputCLM T hT + D‖ ≤ c`), and `u_red_opt ∈ U_ad` minimizes
the reduced-order objective for `bt.truncOutputCLM r hr T hT`, then
`‖u_opt - u_red_opt‖ ≤ (2 / κ) * (c * ‖u_red_opt‖ + ‖(S_red + D) u_red_opt - y_d‖) * ∑ σ_j`. -/
theorem norm_sub_le_of_lqTrackingObjective_min_bt {N l p : ℕ}
    (bt : GenBalancedTruncation N l p N) (r : ℕ) (hr : r ≤ N) (T : ℝ) (hT : 0 ≤ T)
    (D : Lp (EuclideanSpace ℝ (Fin l)) 2 (volume.restrict (Set.Ioo 0 T)) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin p)) 2 (volume.restrict (Set.Ioo 0 T)))
    (y_d : Lp (EuclideanSpace ℝ (Fin p)) 2 (volume.restrict (Set.Ioo 0 T))) (β : ℝ)
    {U_ad : Set (Lp (EuclideanSpace ℝ (Fin l)) 2 (volume.restrict (Set.Ioo 0 T)))}
    (hU_ad : Convex ℝ U_ad)
    {u_opt u_red_opt : Lp (EuclideanSpace ℝ (Fin l)) 2 (volume.restrict (Set.Ioo 0 T))}
    (hu_opt : u_opt ∈ U_ad) (hu_red_opt : u_red_opt ∈ U_ad)
    (hmin_opt : IsMinOn (lqTrackingObjective (bt.outputCLM T hT) D y_d β) U_ad u_opt)
    (hmin_red : IsMinOn (lqTrackingObjective (bt.truncOutputCLM r hr T hT) D y_d β) U_ad u_red_opt)
    {κ : ℝ} (hκ : 0 < κ)
    (hsc : ∀ u ∈ U_ad, ∀ v ∈ U_ad, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      lqTrackingObjective (bt.outputCLM T hT) D y_d β ((1 - θ) • u + θ • v) ≤
        (1 - θ) * lqTrackingObjective (bt.outputCLM T hT) D y_d β u +
        θ * lqTrackingObjective (bt.outputCLM T hT) D y_d β v -
        (κ / 2) * θ * (1 - θ) * ‖u - v‖ ^ 2)
    {c : ℝ} (hc : ‖bt.outputCLM T hT + D‖ ≤ c) :
    ‖u_opt - u_red_opt‖ ≤
      (2 / κ) * (c * ‖u_red_opt‖ + ‖(bt.truncOutputCLM r hr T hT + D) u_red_opt - y_d‖) *
        ∑ j : Fin (N - r), bt.σ ⟨r + j.1, by omega⟩ := by
  have hδ : 0 ≤ 2 * ∑ j : Fin (N - r), bt.σ ⟨r + j.1, by omega⟩ :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ (bt.σ_pos _).le)
  have h := norm_sub_le_of_lqTrackingObjective_min (bt.outputCLM T hT) (bt.truncOutputCLM r hr T hT)
    D y_d β hU_ad hu_opt hu_red_opt hmin_opt hmin_red hκ hsc hc hδ
    (bt.norm_outputCLM_sub_truncOutputCLM_le r hr T hT)
  have hrhs : ((2 * ∑ j : Fin (N - r), bt.σ ⟨r + j.1, by omega⟩) / κ) *
      (c * ‖u_red_opt‖ + ‖(bt.truncOutputCLM r hr T hT + D) u_red_opt - y_d‖) =
      (2 / κ) * (c * ‖u_red_opt‖ + ‖(bt.truncOutputCLM r hr T hT + D) u_red_opt - y_d‖) *
        ∑ j : Fin (N - r), bt.σ ⟨r + j.1, by omega⟩ := by
    ring
  exact hrhs ▸ h

end OptimalControlPerturbation

/-! ### 3. Concrete Non-Vacuity and Exact-Equality Sharpness Examples -/

section ConcreteWitnesses

/-- **Concrete non-vacuity and exact-equality sharpness example on `H_U = ℝ, H_Y = ℝ`**:
with `S = id`, `S_red = 0`, `D = 0`, `y_d = 2`, `β = 1`, `U_ad = Set.univ`, `u_opt = 1`, and
`u_red_opt = 0`, all hypotheses of `norm_sub_le_of_lqTrackingObjective_min` hold with
`κ = 2`, `c = 1`, and `δ = 1`, and the perturbation bound is achieved with **exact equality**:
`‖u_opt - u_red_opt‖ = 1 = (1 / 2) * (1 * ‖u_red_opt‖ + ‖(S_red + D) u_red_opt - y_d‖)`. -/
theorem lqTrackingObjective_ocp_witness_real :
    let S : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ;
    let S_red : ℝ →L[ℝ] ℝ := 0;
    let D : ℝ →L[ℝ] ℝ := 0;
    let y_d : ℝ := 2;
    let β : ℝ := 1;
    let U_ad : Set ℝ := Set.univ;
    let u_opt : ℝ := 1;
    let u_red_opt : ℝ := 0;
    let κ : ℝ := 2;
    let c : ℝ := 1;
    let δ : ℝ := 1;
    Convex ℝ U_ad ∧
      u_opt ∈ U_ad ∧
      u_red_opt ∈ U_ad ∧
      IsMinOn (lqTrackingObjective S D y_d β) U_ad u_opt ∧
      IsMinOn (lqTrackingObjective S_red D y_d β) U_ad u_red_opt ∧
      0 < κ ∧
      (∀ u ∈ U_ad, ∀ v ∈ U_ad, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        lqTrackingObjective S D y_d β ((1 - θ) • u + θ • v) ≤
          (1 - θ) * lqTrackingObjective S D y_d β u +
          θ * lqTrackingObjective S D y_d β v -
          (κ / 2) * θ * (1 - θ) * ‖u - v‖ ^ 2) ∧
      ‖S + D‖ ≤ c ∧
      0 ≤ δ ∧
      (∀ u : ℝ, ‖S u - S_red u‖ ≤ δ * ‖u‖) ∧
      ‖u_opt - u_red_opt‖ =
        (δ / κ) * (c * ‖u_red_opt‖ + ‖(S_red + D) u_red_opt - y_d‖) := by
  dsimp only
  let S : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let S_red : ℝ →L[ℝ] ℝ := 0
  let D : ℝ →L[ℝ] ℝ := 0
  have hmin_opt : IsMinOn (lqTrackingObjective S D 2 1) Set.univ (1 : ℝ) := by
    intro u _
    calc lqTrackingObjective S D 2 1 1
        = 1 := by simp [lqTrackingObjective_def, S, D]; norm_num
      _ ≤ 1 + (u - 1) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = lqTrackingObjective S D 2 1 u := by simp [lqTrackingObjective_def, S, D]; ring
  have hmin_red : IsMinOn (lqTrackingObjective S_red D 2 1) Set.univ (0 : ℝ) := by
    intro u _
    calc lqTrackingObjective S_red D 2 1 0
        = 2 := by simp [lqTrackingObjective_def, S_red, D]; norm_num
      _ ≤ 2 + (1 / 2 : ℝ) * u ^ 2 := le_add_of_nonneg_right (by positivity)
      _ = lqTrackingObjective S_red D 2 1 u := by simp [lqTrackingObjective_def, S_red, D]; ring
  have hsc : ∀ u ∈ (Set.univ : Set ℝ), ∀ v ∈ (Set.univ : Set ℝ), ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      lqTrackingObjective S D 2 1 ((1 - θ) • u + θ • v) ≤
        (1 - θ) * lqTrackingObjective S D 2 1 u +
        θ * lqTrackingObjective S D 2 1 v -
        (2 / 2) * θ * (1 - θ) * ‖u - v‖ ^ 2 := by
    rw [lqTrackingObjective_stronglyConvex_iff]
    intro u _ v _
    simp only [S, D, add_zero, ContinuousLinearMap.id_apply, Real.norm_eq_abs, sq_abs]
    nlinarith
  have hnorm_SD : ‖S + D‖ ≤ (1 : ℝ) := by
    rw [add_zero]
    exact ContinuousLinearMap.norm_id_le
  have hdiff : ∀ u : ℝ, ‖S u - S_red u‖ ≤ (1 : ℝ) * ‖u‖ := by
    intro u
    simp [S, S_red]
  have heq : ‖(1 : ℝ) - 0‖ =
      ((1 : ℝ) / 2) * (1 * ‖(0 : ℝ)‖ + ‖(S_red + D) 0 - 2‖) := by
    simp only [S_red, D, add_zero, zero_apply, sub_zero, zero_sub, norm_neg, Real.norm_eq_abs]
    norm_num
  exact ⟨convex_univ, Set.mem_univ _, Set.mem_univ _, hmin_opt, hmin_red, by norm_num, hsc,
    hnorm_SD, by norm_num, hdiff, heq⟩

/-- **Nonzero-minimizer, nonzero-feedthrough exact-equality sharpness witness on
`H_U = ℝ, H_Y = ℝ`**: with `S = id`, `S_red = 0`, `D = -(1 / 2) • id`, `y_d = 1`, `β = 3 / 4`,
`U_ad = Set.univ`, `u_opt = 1 / 2`, and `u_red_opt = -1 / 2`, all hypotheses of
`norm_sub_le_of_lqTrackingObjective_min` hold with strictly positive constants `κ = 1`,
`c = 1 / 2`, `δ = 1`, `‖u_red_opt‖ = 1 / 2`, and `‖(S_red + D) u_red_opt - y_d‖ = 3 / 4`,
and the bound holds with **exact equality** `1 = 1`. -/
theorem lqTrackingObjective_ocp_sharpness_nonzero_witness_real :
    let S : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ;
    let S_red : ℝ →L[ℝ] ℝ := 0;
    let D : ℝ →L[ℝ] ℝ := -(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ;
    let y_d : ℝ := 1;
    let β : ℝ := 3 / 4;
    let U_ad : Set ℝ := Set.univ;
    let u_opt : ℝ := 1 / 2;
    let u_red_opt : ℝ := -1 / 2;
    let κ : ℝ := 1;
    let c : ℝ := 1 / 2;
    let δ : ℝ := 1;
    Convex ℝ U_ad ∧
      u_opt ∈ U_ad ∧
      u_red_opt ∈ U_ad ∧
      IsMinOn (lqTrackingObjective S D y_d β) U_ad u_opt ∧
      IsMinOn (lqTrackingObjective S_red D y_d β) U_ad u_red_opt ∧
      0 < κ ∧
      (∀ u ∈ U_ad, ∀ v ∈ U_ad, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        lqTrackingObjective S D y_d β ((1 - θ) • u + θ • v) ≤
          (1 - θ) * lqTrackingObjective S D y_d β u +
          θ * lqTrackingObjective S D y_d β v -
          (κ / 2) * θ * (1 - θ) * ‖u - v‖ ^ 2) ∧
      ‖S + D‖ ≤ c ∧
      0 ≤ δ ∧
      (∀ u : ℝ, ‖S u - S_red u‖ ≤ δ * ‖u‖) ∧
      ‖u_opt - u_red_opt‖ =
        (δ / κ) * (c * ‖u_red_opt‖ + ‖(S_red + D) u_red_opt - y_d‖) := by
  dsimp only
  let S : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let S_red : ℝ →L[ℝ] ℝ := 0
  let D : ℝ →L[ℝ] ℝ := -(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hmin_opt : IsMinOn (lqTrackingObjective S D 1 (3 / 4)) Set.univ (1 / 2 : ℝ) := by
    intro u _
    calc lqTrackingObjective S D 1 (3 / 4) (1 / 2)
        = 3 / 8 := by simp [lqTrackingObjective_def, S, D]; norm_num
      _ ≤ 3 / 8 + (1 / 2 : ℝ) * (u - 1 / 2) ^ 2 :=
          le_add_of_nonneg_right (by positivity)
      _ = lqTrackingObjective S D 1 (3 / 4) u := by
          simp [lqTrackingObjective_def, S, D]; ring
  have hmin_red : IsMinOn (lqTrackingObjective S_red D 1 (3 / 4)) Set.univ (-1 / 2 : ℝ) := by
    intro u _
    calc lqTrackingObjective S_red D 1 (3 / 4) (-1 / 2)
        = 3 / 8 := by simp [lqTrackingObjective_def, S_red, D]; norm_num
      _ ≤ 3 / 8 + (1 / 2 : ℝ) * (u + 1 / 2) ^ 2 :=
          le_add_of_nonneg_right (by positivity)
      _ = lqTrackingObjective S_red D 1 (3 / 4) u := by
          simp [lqTrackingObjective_def, S_red, D]; ring
  have hsc : ∀ u ∈ (Set.univ : Set ℝ), ∀ v ∈ (Set.univ : Set ℝ), ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      lqTrackingObjective S D 1 (3 / 4) ((1 - θ) • u + θ • v) ≤
        (1 - θ) * lqTrackingObjective S D 1 (3 / 4) u +
        θ * lqTrackingObjective S D 1 (3 / 4) v -
        (1 / 2) * θ * (1 - θ) * ‖u - v‖ ^ 2 := by
    rw [lqTrackingObjective_stronglyConvex_iff]
    intro u _ v _
    simp only [S, D, add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
    nlinarith
  have hnorm_SD : ‖S + D‖ ≤ (1 / 2 : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
    simp only [S, D, add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      Real.norm_eq_abs]
    rw [show u + -(1 / 2 : ℝ) * u = (1 / 2 : ℝ) * u by ring, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hdiff : ∀ u : ℝ, ‖S u - S_red u‖ ≤ (1 : ℝ) * ‖u‖ := by
    intro u
    simp [S, S_red]
  have heq : ‖(1 / 2 : ℝ) - (-1 / 2)‖ =
      ((1 : ℝ) / 1) * ((1 / 2) * ‖(-1 / 2 : ℝ)‖ + ‖(S_red + D) (-1 / 2) - 1‖) := by
    simp only [S_red, D, zero_add, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      Real.norm_eq_abs]
    norm_num
  exact ⟨convex_univ, Set.mem_univ _, Set.mem_univ _, hmin_opt, hmin_red, by norm_num, hsc,
    hnorm_SD, by norm_num, hdiff, heq⟩

/-- **Concrete `Fin 2` non-identity mass generalized balanced truncation trajectory witness**:
for `M = diagonal ![2, 1]`, `K = diagonal ![1, 25 / 2]`, `Φ = diagonal ![4, 10]`,
`C = diagonal ![1, 5]`, `R = diagonal ![4, 2]`, and `L = diagonal ![1 / 2, 1]`, constructs a
full-order `bt : GenBalancedTruncation 2 2 2 2` with Hankel singular values `σ = ![4, 2]` and
verifies Glover's $L^2(0, T)$ output error bound for rank-1 truncation (`r = 1 ≤ 2`):
`ltiL2Norm T (y_out - y_red_out) ≤ 4 * ltiL2Norm T u`. -/
theorem genLtiOutput_btReduced_witness_fin_two {u : ℝ → Fin 2 → ℝ} (hu : Continuous u)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ bt : GenBalancedTruncation 2 2 2 2,
      bt.M = diagonal ![2, 1] ∧
      bt.K = diagonal ![1, 25 / 2] ∧
      bt.Φ = diagonal ![4, 10] ∧
      bt.C = diagonal ![1, 5] ∧
      bt.σ = ![4, 2] ∧
      ltiL2Norm T (fun t ↦ genLtiOutput bt.M bt.K bt.Φ bt.C u t -
        ltiOutput (-bt.truncStiffness 1 (by decide : 1 ≤ 2))
          (bt.truncInput 1 (by decide : 1 ≤ 2))
          (bt.truncOutput 1 (by decide : 1 ≤ 2)) u t) ≤
        4 * ltiL2Norm T u := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  let K : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 25 / 2]
  let Φ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 10]
  let C : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 5]
  let R : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 2]
  let L : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 2, 1]
  let U₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let V₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let σ : Fin 2 → ℝ := ![4, 2]
  let U₂ : Matrix (Fin 2) (Fin 0) ℝ := Matrix.of fun _ j ↦ Fin.elim0 j
  let V₂ : Matrix (Fin 2) (Fin 0) ℝ := Matrix.of fun _ j ↦ Fin.elim0 j
  let σ₂ : Fin 0 → ℝ := fun j ↦ Fin.elim0 j
  have hM : Mᵀ = M := diagonal_transpose _
  have hP : IsGenControllabilityGramian M K Φ (R * Rᵀ) := by
    rw [isGenControllabilityGramian_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, K, Φ, R] <;> norm_num
  have hQ : IsGenObservabilityGramian M K C (L * Lᵀ) := by
    rw [isGenObservabilityGramian_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, K, C, L] <;> norm_num
  have hSVD : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, M, R, U₁, V₁, σ]
  have hU₁ : U₁ᵀ * U₁ = 1 := by simp [U₁]
  have hV₁ : V₁ᵀ * V₁ = 1 := by simp [V₁]
  have hU₁₂ : U₁ᵀ * U₂ = 0 := by ext i j; exact Fin.elim0 j
  have hV₁₂ : V₁ᵀ * V₂ = 0 := by ext i j; exact Fin.elim0 j
  have hσ : ∀ i : Fin 2, 0 < σ i := fun i ↦ by fin_cases i <;> norm_num [σ]
  let bt : GenBalancedTruncation 2 2 2 2 := {
    kL := 2
    kR := 2
    kRem := 0
    M := M
    K := K
    Φ := Φ
    C := C
    R := R
    L := L
    U₁ := U₁
    V₁ := V₁
    σ := σ
    U₂ := U₂
    V₂ := V₂
    σ₂ := σ₂
    symm_M := hM
    controllability_gramian := hP
    observability_gramian := hQ
    svd_eq := hSVD
    transpose_mul_U₁ := hU₁
    transpose_mul_V₁ := hV₁
    transpose_mul_U₁_U₂ := hU₁₂
    transpose_mul_V₁_V₂ := hV₁₂
    σ_pos := hσ
  }
  refine ⟨bt, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have hbound := bt.l2Norm_genLtiOutput_sub_trunc_le 1 (by decide : 1 ≤ 2) hu hT
  have hsum : 2 * (∑ j : Fin (2 - 1), bt.σ ⟨1 + j.1, by omega⟩) = (4 : ℝ) := by
    simp [bt, σ]
    norm_num
  rwa [hsum] at hbound

end ConcreteWitnesses

end NumericalAnalysis
