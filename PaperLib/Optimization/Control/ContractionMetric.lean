module

public import PaperLib.Optimization.Conic.SProcedure
public import PaperLib.Optimization.Control.OutputGain
public import PaperLib.Optimization.Control.Passivity.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix

/-!
# Control Contraction Metrics, Virtual Embeddings, and Differential $L_2$-Gain Theory

Coordinate-free foundations for continuous-time exponential trajectory stability, universal
stabilizability on trajectory subsets, virtual system embeddings, finite-horizon $L_2$-gain
bounds, uniformly bounded Riemannian matrix fields, inverse-metric differentiation, dual-primal
contraction linear matrix inequality (LMI) equivalences, pointwise Finsler feedback synthesis,
and $3 \times 3$ block Schur-complement differential $L_2$-gain dissipation.

## Main declarations

- **Stability, embeddings, and $L_2$ gain**: `Dynamics.IsGloballyExpStableAt`,
  `Dynamics.IsGloballyExpStableAt.norm_sub_le_of_nonneg`,
  `Dynamics.IsGloballyExpStableAt.norm_sub_le_of_isForwardControlTrajectoryOn`,
  `Dynamics.IsGloballyExpStableAt.one_le_of_ne`,
  `Dynamics.IsGloballyExpStableAt.tendsto_norm_sub_zero`,
  `Dynamics.isGloballyExpStableAt_of_storage_deriv`,
  `Dynamics.IsSubsetUniversallyStabilizable`, `Dynamics.IsVirtualEmbedding`,
  `Dynamics.IsAugmentedVirtualEmbedding`, `Dynamics.HasL2GainBoundAt`,
  `Dynamics.HasL2GainBoundAt.integral_le_of_nonneg`,
  `Dynamics.hasL2GainBoundAt_of_differential_dissipation`,
  `Dynamics.HasSubsetUniversalL2GainBound`.
- **Matrix fields, inverse derivatives, and contraction LMIs**:
  `Dynamics.IsUniformlyBoundedMatrixField`, `Dynamics.IsUniformlyBoundedMatrixField.posDef`,
  `Dynamics.IsUniformlyBoundedMatrixField.isUnit`,
  `Dynamics.IsUniformlyBoundedMatrixField.inv`, `Dynamics.hasDerivAt_matrix_inv_of_isUnit`,
  `Dynamics.hasDerivAt_matrix_inv_of_posDef`, `Dynamics.hasDerivAt_matrix_inv_apply_of_isUnit`,
  `Dynamics.hasDerivAt_matrix_inv_apply_of_posDef`, `Dynamics.dualContractionLMI_le_zero_iff`,
  `Dynamics.neg_dualContractionLMI_posDef_iff`, `Dynamics.ccm_perpendicular_of_dualLMI`,
  `Dynamics.ccm_perpendicular_strict_of_dualLMI`,
  `Dynamics.exists_nonneg_neg_sub_posDef_of_ker_mulVec`, `Dynamics.finsler_contraction_gain`,
  `Dynamics.finsler_dualContractionLMI`, `Dynamics.rvccm_lmi_implies_differential_dissipation`,
  `Dynamics.rvccm_lmi_strict_implies_differential_dissipation`.
- **Non-vacuity and sharpness witnesses**: `Dynamics.isGloballyExpStableAt_exp_witness`,
  `Dynamics.not_isGloballyExpStableAt_const_witness`,
  `Dynamics.isUniformlyBoundedMatrixField_fin_two_witness`,
  `Dynamics.finsler_and_dualContractionLMI_fin_two_witness`,
  `Dynamics.not_ccm_perpendicular_without_orthogonality_fin_two`,
  `Dynamics.rvccm_lmi_fin_two_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Matrix MatrixOrder

namespace Dynamics

/-! ### 1. Exponential Stability, Behavioral Embeddings, and L2 Gain -/

section StabilityAndEmbeddings

/-- `x` is globally exponentially stable relative to `xStar` with overshoot `R > 0` and decay
rate `lam > 0`: for every `t > 0`, `‖x t - xStar t‖ ≤ R * Real.exp (-lam * t) * ‖x 0 - xStar 0‖`.
-/
def IsGloballyExpStableAt {X : Type*} [SeminormedAddCommGroup X]
    (x xStar : ℝ → X) (R lam : ℝ) : Prop :=
  0 < R ∧ 0 < lam ∧ ∀ t : ℝ, 0 < t → ‖x t - xStar t‖ ≤ R * Real.exp (-lam * t) * ‖x 0 - xStar 0‖

/-- Definitional unfolding of `Dynamics.IsGloballyExpStableAt`. -/
theorem isGloballyExpStableAt_def {X : Type*} [SeminormedAddCommGroup X]
    (x xStar : ℝ → X) (R lam : ℝ) :
    IsGloballyExpStableAt x xStar R lam =
      (0 < R ∧ 0 < lam ∧
        ∀ t : ℝ, 0 < t → ‖x t - xStar t‖ ≤ R * Real.exp (-lam * t) * ‖x 0 - xStar 0‖) := by
  rw [IsGloballyExpStableAt]

/-- Characterization of `Dynamics.IsGloballyExpStableAt`. -/
@[simp, grind =] theorem isGloballyExpStableAt_iff {X : Type*} [SeminormedAddCommGroup X]
    {x xStar : ℝ → X} {R lam : ℝ} :
    IsGloballyExpStableAt x xStar R lam ↔
      0 < R ∧ 0 < lam ∧
        ∀ t : ℝ, 0 < t → ‖x t - xStar t‖ ≤ R * Real.exp (-lam * t) * ‖x 0 - xStar 0‖ := by
  rw [isGloballyExpStableAt_def]

/-- Extending `IsGloballyExpStableAt` from `t > 0` to `t ≥ 0` via right-continuity at `0`. -/
theorem IsGloballyExpStableAt.norm_sub_le_of_nonneg {X : Type*} [SeminormedAddCommGroup X]
    {x xStar : ℝ → X} {R lam : ℝ} (hstab : IsGloballyExpStableAt x xStar R lam)
    (hx : ContinuousWithinAt x (Ici 0) 0) (hxStar : ContinuousWithinAt xStar (Ici 0) 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x t - xStar t‖ ≤ R * Real.exp (-lam * t) * ‖x 0 - xStar 0‖ := by
  rw [isGloballyExpStableAt_iff] at hstab
  rcases eq_or_lt_of_le ht with rfl | hpos
  · have h_lhs : Tendsto (fun s ↦ ‖x s - xStar s‖) (nhdsWithin 0 (Ioi 0))
        (nhds ‖x 0 - xStar 0‖) :=
      ((hx.sub hxStar).norm).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have h_rhs : Tendsto (fun s ↦ R * Real.exp (-lam * s) * ‖x 0 - xStar 0‖)
        (nhdsWithin 0 (Ioi 0)) (nhds (R * Real.exp (-lam * 0) * ‖x 0 - xStar 0‖)) :=
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
        continuous_const).continuousWithinAt
    exact le_of_tendsto_of_tendsto h_lhs h_rhs
      (eventually_nhdsWithin_of_forall fun s hs ↦ hstab.2.2 s hs)
  · exact hstab.2.2 t hpos

/-- Extending `IsGloballyExpStableAt` to `t ≥ 0` for forward control trajectories on `[0, ∞)`. -/
theorem IsGloballyExpStableAt.norm_sub_le_of_isForwardControlTrajectoryOn
    {X U UStar : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → U → X} {fStar : X → UStar → X} {x xStar : ℝ → X} {u : ℝ → U}
    {uStar : ℝ → UStar} {R lam : ℝ} (hstab : IsGloballyExpStableAt x xStar R lam)
    (hx : PaperLib.Dynamics.IsForwardControlTrajectoryOn f x u (Ici 0))
    (hxStar : PaperLib.Dynamics.IsForwardControlTrajectoryOn fStar xStar uStar (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x t - xStar t‖ ≤ R * Real.exp (-lam * t) * ‖x 0 - xStar 0‖ :=
  hstab.norm_sub_le_of_nonneg (hx.continuousOn 0 (mem_Ici.mpr le_rfl))
    (hxStar.continuousOn 0 (mem_Ici.mpr le_rfl)) ht

/-- When `x` and `xStar` are right-continuous at `0` and `x 0 ≠ xStar 0`, `1 ≤ R`. -/
theorem IsGloballyExpStableAt.one_le_of_ne {X : Type*} [NormedAddCommGroup X]
    {x xStar : ℝ → X} {R lam : ℝ} (hstab : IsGloballyExpStableAt x xStar R lam)
    (hx : ContinuousWithinAt x (Ici 0) 0) (hxStar : ContinuousWithinAt xStar (Ici 0) 0)
    (hne : x 0 ≠ xStar 0) : 1 ≤ R := by
  have h0 := hstab.norm_sub_le_of_nonneg hx hxStar le_rfl
  rw [mul_zero, Real.exp_zero, mul_one] at h0
  have hpos : 0 < ‖x 0 - xStar 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using h0) hpos

/-- Exponential stability implies asymptotic convergence `‖x t - xStar t‖ → 0` as `t → ∞`. -/
theorem IsGloballyExpStableAt.tendsto_norm_sub_zero {X : Type*} [SeminormedAddCommGroup X]
    {x xStar : ℝ → X} {R lam : ℝ} (hstab : IsGloballyExpStableAt x xStar R lam) :
    Tendsto (fun t ↦ ‖x t - xStar t‖) atTop (nhds 0) := by
  rw [isGloballyExpStableAt_iff] at hstab
  have h_exp : Tendsto (fun t : ℝ ↦ R * Real.exp (-lam * t) * ‖x 0 - xStar 0‖)
      atTop (nhds 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -lam * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hstab.2.1) tendsto_id
    simpa only [Function.comp_def, mul_zero, zero_mul] using
      ((tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hneg)).mul tendsto_const_nhds)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_exp
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_atTop.mpr ⟨1, fun t ht ↦ hstab.2.2 t (by linarith)⟩)

/-- Differential Lyapunov / contraction decay bound: if `V` is continuous on `[0, ∞)` with
`a₁ * ‖x t - xStar t‖ ^ 2 ≤ V t`, `V 0 ≤ a₂ * ‖x 0 - xStar 0‖ ^ 2`, and right derivative
`V' ≤ -(2 * lam) * V t` on `[0, ∞)`, then `x` satisfies `IsGloballyExpStableAt x xStar
(Real.sqrt (a₂ / a₁)) lam`. -/
theorem isGloballyExpStableAt_of_storage_deriv {X : Type*} [SeminormedAddCommGroup X]
    {x xStar : ℝ → X} {V : ℝ → ℝ} {a₁ a₂ lam : ℝ}
    (ha₁ : 0 < a₁) (hle : a₁ ≤ a₂) (hlam : 0 < lam)
    (hV_cont : ContinuousOn V (Ici 0))
    (hV_lo : ∀ t ≥ 0, a₁ * ‖x t - xStar t‖ ^ 2 ≤ V t)
    (hV_hi0 : V 0 ≤ a₂ * ‖x 0 - xStar 0‖ ^ 2)
    (hV_deriv : ∀ t ∈ Ici (0 : ℝ),
      ∃ V' : ℝ, HasDerivWithinAt V V' (Ici 0) t ∧ V' ≤ -(2 * lam) * V t) :
    IsGloballyExpStableAt x xStar (Real.sqrt (a₂ / a₁)) lam := by
  have ha₂ : 0 < a₂ := lt_of_lt_of_le ha₁ hle
  rw [isGloballyExpStableAt_iff]
  refine ⟨Real.sqrt_pos.mpr (div_pos ha₂ ha₁), hlam, fun t ht ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * lam * s) * V s
  let g' : ℝ → ℝ := fun s ↦
    Real.exp (2 * lam * s) * (2 * lam) * V s + Real.exp (2 * lam * s) * deriv V s
  have hg_cont : ContinuousOn g (Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hV_cont
  have hg_anti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g') (convex_Ici 0) hg_cont ?_
      (fun s hs ↦ ?_)
    · intro s hs
      obtain ⟨V', hV', _⟩ := hV_deriv s (interior_subset hs)
      have hV_at : HasDerivAt V V' s := hV'.hasDerivAt (mem_interior_iff_mem_nhds.mp hs)
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * lam * r))
          (Real.exp (2 * lam * s) * (2 * lam)) s := by
        simpa only [Function.comp_def, mul_one] using
          (Real.hasDerivAt_exp (2 * lam * s)).comp s ((hasDerivAt_id s).const_mul (2 * lam))
      simpa only [g', hV_at.deriv] using (hexp.fun_mul hV_at).hasDerivWithinAt
    · obtain ⟨V', hV', hle'⟩ := hV_deriv s (interior_subset hs)
      have hV_at : HasDerivAt V V' s := hV'.hasDerivAt (mem_interior_iff_mem_nhds.mp hs)
      dsimp only [g']
      rw [hV_at.deriv]
      nlinarith [Real.exp_pos (2 * lam * s)]
  have hg_le : g t ≤ g 0 := hg_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht.le
  have hg0 : g 0 = V 0 := by simp [g]
  have h_mul : Real.exp (2 * lam * t) * (a₁ * ‖x t - xStar t‖ ^ 2) ≤ a₂ * ‖x 0 - xStar 0‖ ^ 2 :=
    calc Real.exp (2 * lam * t) * (a₁ * ‖x t - xStar t‖ ^ 2)
        ≤ g t := mul_le_mul_of_nonneg_left (hV_lo t ht.le) (Real.exp_pos _).le
      _ ≤ V 0 := hg0 ▸ hg_le
      _ ≤ a₂ * ‖x 0 - xStar 0‖ ^ 2 := hV_hi0
  have hexp_sq : Real.exp (-(2 * lam * t)) = (Real.exp (-lam * t)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hsq : ‖x t - xStar t‖ ^ 2 ≤
      (a₂ / a₁) * (Real.exp (-lam * t)) ^ 2 * ‖x 0 - xStar 0‖ ^ 2 := by
    have hinv : a₁ * ‖x t - xStar t‖ ^ 2 ≤
        Real.exp (-(2 * lam * t)) * (a₂ * ‖x 0 - xStar 0‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_left h_mul (Real.exp_pos (-(2 * lam * t))).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
    rw [hexp_sq] at hinv
    have hdiv : ‖x t - xStar t‖ ^ 2 ≤
        (Real.exp (-lam * t) ^ 2 * (a₂ * ‖x 0 - xStar 0‖ ^ 2)) / a₁ :=
      (le_div_iff₀ ha₁).mpr (by linarith)
    have hrhs_eq : (Real.exp (-lam * t) ^ 2 * (a₂ * ‖x 0 - xStar 0‖ ^ 2)) / a₁ =
        (a₂ / a₁) * (Real.exp (-lam * t)) ^ 2 * ‖x 0 - xStar 0‖ ^ 2 := by ring
    exact hrhs_eq ▸ hdiv
  have hrhs_sq : (Real.sqrt (a₂ / a₁) * Real.exp (-lam * t) * ‖x 0 - xStar 0‖) ^ 2 =
      (a₂ / a₁) * (Real.exp (-lam * t)) ^ 2 * ‖x 0 - xStar 0‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos ha₂ ha₁).le]
  rw [← hrhs_sq] at hsq
  calc ‖x t - xStar t‖ = Real.sqrt (‖x t - xStar t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((Real.sqrt (a₂ / a₁) * Real.exp (-lam * t) * ‖x 0 - xStar 0‖) ^ 2) :=
      Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (a₂ / a₁) * Real.exp (-lam * t) * ‖x 0 - xStar 0‖ :=
      Real.sqrt_sq (by positivity)

/-- Universal exponential stabilizability of `ẋ = f(x, u)` on state-input domain `(Xset, Uset)`
over the reference trajectory subset `BStar` under feedback controller `κ(x, x*, u*)`, with
uniform overshoot `R > 0` and decay rate `lam > 0`. -/
def IsSubsetUniversallyStabilizable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → U → X) (Xset : Set X) (Uset : Set U)
    (BStar : Set ((ℝ → X) × (ℝ → U))) (κ : X → X → U → U) : Prop :=
  ∃ R > 0, ∃ lam > 0,
    ∀ p ∈ BStar,
      PaperLib.Dynamics.IsForwardControlTrajectoryOn f p.1 p.2 (Ici 0) →
      MapsTo p.1 (Ici 0) Xset → MapsTo p.2 (Ici 0) Uset →
      ∀ x : ℝ → X,
        PaperLib.Dynamics.IsForwardControlTrajectoryOn f x
          (fun t ↦ κ (x t) (p.1 t) (p.2 t)) (Ici 0) →
        MapsTo x (Ici 0) Xset → MapsTo (fun t ↦ κ (x t) (p.1 t) (p.2 t)) (Ici 0) Uset →
        IsGloballyExpStableAt x p.1 R lam

/-- Definitional unfolding of `Dynamics.IsSubsetUniversallyStabilizable`. -/
theorem isSubsetUniversallyStabilizable_def {X U : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (f : X → U → X) (Xset : Set X) (Uset : Set U)
    (BStar : Set ((ℝ → X) × (ℝ → U))) (κ : X → X → U → U) :
    IsSubsetUniversallyStabilizable f Xset Uset BStar κ =
      (∃ R > 0, ∃ lam > 0,
        ∀ p ∈ BStar,
          PaperLib.Dynamics.IsForwardControlTrajectoryOn f p.1 p.2 (Ici 0) →
          MapsTo p.1 (Ici 0) Xset → MapsTo p.2 (Ici 0) Uset →
          ∀ x : ℝ → X,
            PaperLib.Dynamics.IsForwardControlTrajectoryOn f x
              (fun t ↦ κ (x t) (p.1 t) (p.2 t)) (Ici 0) →
            MapsTo x (Ici 0) Xset → MapsTo (fun t ↦ κ (x t) (p.1 t) (p.2 t)) (Ici 0) Uset →
            IsGloballyExpStableAt x p.1 R lam) := by
  rw [IsSubsetUniversallyStabilizable]

/-- Characterization of `Dynamics.IsSubsetUniversallyStabilizable`. -/
@[simp, grind =] theorem isSubsetUniversallyStabilizable_iff {X U : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → U → X} {Xset : Set X} {Uset : Set U}
    {BStar : Set ((ℝ → X) × (ℝ → U))} {κ : X → X → U → U} :
    IsSubsetUniversallyStabilizable f Xset Uset BStar κ ↔
      ∃ R > 0, ∃ lam > 0,
        ∀ p ∈ BStar,
          PaperLib.Dynamics.IsForwardControlTrajectoryOn f p.1 p.2 (Ici 0) →
          MapsTo p.1 (Ici 0) Xset → MapsTo p.2 (Ici 0) Uset →
          ∀ x : ℝ → X,
            PaperLib.Dynamics.IsForwardControlTrajectoryOn f x
              (fun t ↦ κ (x t) (p.1 t) (p.2 t)) (Ici 0) →
            MapsTo x (Ici 0) Xset → MapsTo (fun t ↦ κ (x t) (p.1 t) (p.2 t)) (Ici 0) Uset →
            IsGloballyExpStableAt x p.1 R lam := by
  rw [isSubsetUniversallyStabilizable_def]

/-- Shrinking the reference subset `BStar' ⊆ BStar` and domain `(Xset', Uset') ⊆ (Xset, Uset)`
preserves universal stabilizability. -/
theorem IsSubsetUniversallyStabilizable.mono {X U : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → U → X} {Xset Xset' : Set X} {Uset Uset' : Set U}
    {BStar BStar' : Set ((ℝ → X) × (ℝ → U))} {κ : X → X → U → U}
    (h : IsSubsetUniversallyStabilizable f Xset Uset BStar κ)
    (hX : Xset' ⊆ Xset) (hU : Uset' ⊆ Uset) (hB : BStar' ⊆ BStar) :
    IsSubsetUniversallyStabilizable f Xset' Uset' BStar' κ := by
  rw [isSubsetUniversallyStabilizable_iff] at h ⊢
  obtain ⟨R, hR, lam, hlam, hstab⟩ := h
  exact ⟨R, hR, lam, hlam, fun p hp hpt hpX hpU x hx hxX hxU ↦
    hstab p (hB hp) hpt (hpX.mono_right hX) (hpU.mono_right hU) x hx
      (hxX.mono_right hX) (hxU.mono_right hU)⟩

/-- `F : X → X → U → X` is a virtual embedding of `f : X → U → X` on `Xset × Uset` if
`F x x u = f x u` for all `x ∈ Xset` and `u ∈ Uset`. -/
def IsVirtualEmbedding {X U : Type*} (f : X → U → X) (F : X → X → U → X)
    (Xset : Set X) (Uset : Set U) : Prop :=
  ∀ x ∈ Xset, ∀ u ∈ Uset, F x x u = f x u

/-- Definitional unfolding of `Dynamics.IsVirtualEmbedding`. -/
theorem isVirtualEmbedding_def {X U : Type*} (f : X → U → X) (F : X → X → U → X)
    (Xset : Set X) (Uset : Set U) :
    IsVirtualEmbedding f F Xset Uset = (∀ x ∈ Xset, ∀ u ∈ Uset, F x x u = f x u) := by
  rw [IsVirtualEmbedding]

/-- Characterization of `Dynamics.IsVirtualEmbedding`. -/
@[simp, grind =] theorem isVirtualEmbedding_iff {X U : Type*} {f : X → U → X}
    {F : X → X → U → X} {Xset : Set X} {Uset : Set U} :
    IsVirtualEmbedding f F Xset Uset ↔ ∀ x ∈ Xset, ∀ u ∈ Uset, F x x u = f x u := by
  rw [isVirtualEmbedding_def]

/-- Any curve `(x, u)` in `Xset × Uset` is a forward trajectory of `f` on `s` if and only if it
solves the diagonal virtual dynamics `HasDerivWithinAt x (F (x t) (x t) (u t)) s t`. -/
theorem IsVirtualEmbedding.isForwardControlTrajectoryOn_iff {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → U → X} {F : X → X → U → X}
    {Xset : Set X} {Uset : Set U} (hF : IsVirtualEmbedding f F Xset Uset)
    {x : ℝ → X} {u : ℝ → U} {s : Set ℝ} (hx : MapsTo x s Xset) (hu : MapsTo u s Uset) :
    PaperLib.Dynamics.IsForwardControlTrajectoryOn f x u s ↔
      PaperLib.Dynamics.IsForwardControlTrajectoryOn (fun z (xu : X × U) ↦ F z xu.1 xu.2)
        x (fun t ↦ (x t, u t)) s := by
  rw [isVirtualEmbedding_iff] at hF
  simp only [PaperLib.Dynamics.isForwardControlTrajectoryOn_iff]
  exact forall₂_congr fun t ht ↦ by rw [hF (x t) (hx ht) (u t) (hu ht)]

/-- `F` and `H` form an augmented virtual embedding of plant `(f, h)` on `Xset × Uset × Dset` if
`F x x u d = f x u d` and `H x x u d = h x u d` for all `(x, u, d) ∈ Xset × Uset × Dset`. -/
def IsAugmentedVirtualEmbedding {X U D Z : Type*}
    (f : X → U → D → X) (h : X → U → D → Z)
    (F : X → X → U → D → X) (H : X → X → U → D → Z)
    (Xset : Set X) (Uset : Set U) (Dset : Set D) : Prop :=
  ∀ x ∈ Xset, ∀ u ∈ Uset, ∀ d ∈ Dset, F x x u d = f x u d ∧ H x x u d = h x u d

/-- Definitional unfolding of `Dynamics.IsAugmentedVirtualEmbedding`. -/
theorem isAugmentedVirtualEmbedding_def {X U D Z : Type*}
    (f : X → U → D → X) (h : X → U → D → Z)
    (F : X → X → U → D → X) (H : X → X → U → D → Z)
    (Xset : Set X) (Uset : Set U) (Dset : Set D) :
    IsAugmentedVirtualEmbedding f h F H Xset Uset Dset =
      (∀ x ∈ Xset, ∀ u ∈ Uset, ∀ d ∈ Dset, F x x u d = f x u d ∧ H x x u d = h x u d) := by
  rw [IsAugmentedVirtualEmbedding]

/-- Characterization of `Dynamics.IsAugmentedVirtualEmbedding`. -/
@[simp, grind =] theorem isAugmentedVirtualEmbedding_iff {X U D Z : Type*}
    {f : X → U → D → X} {h : X → U → D → Z}
    {F : X → X → U → D → X} {H : X → X → U → D → Z}
    {Xset : Set X} {Uset : Set U} {Dset : Set D} :
    IsAugmentedVirtualEmbedding f h F H Xset Uset Dset ↔
      ∀ x ∈ Xset, ∀ u ∈ Uset, ∀ d ∈ Dset, F x x u d = f x u d ∧ H x x u d = h x u d := by
  rw [isAugmentedVirtualEmbedding_def]

/-- Fixing an admissible disturbance `d ∈ Dset` in an augmented virtual embedding restricts to a
state-input virtual embedding `IsVirtualEmbedding`. -/
theorem IsAugmentedVirtualEmbedding.toIsVirtualEmbedding {X U D Z : Type*}
    {f : X → U → D → X} {h : X → U → D → Z}
    {F : X → X → U → D → X} {H : X → X → U → D → Z}
    {Xset : Set X} {Uset : Set U} {Dset : Set D}
    (hFH : IsAugmentedVirtualEmbedding f h F H Xset Uset Dset) {d : D} (hd : d ∈ Dset) :
    IsVirtualEmbedding (fun x u ↦ f x u d) (fun y x u ↦ F y x u d) Xset Uset := by
  rw [isAugmentedVirtualEmbedding_iff] at hFH
  rw [isVirtualEmbedding_iff]
  exact fun x hx u hu ↦ (hFH x hx u hu d hd).1

/-- Along any `(x, u, d)` mapping into `Xset × Uset × Dset`, an augmented virtual embedding
matches both forward trajectory derivatives and outputs identically. -/
theorem IsAugmentedVirtualEmbedding.trajectory_output_eq {X U D Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → U → D → X} {h : X → U → D → Z}
    {F : X → X → U → D → X} {H : X → X → U → D → Z}
    {Xset : Set X} {Uset : Set U} {Dset : Set D}
    (hFH : IsAugmentedVirtualEmbedding f h F H Xset Uset Dset)
    {x : ℝ → X} {u : ℝ → U} {d : ℝ → D} {s : Set ℝ}
    (hx : MapsTo x s Xset) (hu : MapsTo u s Uset) (hd : MapsTo d s Dset) :
    (PaperLib.Dynamics.IsForwardControlTrajectoryOn (fun z (ud : U × D) ↦ f z ud.1 ud.2)
        x (fun t ↦ (u t, d t)) s ↔
      PaperLib.Dynamics.IsForwardControlTrajectoryOn
        (fun z (xud : X × U × D) ↦ F z xud.1 xud.2.1 xud.2.2)
        x (fun t ↦ (x t, u t, d t)) s) ∧
      ∀ t ∈ s, H (x t) (x t) (u t) (d t) = h (x t) (u t) (d t) := by
  rw [isAugmentedVirtualEmbedding_iff] at hFH
  refine ⟨?_, fun t ht ↦ (hFH (x t) (hx ht) (u t) (hu ht) (d t) (hd ht)).2⟩
  simp only [PaperLib.Dynamics.isForwardControlTrajectoryOn_iff]
  exact forall₂_congr fun t ht ↦ by rw [(hFH (x t) (hx ht) (u t) (hu ht) (d t) (hd ht)).1]

/-- Finite-horizon incremental $L_2$-gain bound between output difference `z - zStar` and
disturbance difference `d - dStar` with gain `α ≥ 0` and nonnegative initial-state penalty `β`
satisfying `β x x = 0`. -/
def HasL2GainBoundAt {X D Z : Type*} [SeminormedAddCommGroup D] [SeminormedAddCommGroup Z]
    (z zStar : ℝ → Z) (d dStar : ℝ → D) (x0 xStar0 : X) (α : ℝ) (β : X → X → ℝ) : Prop :=
  0 ≤ α ∧ (∀ x : X, β x x = 0) ∧ (∀ x₁ x₂ : X, 0 ≤ β x₁ x₂) ∧
    ∀ T : ℝ, 0 < T →
      IntervalIntegrable (fun t ↦ ‖z t - zStar t‖ ^ 2) volume 0 T ∧
      IntervalIntegrable (fun t ↦ ‖d t - dStar t‖ ^ 2) volume 0 T ∧
      ∫ t in (0 : ℝ)..T, ‖z t - zStar t‖ ^ 2 ≤
        α ^ 2 * (∫ t in (0 : ℝ)..T, ‖d t - dStar t‖ ^ 2) + β x0 xStar0

/-- Definitional unfolding of `Dynamics.HasL2GainBoundAt`. -/
theorem hasL2GainBoundAt_def {X D Z : Type*} [SeminormedAddCommGroup D] [SeminormedAddCommGroup Z]
    (z zStar : ℝ → Z) (d dStar : ℝ → D) (x0 xStar0 : X) (α : ℝ) (β : X → X → ℝ) :
    HasL2GainBoundAt z zStar d dStar x0 xStar0 α β =
      (0 ≤ α ∧ (∀ x : X, β x x = 0) ∧ (∀ x₁ x₂ : X, 0 ≤ β x₁ x₂) ∧
        ∀ T : ℝ, 0 < T →
          IntervalIntegrable (fun t ↦ ‖z t - zStar t‖ ^ 2) volume 0 T ∧
          IntervalIntegrable (fun t ↦ ‖d t - dStar t‖ ^ 2) volume 0 T ∧
          ∫ t in (0 : ℝ)..T, ‖z t - zStar t‖ ^ 2 ≤
            α ^ 2 * (∫ t in (0 : ℝ)..T, ‖d t - dStar t‖ ^ 2) + β x0 xStar0) := by
  rw [HasL2GainBoundAt]

/-- Characterization of `Dynamics.HasL2GainBoundAt`. -/
@[simp, grind =] theorem hasL2GainBoundAt_iff {X D Z : Type*}
    [SeminormedAddCommGroup D] [SeminormedAddCommGroup Z]
    {z zStar : ℝ → Z} {d dStar : ℝ → D} {x0 xStar0 : X} {α : ℝ} {β : X → X → ℝ} :
    HasL2GainBoundAt z zStar d dStar x0 xStar0 α β ↔
      0 ≤ α ∧ (∀ x : X, β x x = 0) ∧ (∀ x₁ x₂ : X, 0 ≤ β x₁ x₂) ∧
        ∀ T : ℝ, 0 < T →
          IntervalIntegrable (fun t ↦ ‖z t - zStar t‖ ^ 2) volume 0 T ∧
          IntervalIntegrable (fun t ↦ ‖d t - dStar t‖ ^ 2) volume 0 T ∧
          ∫ t in (0 : ℝ)..T, ‖z t - zStar t‖ ^ 2 ≤
            α ^ 2 * (∫ t in (0 : ℝ)..T, ‖d t - dStar t‖ ^ 2) + β x0 xStar0 := by
  rw [hasL2GainBoundAt_def]

/-- Extending `HasL2GainBoundAt` to every `T ≥ 0`. -/
theorem HasL2GainBoundAt.integral_le_of_nonneg {X D Z : Type*}
    [SeminormedAddCommGroup D] [SeminormedAddCommGroup Z]
    {z zStar : ℝ → Z} {d dStar : ℝ → D} {x0 xStar0 : X} {α : ℝ} {β : X → X → ℝ}
    (hgain : HasL2GainBoundAt z zStar d dStar x0 xStar0 α β) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, ‖z t - zStar t‖ ^ 2 ≤
      α ^ 2 * (∫ t in (0 : ℝ)..T, ‖d t - dStar t‖ ^ 2) + β x0 xStar0 := by
  rw [hasL2GainBoundAt_iff] at hgain
  rcases eq_or_lt_of_le hT with rfl | hpos
  · simp only [intervalIntegral.integral_same, mul_zero, zero_add]
    exact hgain.2.2.1 x0 xStar0
  · exact (hgain.2.2.2 T hpos).2.2

/-- Integrating a differential $L_2$-gain dissipation inequality along `[0, T]` yields
`HasL2GainBoundAt`. -/
theorem hasL2GainBoundAt_of_differential_dissipation {X D Z : Type*}
    [SeminormedAddCommGroup D] [SeminormedAddCommGroup Z]
    {z zStar : ℝ → Z} {d dStar : ℝ → D} {x0 xStar0 : X} {α : ℝ} {β : X → X → ℝ}
    {V V' : ℝ → ℝ} (hα : 0 < α) (hβ_diag : ∀ x : X, β x x = 0)
    (hβ_nonneg : ∀ x₁ x₂ : X, 0 ≤ β x₁ x₂)
    (hV_nonneg : ∀ t ≥ 0, 0 ≤ V t) (hV0 : α * V 0 ≤ β x0 xStar0)
    (hz_int : ∀ T > 0, IntervalIntegrable (fun t ↦ ‖z t - zStar t‖ ^ 2) volume 0 T)
    (hd_int : ∀ T > 0, IntervalIntegrable (fun t ↦ ‖d t - dStar t‖ ^ 2) volume 0 T)
    (hV'_int : ∀ T > 0, IntervalIntegrable V' volume 0 T)
    (hV_deriv : ∀ t ≥ 0, HasDerivAt V (V' t) t)
    (hdiss : ∀ t ≥ 0, V' t ≤ -(1 / α) * ‖z t - zStar t‖ ^ 2 + α * ‖d t - dStar t‖ ^ 2) :
    HasL2GainBoundAt z zStar d dStar x0 xStar0 α β := by
  rw [hasL2GainBoundAt_iff]
  refine ⟨hα.le, hβ_diag, hβ_nonneg, fun T hT ↦ ⟨hz_int T hT, hd_int T hT, ?_⟩⟩
  have hftc : ∫ t in (0 : ℝ)..T, V' t = V T - V 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hV_deriv t (by rw [uIcc_of_le hT.le] at ht; exact ht.1))
      (hV'_int T hT)
  have hrhs_int : IntervalIntegrable
      (fun t ↦ -(1 / α) * ‖z t - zStar t‖ ^ 2 + α * ‖d t - dStar t‖ ^ 2) volume 0 T :=
    ((hz_int T hT).const_mul (-(1 / α))).add ((hd_int T hT).const_mul α)
  have hmono := intervalIntegral.integral_mono_on hT.le (hV'_int T hT) hrhs_int
    fun t ht ↦ hdiss t ht.1
  rw [hftc, intervalIntegral.integral_add ((hz_int T hT).const_mul _) ((hd_int T hT).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hVT := hV_nonneg T hT.le
  have hscale := mul_le_mul_of_nonneg_left (show -(V 0) ≤
    -(1 / α) * (∫ t in (0 : ℝ)..T, ‖z t - zStar t‖ ^ 2) +
      α * (∫ t in (0 : ℝ)..T, ‖d t - dStar t‖ ^ 2) by linarith) hα.le
  have hα_ne : α ≠ 0 := hα.ne'
  have hcalc1 : α * (-(1 / α) * (∫ t in (0 : ℝ)..T, ‖z t - zStar t‖ ^ 2) +
      α * (∫ t in (0 : ℝ)..T, ‖d t - dStar t‖ ^ 2)) =
      -(∫ t in (0 : ℝ)..T, ‖z t - zStar t‖ ^ 2) +
        α ^ 2 * (∫ t in (0 : ℝ)..T, ‖d t - dStar t‖ ^ 2) := by
    field_simp [hα_ne]
  rw [hcalc1] at hscale
  linarith

/-- Universal finite-horizon $L_2$-gain bound `α` for an augmented plant `(f, h)` over reference
behaviors `BStar` on `(Xset, Uset, Dset)` under feedback controller `κ`, with a uniform penalty
function `β : X → X → ℝ`. -/
def HasSubsetUniversalL2GainBound {X U D Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup D] [SeminormedAddCommGroup Z]
    (f : X → U → D → X) (h : X → U → D → Z) (Xset : Set X) (Uset : Set U) (Dset : Set D)
    (BStar : Set ((ℝ → X) × (ℝ → U) × (ℝ → D))) (κ : X → X → U → U) (α : ℝ) : Prop :=
  ∃ β : X → X → ℝ, 0 ≤ α ∧ (∀ x : X, β x x = 0) ∧ (∀ x₁ x₂ : X, 0 ≤ β x₁ x₂) ∧
    ∀ p ∈ BStar,
      PaperLib.Dynamics.IsForwardControlTrajectoryOn (fun x (ud : U × D) ↦ f x ud.1 ud.2)
        p.1 (fun t ↦ (p.2.1 t, p.2.2 t)) (Ici 0) →
      MapsTo p.1 (Ici 0) Xset → MapsTo p.2.1 (Ici 0) Uset → MapsTo p.2.2 (Ici 0) Dset →
      ∀ (x : ℝ → X) (d : ℝ → D),
        PaperLib.Dynamics.IsForwardControlTrajectoryOn (fun x (ud : U × D) ↦ f x ud.1 ud.2)
          x (fun t ↦ (κ (x t) (p.1 t) (p.2.1 t), d t)) (Ici 0) →
        MapsTo x (Ici 0) Xset → MapsTo (fun t ↦ κ (x t) (p.1 t) (p.2.1 t)) (Ici 0) Uset →
        MapsTo d (Ici 0) Dset →
        HasL2GainBoundAt (fun t ↦ h (x t) (κ (x t) (p.1 t) (p.2.1 t)) (d t))
          (fun t ↦ h (p.1 t) (p.2.1 t) (p.2.2 t)) d p.2.2 (x 0) (p.1 0) α β

/-- Definitional unfolding of `Dynamics.HasSubsetUniversalL2GainBound`. -/
theorem hasSubsetUniversalL2GainBound_def {X U D Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup D] [SeminormedAddCommGroup Z]
    (f : X → U → D → X) (h : X → U → D → Z) (Xset : Set X) (Uset : Set U) (Dset : Set D)
    (BStar : Set ((ℝ → X) × (ℝ → U) × (ℝ → D))) (κ : X → X → U → U) (α : ℝ) :
    HasSubsetUniversalL2GainBound f h Xset Uset Dset BStar κ α =
      (∃ β : X → X → ℝ, 0 ≤ α ∧ (∀ x : X, β x x = 0) ∧ (∀ x₁ x₂ : X, 0 ≤ β x₁ x₂) ∧
        ∀ p ∈ BStar,
          PaperLib.Dynamics.IsForwardControlTrajectoryOn (fun x (ud : U × D) ↦ f x ud.1 ud.2)
            p.1 (fun t ↦ (p.2.1 t, p.2.2 t)) (Ici 0) →
          MapsTo p.1 (Ici 0) Xset → MapsTo p.2.1 (Ici 0) Uset → MapsTo p.2.2 (Ici 0) Dset →
          ∀ (x : ℝ → X) (d : ℝ → D),
            PaperLib.Dynamics.IsForwardControlTrajectoryOn (fun x (ud : U × D) ↦ f x ud.1 ud.2)
              x (fun t ↦ (κ (x t) (p.1 t) (p.2.1 t), d t)) (Ici 0) →
            MapsTo x (Ici 0) Xset → MapsTo (fun t ↦ κ (x t) (p.1 t) (p.2.1 t)) (Ici 0) Uset →
            MapsTo d (Ici 0) Dset →
            HasL2GainBoundAt (fun t ↦ h (x t) (κ (x t) (p.1 t) (p.2.1 t)) (d t))
              (fun t ↦ h (p.1 t) (p.2.1 t) (p.2.2 t)) d p.2.2 (x 0) (p.1 0) α β) := by
  rw [HasSubsetUniversalL2GainBound]

/-- Characterization of `Dynamics.HasSubsetUniversalL2GainBound`. -/
@[simp, grind =] theorem hasSubsetUniversalL2GainBound_iff {X U D Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup D] [SeminormedAddCommGroup Z]
    {f : X → U → D → X} {h : X → U → D → Z} {Xset : Set X} {Uset : Set U} {Dset : Set D}
    {BStar : Set ((ℝ → X) × (ℝ → U) × (ℝ → D))} {κ : X → X → U → U} {α : ℝ} :
    HasSubsetUniversalL2GainBound f h Xset Uset Dset BStar κ α ↔
      ∃ β : X → X → ℝ, 0 ≤ α ∧ (∀ x : X, β x x = 0) ∧ (∀ x₁ x₂ : X, 0 ≤ β x₁ x₂) ∧
        ∀ p ∈ BStar,
          PaperLib.Dynamics.IsForwardControlTrajectoryOn (fun x (ud : U × D) ↦ f x ud.1 ud.2)
            p.1 (fun t ↦ (p.2.1 t, p.2.2 t)) (Ici 0) →
          MapsTo p.1 (Ici 0) Xset → MapsTo p.2.1 (Ici 0) Uset → MapsTo p.2.2 (Ici 0) Dset →
          ∀ (x : ℝ → X) (d : ℝ → D),
            PaperLib.Dynamics.IsForwardControlTrajectoryOn (fun x (ud : U × D) ↦ f x ud.1 ud.2)
              x (fun t ↦ (κ (x t) (p.1 t) (p.2.1 t), d t)) (Ici 0) →
            MapsTo x (Ici 0) Xset → MapsTo (fun t ↦ κ (x t) (p.1 t) (p.2.1 t)) (Ici 0) Uset →
            MapsTo d (Ici 0) Dset →
            HasL2GainBoundAt (fun t ↦ h (x t) (κ (x t) (p.1 t) (p.2.1 t)) (d t))
              (fun t ↦ h (p.1 t) (p.2.1 t) (p.2.2 t)) d p.2.2 (x 0) (p.1 0) α β := by
  rw [hasSubsetUniversalL2GainBound_def]

/-- Shrinking the reference subset `BStar' ⊆ BStar` and domain `(Xset', Uset', Dset')` preserves
universal $L_2$-gain bounds. -/
theorem HasSubsetUniversalL2GainBound.mono {X U D Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup D] [SeminormedAddCommGroup Z]
    {f : X → U → D → X} {h : X → U → D → Z}
    {Xset Xset' : Set X} {Uset Uset' : Set U} {Dset Dset' : Set D}
    {BStar BStar' : Set ((ℝ → X) × (ℝ → U) × (ℝ → D))}
    {κ : X → X → U → U} {α : ℝ}
    (hL2 : HasSubsetUniversalL2GainBound f h Xset Uset Dset BStar κ α)
    (hX : Xset' ⊆ Xset) (hU : Uset' ⊆ Uset) (hD : Dset' ⊆ Dset) (hB : BStar' ⊆ BStar) :
    HasSubsetUniversalL2GainBound f h Xset' Uset' Dset' BStar' κ α := by
  rw [hasSubsetUniversalL2GainBound_iff] at hL2 ⊢
  obtain ⟨β, hα, hdiag, hnonneg, hbound⟩ := hL2
  exact ⟨β, hα, hdiag, hnonneg, fun p hp hpt hpX hpU hpD x d hx hxX hxU hdD ↦
    hbound p (hB hp) hpt (hpX.mono_right hX) (hpU.mono_right hU) (hpD.mono_right hD)
      x d hx (hxX.mono_right hX) (hxU.mono_right hU) (hdD.mono_right hD)⟩

end StabilityAndEmbeddings

/-! ### 2. Bounded Matrix Metrics, Inverse Derivative, Contraction LMIs, and Finsler's Lemma -/

section BoundedMatrixMetrics

/-- A matrix-valued field `M : X → Matrix ι ι ℝ` is uniformly bounded on `S` with constants
`0 < a₁ ≤ a₂` if for every `x ∈ S`, `M x` is symmetric and `a₁ (v ⬝ᵥ v) ≤ v ⬝ᵥ M x *ᵥ v ≤
a₂ (v ⬝ᵥ v)` for all `v : ι → ℝ`. -/
def IsUniformlyBoundedMatrixField {X ι : Type*} [Fintype ι]
    (M : X → Matrix ι ι ℝ) (S : Set X) (a₁ a₂ : ℝ) : Prop :=
  0 < a₁ ∧ a₁ ≤ a₂ ∧
    ∀ x ∈ S, (M x).IsSymm ∧
      ∀ v : ι → ℝ, a₁ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M x *ᵥ v) ∧ v ⬝ᵥ (M x *ᵥ v) ≤ a₂ * (v ⬝ᵥ v)

/-- Definitional unfolding of `Dynamics.IsUniformlyBoundedMatrixField`. -/
theorem isUniformlyBoundedMatrixField_def {X ι : Type*} [Fintype ι]
    (M : X → Matrix ι ι ℝ) (S : Set X) (a₁ a₂ : ℝ) :
    IsUniformlyBoundedMatrixField M S a₁ a₂ =
      (0 < a₁ ∧ a₁ ≤ a₂ ∧
        ∀ x ∈ S, (M x).IsSymm ∧
          ∀ v : ι → ℝ,
            a₁ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M x *ᵥ v) ∧ v ⬝ᵥ (M x *ᵥ v) ≤ a₂ * (v ⬝ᵥ v)) := by
  rw [IsUniformlyBoundedMatrixField]

/-- Characterization of `Dynamics.IsUniformlyBoundedMatrixField`. -/
@[simp, grind =] theorem isUniformlyBoundedMatrixField_iff {X ι : Type*} [Fintype ι]
    {M : X → Matrix ι ι ℝ} {S : Set X} {a₁ a₂ : ℝ} :
    IsUniformlyBoundedMatrixField M S a₁ a₂ ↔
      0 < a₁ ∧ a₁ ≤ a₂ ∧
        ∀ x ∈ S, (M x).IsSymm ∧
          ∀ v : ι → ℝ,
            a₁ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M x *ᵥ v) ∧ v ⬝ᵥ (M x *ᵥ v) ≤ a₂ * (v ⬝ᵥ v) := by
  rw [isUniformlyBoundedMatrixField_def]

namespace IsUniformlyBoundedMatrixField

variable {X ι : Type*} [Fintype ι] {M : X → Matrix ι ι ℝ} {S : Set X} {a₁ a₂ : ℝ}

theorem a₁_pos (hM : IsUniformlyBoundedMatrixField M S a₁ a₂) : 0 < a₁ :=
  (isUniformlyBoundedMatrixField_iff.mp hM).1

theorem le (hM : IsUniformlyBoundedMatrixField M S a₁ a₂) : a₁ ≤ a₂ :=
  (isUniformlyBoundedMatrixField_iff.mp hM).2.1

theorem a₂_pos (hM : IsUniformlyBoundedMatrixField M S a₁ a₂) : 0 < a₂ :=
  lt_of_lt_of_le hM.a₁_pos hM.le

theorem isSymm (hM : IsUniformlyBoundedMatrixField M S a₁ a₂) {x : X} (hx : x ∈ S) :
    (M x).IsSymm :=
  ((isUniformlyBoundedMatrixField_iff.mp hM).2.2 x hx).1

theorem lower (hM : IsUniformlyBoundedMatrixField M S a₁ a₂) {x : X} (hx : x ∈ S) (v : ι → ℝ) :
    a₁ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M x *ᵥ v) :=
  (((isUniformlyBoundedMatrixField_iff.mp hM).2.2 x hx).2 v).1

theorem upper (hM : IsUniformlyBoundedMatrixField M S a₁ a₂) {x : X} (hx : x ∈ S) (v : ι → ℝ) :
    v ⬝ᵥ (M x *ᵥ v) ≤ a₂ * (v ⬝ᵥ v) :=
  (((isUniformlyBoundedMatrixField_iff.mp hM).2.2 x hx).2 v).2

/-- At every point `x ∈ S`, a uniformly bounded matrix field is positive definite. -/
theorem posDef (hM : IsUniformlyBoundedMatrixField M S a₁ a₂) {x : X} (hx : x ∈ S) :
    (M x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (hM.isSymm hx)) fun v hv ↦ ?_
  have hvv : 0 < v ⬝ᵥ v := by
    simpa only [star_trivial] using Matrix.dotProduct_self_star_pos_iff.mpr hv
  exact lt_of_lt_of_le (mul_pos hM.a₁_pos hvv) (hM.lower hx v)

/-- At every point `x ∈ S`, a uniformly bounded matrix field is invertible. -/
theorem isUnit [DecidableEq ι] (hM : IsUniformlyBoundedMatrixField M S a₁ a₂)
    {x : X} (hx : x ∈ S) : IsUnit (M x) :=
  (hM.posDef hx).isUnit

/-- The inverse field `x ↦ (M x)⁻¹` of a uniformly bounded matrix field on `S` is uniformly
bounded on `S` with constants `a₂⁻¹ ≤ a₁⁻¹`. -/
theorem inv [DecidableEq ι] (hM : IsUniformlyBoundedMatrixField M S a₁ a₂) :
    IsUniformlyBoundedMatrixField (fun x ↦ (M x)⁻¹) S a₂⁻¹ a₁⁻¹ := by
  rw [isUniformlyBoundedMatrixField_iff]
  have ha₁ : 0 < a₁ := hM.a₁_pos
  have ha₂ : 0 < a₂ := hM.a₂_pos
  refine ⟨inv_pos.mpr ha₂, inv_anti₀ ha₁ hM.le, fun x hx ↦ ⟨(hM.isSymm hx).inv, fun v ↦ ?_⟩⟩
  have hlo_mat : a₁ • (1 : Matrix ι ι ℝ) ≤ M x := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr ((hM.isSymm hx).sub (Matrix.isSymm_one.smul a₁)),
      fun w ↦ by
        simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using hM.lower hx w⟩
  have hhi_mat : M x ≤ a₂ • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_one.smul a₂).sub (hM.isSymm hx)),
      fun w ↦ by
        simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using hM.upper hx w⟩
  have hsmul_inv : ∀ c : ℝ, c ≠ 0 → (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℝ) :=
    fun c hc ↦ Matrix.inv_eq_right_inv (by simp [hc])
  have hinv_hi := (Matrix.PosDef.one.smul ha₁).inv_le_inv hlo_mat
  have hinv_lo := (hM.posDef hx).inv_le_inv hhi_mat
  rw [hsmul_inv a₁ ha₁.ne'] at hinv_hi
  rw [hsmul_inv a₂ ha₂.ne'] at hinv_lo
  have h_le1 : 0 ≤ v ⬝ᵥ (a₁⁻¹ • (1 : Matrix ι ι ℝ) - (M x)⁻¹) *ᵥ v := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec] at hinv_hi
    simpa only [star_trivial] using hinv_hi.2 v
  have h_le2 : 0 ≤ v ⬝ᵥ ((M x)⁻¹ - a₂⁻¹ • (1 : Matrix ι ι ℝ)) *ᵥ v := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec] at hinv_lo
    simpa only [star_trivial] using hinv_lo.2 v
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg] at h_le1 h_le2
  exact ⟨h_le2, h_le1⟩

end IsUniformlyBoundedMatrixField

end BoundedMatrixMetrics

section MatrixInverseDerivative

private lemma hasDerivAt_matrix_iff_entrywise {ι : Type*}
    {W : ℝ → Matrix ι ι ℝ} {W' : Matrix ι ι ℝ} {t : ℝ} :
    HasDerivAt W W' t ↔ ∀ i j : ι, HasDerivAt (fun s ↦ W s i j) (W' i j) t := by
  have h0M : ∀ᶠ s in 𝓝 t, s - t = 0 →
      W s - W t - ContinuousLinearMap.toSpanSingleton ℝ W' (s - t) = 0 :=
    Eventually.of_forall fun s hs ↦ by obtain rfl : s = t := sub_eq_zero.mp hs; simp
  have h0E : ∀ i j : ι, ∀ᶠ s in 𝓝 t, s - t = 0 →
      W s i j - W t i j - ContinuousLinearMap.toSpanSingleton ℝ (W' i j) (s - t) = 0 :=
    fun i j ↦ Eventually.of_forall fun s hs ↦ by obtain rfl : s = t := sub_eq_zero.mp hs; simp
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS,
    Asymptotics.isLittleOTVS_iff_tendsto_inv_smul h0M]
  simp_rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS,
    Asymptotics.isLittleOTVS_iff_tendsto_inv_smul (h0E _ _)]
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Function.comp_def, id_eq, Matrix.smul_apply, Matrix.sub_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Matrix.zero_apply] using
      ((continuous_id.matrix_elem i j).tendsto 0).comp h
  · have hpi : Tendsto (fun s i j ↦
        (s - t)⁻¹ * (W s i j - W t i j - (s - t) * W' i j)) (𝓝 t) (𝓝 0) :=
      tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
        simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Pi.zero_apply] using
          h i j
    refine (((continuous_matrixOf.mpr continuous_id).tendsto 0).comp hpi).congr fun s ↦ ?_
    ext i j
    simp only [Function.comp_def, id_eq, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

private lemma differentiableAt_det_of_entrywise {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ℝ → Matrix ι ι ℝ} {t : ℝ}
    (hW : ∀ i j : ι, DifferentiableAt ℝ (fun s ↦ W s i j) t) :
    DifferentiableAt ℝ (fun s ↦ (W s).det) t := by
  have heq : (fun s ↦ (W s).det) =
      fun s ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, W s (σ i) i := by
    funext s; rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact DifferentiableAt.fun_sum fun σ _ ↦
    (DifferentiableAt.fun_finsetProd fun i _ ↦ hW (σ i) i).const_mul _

/-- **Entrywise inverse matrix derivative identity**: if every entry `W s i j` has derivative
`W' i j` at `t` and `IsUnit (W t)`, then every entry `(W s)⁻¹ i j` has derivative
`(-((W t)⁻¹ * W' * (W t)⁻¹)) i j` at `t`. -/
theorem hasDerivAt_matrix_inv_apply_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ℝ → Matrix ι ι ℝ} {W' : Matrix ι ι ℝ} {t : ℝ}
    (hW : ∀ i j : ι, HasDerivAt (fun s ↦ W s i j) (W' i j) t) (hu : IsUnit (W t))
    (i j : ι) :
    HasDerivAt (fun s ↦ (W s)⁻¹ i j) (-((W t)⁻¹ * W' * (W t)⁻¹) i j) t := by
  have hdet_u : IsUnit (W t).det := (Matrix.isUnit_iff_isUnit_det (W t)).mp hu
  have hdet_ne : (W t).det ≠ 0 := hdet_u.ne_zero
  have hW_diff : ∀ p q : ι, DifferentiableAt ℝ (fun s ↦ W s p q) t := fun p q ↦
    (hW p q).differentiableAt
  have hdet_diff : DifferentiableAt ℝ (fun s ↦ (W s).det) t :=
    differentiableAt_det_of_entrywise hW_diff
  have hinv_diff : ∀ p q : ι, DifferentiableAt ℝ (fun s ↦ (W s)⁻¹ p q) t := fun p q ↦ by
    have hadj_diff : DifferentiableAt ℝ (fun s ↦ (W s).adjugate p q) t := by
      have heq : (fun s ↦ (W s).adjugate p q) =
          fun s ↦ ((W s).updateRow q (Pi.single p (1 : ℝ))).det :=
        funext fun s ↦ Matrix.adjugate_apply (W s) p q
      rw [heq]
      refine differentiableAt_det_of_entrywise fun r c ↦ ?_
      by_cases hrq : r = q
      · subst hrq
        simpa only [Matrix.updateRow_self] using
          differentiableAt_const ((Pi.single p (1 : ℝ) : ι → ℝ) c)
      · simpa only [Matrix.updateRow_ne hrq] using hW_diff r c
    have hinv_entry : (fun s ↦ (W s)⁻¹ p q) = fun s ↦ ((W s).det)⁻¹ * (W s).adjugate p q :=
      funext fun s ↦ by rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [hinv_entry]
    exact (hdet_diff.inv hdet_ne).mul hadj_diff
  let M' : Matrix ι ι ℝ := Matrix.of fun p q ↦ deriv (fun s ↦ (W s)⁻¹ p q) t
  have hM'_deriv : ∀ p q : ι, HasDerivAt (fun s ↦ (W s)⁻¹ p q) (M' p q) t := fun p q ↦
    (hinv_diff p q).hasDerivAt
  have hprod_eq : W' * (W t)⁻¹ + W t * M' = 0 := by
    ext p q
    have hsum : HasDerivAt (fun s ↦ (W s * (W s)⁻¹) p q) ((W' * (W t)⁻¹ + W t * M') p q) t := by
      simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using
        HasDerivAt.fun_sum fun k _ ↦ (hW p k).fun_mul (hM'_deriv k q)
    have hev : (fun s ↦ (W s * (W s)⁻¹) p q) =ᶠ[𝓝 t] fun _ ↦ (1 : Matrix ι ι ℝ) p q := by
      filter_upwards [hdet_diff.continuousAt.eventually_ne hdet_ne] with s hs
      rw [Matrix.mul_nonsing_inv (W s) hs.isUnit]
    exact hsum.unique ((hasDerivAt_const t ((1 : Matrix ι ι ℝ) p q)).congr_of_eventuallyEq hev)
  have hM'_eq : M' = -((W t)⁻¹ * W' * (W t)⁻¹) := by
    have hmul : (W t)⁻¹ * (W' * (W t)⁻¹ + W t * M') = 0 := by rw [hprod_eq, Matrix.mul_zero]
    rw [Matrix.mul_add, Matrix.nonsing_inv_mul_cancel_left _ _ hdet_u] at hmul
    simpa only [Matrix.mul_assoc] using eq_neg_of_add_eq_zero_right hmul
  simpa only [hM'_eq, Matrix.neg_apply] using hM'_deriv i j

/-- **Entrywise inverse matrix derivative identity (positive-definite case)**. -/
theorem hasDerivAt_matrix_inv_apply_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ℝ → Matrix ι ι ℝ} {W' : Matrix ι ι ℝ} {t : ℝ}
    (hW : ∀ i j : ι, HasDerivAt (fun s ↦ W s i j) (W' i j) t) (hpos : (W t).PosDef)
    (i j : ι) :
    HasDerivAt (fun s ↦ (W s)⁻¹ i j) (-((W t)⁻¹ * W' * (W t)⁻¹) i j) t :=
  hasDerivAt_matrix_inv_apply_of_isUnit hW hpos.isUnit i j

/-- **Inverse matrix derivative identity**: if `W : ℝ → Matrix ι ι ℝ` satisfies `HasDerivAt W W' t`
and `IsUnit (W t)`, then `M s := (W s)⁻¹` satisfies `HasDerivAt M (-M t * W' * M t) t`. -/
theorem hasDerivAt_matrix_inv_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ℝ → Matrix ι ι ℝ} {W' : Matrix ι ι ℝ} {t : ℝ}
    (hW : HasDerivAt W W' t) (hu : IsUnit (W t)) :
    HasDerivAt (fun s ↦ (W s)⁻¹) (-((W t)⁻¹ * W' * (W t)⁻¹)) t := by
  rw [hasDerivAt_matrix_iff_entrywise] at hW ⊢
  exact fun i j ↦ by simpa only [Matrix.neg_apply] using
    hasDerivAt_matrix_inv_apply_of_isUnit hW hu i j

/-- **Inverse matrix derivative identity (positive-definite case)**: if `HasDerivAt W W' t` and
`(W t).PosDef`, then `M s := (W s)⁻¹` satisfies `HasDerivAt M (-M t * W' * M t) t`. -/
theorem hasDerivAt_matrix_inv_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ℝ → Matrix ι ι ℝ} {W' : Matrix ι ι ℝ} {t : ℝ}
    (hW : HasDerivAt W W' t) (hpos : (W t).PosDef) :
    HasDerivAt (fun s ↦ (W s)⁻¹) (-((W t)⁻¹ * W' * (W t)⁻¹)) t :=
  hasDerivAt_matrix_inv_of_isUnit hW hpos.isUnit

end MatrixInverseDerivative

section DualPrimalContractionLMI

private lemma symm_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.PosDef) : Wᵀ = W ∧ W⁻¹ᵀ = W⁻¹ ∧ W * W⁻¹ = 1 ∧ W⁻¹ * W = 1 := by
  let _ : Invertible W := hW.isUnit.invertible
  exact ⟨hW.isHermitian.eq, hW.inv.isHermitian.eq,
    Matrix.mul_inv_of_invertible W, Matrix.inv_mul_of_invertible W⟩

/-- Congruence transforming the dual contraction matrix expression into primal coordinates under
`M = W⁻¹`, `K = Y * M`, and `M' = -M * W' * M`. -/
theorem dualContractionLMI_congr_primal {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
    {W : Matrix ι ι ℝ} (hW : W.PosDef) (W' A : Matrix ι ι ℝ) (B : Matrix ι m ℝ)
    (Y : Matrix m ι ℝ) (lam : ℝ) :
    let M := W⁻¹
    let K := Y * M
    let M' := -M * W' * M
    Mᵀ * (-W' + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ + (2 * lam) • W) * M =
      M' + (A + B * K)ᵀ * M + M * (A + B * K) + (2 * lam) • M := by
  intro M K M'
  obtain ⟨_, hMs, hWM, hMW⟩ := symm_mul_inv hW
  have hYMT : M * Yᵀ = Kᵀ := by dsimp only [K]; rw [Matrix.transpose_mul, hMs]
  rw [hMs]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.transpose_add, Matrix.transpose_mul]
  rw [show M * (A * W) * M = M * A * (W * M) by simp only [Matrix.mul_assoc], hWM, Matrix.mul_one]
  rw [show M * (W * Aᵀ) * M = (M * W) * Aᵀ * M by simp only [Matrix.mul_assoc],
    hMW, Matrix.one_mul]
  rw [show M * (B * Y) * M = M * B * (Y * M) by simp only [Matrix.mul_assoc]]
  rw [show M * (Yᵀ * Bᵀ) * M = (M * Yᵀ) * Bᵀ * M by simp only [Matrix.mul_assoc], hYMT]
  rw [Matrix.one_mul]
  dsimp only [M, K, M']
  simp only [Matrix.neg_mul, Matrix.mul_assoc]
  abel

/-- Congruence transforming the primal contraction matrix expression back into dual coordinates
under `M = W⁻¹`, `K = Y * M`, and `M' = -M * W' * M`. -/
theorem primalContractionLMI_congr_dual {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
    {W : Matrix ι ι ℝ} (hW : W.PosDef) (W' A : Matrix ι ι ℝ) (B : Matrix ι m ℝ)
    (Y : Matrix m ι ℝ) (lam : ℝ) :
    let M := W⁻¹
    let K := Y * M
    let M' := -M * W' * M
    Wᵀ * (M' + (A + B * K)ᵀ * M + M * (A + B * K) + (2 * lam) • M) * W =
      -W' + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ + (2 * lam) • W := by
  intro M K M'
  obtain ⟨hWs, hMs, hWM, hMW⟩ := symm_mul_inv hW
  have hcongr := dualContractionLMI_congr_primal hW W' A B Y lam
  dsimp only at hcongr
  rw [← hcongr, hWs, hMs]
  calc W * (M * (-W' + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ + (2 * lam) • W) * M) * W
      = (W * M) * (-W' + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ + (2 * lam) • W) * (M * W) := by
        simp only [Matrix.mul_assoc]
    _ = -W' + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ + (2 * lam) • W := by
        rw [hWM, hMW, Matrix.one_mul, Matrix.mul_one]

/-- **Dual-Primal Contraction LMI Equivalence**: for `W.PosDef`, `M = W⁻¹`, `K = Y * M`, and
`M' = -M * W' * M`, the dual contraction LMI is negative semidefinite if and only if the primal
closed-loop contraction LMI is negative semidefinite. -/
theorem dualContractionLMI_le_zero_iff {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
    {W : Matrix ι ι ℝ} (hW : W.PosDef) (W' A : Matrix ι ι ℝ) (B : Matrix ι m ℝ)
    (Y : Matrix m ι ℝ) (lam : ℝ) :
    let M := W⁻¹
    let K := Y * M
    let M' := -M * W' * M
    (-W' + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ + (2 * lam) • W ≤ 0) ↔
      M' + (A + B * K)ᵀ * M + M * (A + B * K) + (2 * lam) • M ≤ 0 := by
  intro M K M'
  constructor
  · intro hdual
    rw [← dualContractionLMI_congr_primal hW W' A B Y lam]
    exact Matrix.transpose_mul_mul_le_zero_of_le_zero hdual M
  · intro hprim
    rw [← primalContractionLMI_congr_dual hW W' A B Y lam]
    exact Matrix.transpose_mul_mul_le_zero_of_le_zero hprim W

/-- **Strict Dual-Primal Contraction LMI Equivalence**: for `W.PosDef`, `M = W⁻¹`, `K = Y * M`,
and `M' = -M * W' * M`, strict negative definiteness of the dual contraction LMI is equivalent to
strict negative definiteness of the primal closed-loop contraction LMI. -/
theorem neg_dualContractionLMI_posDef_iff {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
    {W : Matrix ι ι ℝ} (hW : W.PosDef) (W' A : Matrix ι ι ℝ) (B : Matrix ι m ℝ)
    (Y : Matrix m ι ℝ) (lam : ℝ) :
    let M := W⁻¹
    let K := Y * M
    let M' := -M * W' * M
    (-(-W' + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ + (2 * lam) • W)).PosDef ↔
      (-(M' + (A + B * K)ᵀ * M + M * (A + B * K) + (2 * lam) • M)).PosDef := by
  intro M K M'
  constructor
  · intro hdual
    rw [← dualContractionLMI_congr_primal hW W' A B Y lam]
    have hneg : -(Mᵀ * (-W' + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ + (2 * lam) • W) * M) =
        Mᴴ * (-(-W' + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ + (2 * lam) • W)) * M := by
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_neg, Matrix.neg_mul]
    rw [hneg]
    exact hdual.conjTranspose_mul_mul_same hW.inv.mulVec_injective
  · intro hprim
    rw [← primalContractionLMI_congr_dual hW W' A B Y lam]
    have hneg : -(Wᵀ * (M' + (A + B * K)ᵀ * M + M * (A + B * K) + (2 * lam) • M) * W) =
        Wᴴ * (-(M' + (A + B * K)ᵀ * M + M * (A + B * K) + (2 * lam) • M)) * W := by
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_neg, Matrix.neg_mul]
    rw [hneg]
    exact hprim.conjTranspose_mul_mul_same hW.mulVec_injective

/-- Algebraic equivalence characterizing the orthogonal complement of `M⁻¹ * Im(B)`:
`Bᵀ *ᵥ (M *ᵥ v) = 0 ↔ ∀ w, (M *ᵥ v) ⬝ᵥ (B *ᵥ w) = 0`. -/
theorem transpose_mulVec_mulVec_eq_zero_iff {ι m : Type*} [Fintype ι] [Fintype m]
    (B : Matrix ι m ℝ) (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    Bᵀ *ᵥ (M *ᵥ v) = 0 ↔ ∀ w : m → ℝ, (M *ᵥ v) ⬝ᵥ (B *ᵥ w) = 0 := by
  constructor
  · intro h w
    calc (M *ᵥ v) ⬝ᵥ (B *ᵥ w) = (Bᵀ *ᵥ (M *ᵥ v)) ⬝ᵥ w := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = 0 := by rw [h, zero_dotProduct]
  · intro h
    ext i
    classical
    have hi := h (Pi.single i 1)
    have hrew : (Bᵀ *ᵥ (M *ᵥ v)) i = (M *ᵥ v) ⬝ᵥ (B *ᵥ Pi.single i 1) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_single, mul_one]
    rwa [hrew]

private lemma annihilate_feedback_quad {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
    {W : Matrix ι ι ℝ} (hW : W.PosDef) (B : Matrix ι m ℝ) (Y : Matrix m ι ℝ) {v : ι → ℝ}
    (hv : Bᵀ *ᵥ (W⁻¹ *ᵥ v) = 0) :
    let M := W⁻¹
    let K := Y * M
    v ⬝ᵥ (((B * K)ᵀ * M) *ᵥ v) = 0 ∧ v ⬝ᵥ ((M * (B * K)) *ᵥ v) = 0 := by
  intro M K
  have hMs : Mᵀ = M := hW.inv.isHermitian.eq
  have h1 : v ⬝ᵥ (((B * K)ᵀ * M) *ᵥ v) = 0 := by
    calc v ⬝ᵥ (((B * K)ᵀ * M) *ᵥ v)
        = ((B * K) *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = (Bᵀ *ᵥ (M *ᵥ v)) ⬝ᵥ (K *ᵥ v) := by
          rw [← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
            Matrix.mulVec_transpose]
      _ = 0 := by rw [hv, zero_dotProduct]
  have h2 : v ⬝ᵥ ((M * (B * K)) *ᵥ v) = 0 := by
    calc v ⬝ᵥ ((M * (B * K)) *ᵥ v)
        = (M *ᵥ v) ⬝ᵥ (B *ᵥ (K *ᵥ v)) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMs,
            ← Matrix.mulVec_mulVec]
      _ = (Bᵀ *ᵥ (M *ᵥ v)) ⬝ᵥ (K *ᵥ v) := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = 0 := by rw [hv, zero_dotProduct]
  exact ⟨h1, h2⟩

/-- **Perpendicular CCM condition**: if the dual contraction LMI holds (`≤ 0`), then every
vector `v` orthogonal to `B` under `M = W⁻¹` (`Bᵀ *ᵥ (M *ᵥ v) = 0`) satisfies the open-loop
contraction inequality `v ⬝ᵥ (M' + Aᵀ * M + M * A + (2 * lam) • M) *ᵥ v ≤ 0`. -/
theorem ccm_perpendicular_of_dualLMI {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
    {W : Matrix ι ι ℝ} (hW : W.PosDef) (W' A : Matrix ι ι ℝ) (B : Matrix ι m ℝ)
    (Y : Matrix m ι ℝ) (lam : ℝ)
    (hLMI : -W' + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ + (2 * lam) • W ≤ 0)
    {v : ι → ℝ} (hv : Bᵀ *ᵥ (W⁻¹ *ᵥ v) = 0) :
    let M := W⁻¹
    let M' := -M * W' * M
    v ⬝ᵥ (M' + Aᵀ * M + M * A + (2 * lam) • M) *ᵥ v ≤ 0 := by
  intro M M'
  have hprim := (dualContractionLMI_le_zero_iff hW W' A B Y lam).mp hLMI
  have hquad := Matrix.dotProduct_mulVec_nonpos_of_le_zero hprim v
  obtain ⟨h1, h2⟩ := annihilate_feedback_quad hW B Y hv
  have hexp :
      v ⬝ᵥ (M' + (A + B * (Y * M))ᵀ * M + M * (A + B * (Y * M)) + (2 * lam) • M) *ᵥ v =
        v ⬝ᵥ (M' + Aᵀ * M + M * A + (2 * lam) • M) *ᵥ v := by
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mulVec,
      dotProduct_add]
    rw [h1, h2]
    ring
  rwa [hexp] at hquad

/-- **Strict perpendicular CCM condition**: if the strict dual contraction LMI holds, then every
nonzero vector `v ≠ 0` with `Bᵀ *ᵥ (M *ᵥ v) = 0` satisfies the strict open-loop contraction
inequality `v ⬝ᵥ (M' + Aᵀ * M + M * A + (2 * lam) • M) *ᵥ v < 0`. -/
theorem ccm_perpendicular_strict_of_dualLMI {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
    {W : Matrix ι ι ℝ} (hW : W.PosDef) (W' A : Matrix ι ι ℝ) (B : Matrix ι m ℝ)
    (Y : Matrix m ι ℝ) (lam : ℝ)
    (hLMI : (-(-W' + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ + (2 * lam) • W)).PosDef)
    {v : ι → ℝ} (hv0 : v ≠ 0) (hv : Bᵀ *ᵥ (W⁻¹ *ᵥ v) = 0) :
    let M := W⁻¹
    let M' := -M * W' * M
    v ⬝ᵥ (M' + Aᵀ * M + M * A + (2 * lam) • M) *ᵥ v < 0 := by
  intro M M'
  have hprim := (neg_dualContractionLMI_posDef_iff hW W' A B Y lam).mp hLMI
  have hpos : 0 < v ⬝ᵥ
      (-(M' + (A + B * (Y * M))ᵀ * M + M * (A + B * (Y * M)) + (2 * lam) • M)) *ᵥ v := by
    simpa only [star_trivial] using hprim.dotProduct_mulVec_pos hv0
  obtain ⟨h1, h2⟩ := annihilate_feedback_quad hW B Y hv
  have hexp :
      v ⬝ᵥ (M' + (A + B * (Y * M))ᵀ * M + M * (A + B * (Y * M)) + (2 * lam) • M) *ᵥ v =
        v ⬝ᵥ (M' + Aᵀ * M + M * A + (2 * lam) • M) *ᵥ v := by
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mulVec,
      dotProduct_add]
    rw [h1, h2]
    ring
  rw [Matrix.neg_mulVec, dotProduct_neg, hexp] at hpos
  linarith

end DualPrimalContractionLMI

section FinslerLemma

/-- **Pointwise Finsler's Lemma**: if `R : Matrix ι ι ℝ` is symmetric and `v ⬝ᵥ R *ᵥ v < 0` for
every nonzero `v ∈ ker Ψ`, then there exists `ρ ≥ 0` such that `-(R - ρ • (Ψᵀ * Ψ))` is positive
definite. -/
theorem exists_nonneg_neg_sub_posDef_of_ker_mulVec {ι m : Type*} [Fintype ι] [Fintype m]
    {R : Matrix ι ι ℝ} (hR : R.IsSymm) (Ψ : Matrix m ι ℝ)
    (hker : ∀ v : ι → ℝ, v ≠ 0 → Ψ *ᵥ v = 0 → v ⬝ᵥ (R *ᵥ v) < 0) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ (-(R - ρ • (Ψᵀ * Ψ))).PosDef := by
  classical
  by_cases hne : Nonempty ι
  · have : Nonempty ι := hne
    let S : Set (EuclideanSpace ℝ ι) := Metric.sphere 0 1
    let q : EuclideanSpace ℝ ι → ℝ := fun v ↦ -(v.ofLp ⬝ᵥ (R *ᵥ v.ofLp))
    let p : EuclideanSpace ℝ ι → ℝ := fun v ↦ (Ψ *ᵥ v.ofLp) ⬝ᵥ (Ψ *ᵥ v.ofLp)
    have hof : Continuous (fun v : EuclideanSpace ℝ ι ↦ v.ofLp) :=
      continuous_pi fun i ↦ (EuclideanSpace.proj i).continuous
    have hq_cont : Continuous q := (hof.dotProduct (continuous_const.matrix_mulVec hof)).neg
    have hp_cont : Continuous p :=
      (continuous_const.matrix_mulVec hof).dotProduct (continuous_const.matrix_mulVec hof)
    have hp_nonneg : ∀ v : EuclideanSpace ℝ ι, 0 ≤ p v := fun v ↦
      Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := by
      let i₀ : ι := Classical.arbitrary ι
      exact ⟨WithLp.toLp 2 (Pi.single i₀ (1 : ℝ)), by simp [S]⟩
    have hsymm : ∀ ρ : ℝ, (-(R - ρ • (Ψᵀ * Ψ))).IsHermitian := fun ρ ↦ by
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_sub,
        Matrix.transpose_smul, hR.eq, Matrix.transpose_mul, Matrix.transpose_transpose]
    have h_sphere : ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ v ∈ S, 0 < ρ * p v + q v := by
      let K : Set (EuclideanSpace ℝ ι) := S ∩ {v | q v ≤ 0}
      by_cases hK : K.Nonempty
      · have hK_comp : IsCompact K := hS_comp.inter_right (isClosed_le hq_cont continuous_const)
        obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hK_comp.exists_isMinOn hK hp_cont.continuousOn
        have hv₀_ne : v₀.ofLp ≠ 0 := fun h0 ↦ by
          have hv_norm : ‖v₀‖ = 1 := by simpa [S] using hv₀_mem.1
          have : v₀ = 0 := by ext i; exact congrFun h0 i
          simp [this] at hv_norm
        have hp₀_pos : 0 < p v₀ := by
          have hΨ₀ : Ψ *ᵥ v₀.ofLp ≠ 0 := fun h0 ↦ by
            have hq0 : q v₀ ≤ 0 := hv₀_mem.2
            dsimp only [q] at hq0
            linarith [hker v₀.ofLp hv₀_ne h0]
          simpa only [p, star_trivial] using Matrix.dotProduct_self_star_pos_iff.mpr hΨ₀
        obtain ⟨v₁, -, hv₁_min⟩ := hS_comp.exists_isMinOn hS_ne hq_cont.continuousOn
        let ρ : ℝ := (max (-q v₁) 0 + 1) / p v₀
        have hρ_nonneg : 0 ≤ ρ := div_nonneg (by positivity) hp₀_pos.le
        refine ⟨ρ, hρ_nonneg, fun v hv ↦ ?_⟩
        by_cases hqv : 0 < q v
        · exact add_pos_of_nonneg_of_pos (mul_nonneg hρ_nonneg (hp_nonneg v)) hqv
        · have hp_le : p v₀ ≤ p v := hv₀_min ⟨hv, not_lt.mp hqv⟩
          have hq_le : q v₁ ≤ q v := hv₁_min hv
          have hprod : ρ * p v₀ ≤ ρ * p v := mul_le_mul_of_nonneg_left hp_le hρ_nonneg
          have hcancel : ρ * p v₀ = max (-q v₁) 0 + 1 := by
            dsimp only [ρ]; field_simp [hp₀_pos.ne']
          linarith [le_max_left (-q v₁) 0]
      · rw [Set.not_nonempty_iff_eq_empty] at hK
        refine ⟨0, le_rfl, fun v hv ↦ ?_⟩
        by_contra hle
        have hmem : v ∈ K := ⟨hv, not_lt.mp (by simpa using hle)⟩
        rw [hK] at hmem; exact hmem
    obtain ⟨ρ, hρ, hpos_S⟩ := h_sphere
    refine ⟨ρ, hρ, Matrix.PosDef.of_dotProduct_mulVec_pos (hsymm ρ) fun x hx ↦ ?_⟩
    let ex : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hex_ne : ex ≠ 0 := fun h0 ↦
      hx (funext fun i ↦ congrArg (fun z : EuclideanSpace ℝ ι ↦ z i) h0)
    have hnorm : 0 < ‖ex‖ := norm_pos_iff.mpr hex_ne
    let u : EuclideanSpace ℝ ι := ‖ex‖⁻¹ • ex
    have huS : u ∈ S := by simp [S, u, norm_smul, hnorm.ne']
    have hu_pos := hpos_S u huS
    have hp_hom : p u = ‖ex‖⁻¹ ^ 2 * p ex := by
      simp only [p, u, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul]; ring
    have hq_hom : q u = ‖ex‖⁻¹ ^ 2 * q ex := by
      simp only [q, u, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul]; ring
    rw [hp_hom, hq_hom] at hu_pos
    have hquad_pos : 0 < ρ * p ex + q ex := by nlinarith [sq_pos_of_pos (inv_pos.mpr hnorm)]
    have hquad_eq : star x ⬝ᵥ (-(R - ρ • (Ψᵀ * Ψ))) *ᵥ x = ρ * p ex + q ex := by
      simp only [star_trivial, p, q, ex, neg_sub, Matrix.sub_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hgram : x ⬝ᵥ ((Ψᵀ * Ψ) *ᵥ x) = (Ψ *ᵥ x) ⬝ᵥ (Ψ *ᵥ x) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [hgram]; ring
    rwa [hquad_eq]
  · have h_empty : IsEmpty ι := not_nonempty_iff.mp hne
    refine ⟨0, le_rfl, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm]; ext i; exact (h_empty.false i).elim
    · exact (hx (funext fun i ↦ (h_empty.false i).elim)).elim

/-- **Pointwise Finsler contraction synthesis (primal form)**: for symmetric `R` and positive
definite `M`, if `v ⬝ᵥ R *ᵥ v < 0` for all nonzero `v` with `Bᵀ *ᵥ (M *ᵥ v) = 0`, then there
exists `ρ ≥ 0` such that `(-(R - ρ • (M * B * Bᵀ * M))).PosDef`. -/
theorem finsler_contraction_gain {ι m : Type*} [Fintype ι] [Fintype m]
    {R M : Matrix ι ι ℝ} (hR : R.IsSymm) (hM : M.PosDef) (B : Matrix ι m ℝ)
    (hperp : ∀ v : ι → ℝ, v ≠ 0 → Bᵀ *ᵥ (M *ᵥ v) = 0 → v ⬝ᵥ (R *ᵥ v) < 0) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ (-(R - ρ • (M * B * Bᵀ * M))).PosDef := by
  have hΨ : ∀ v : ι → ℝ, v ≠ 0 → (Bᵀ * M) *ᵥ v = 0 → v ⬝ᵥ (R *ᵥ v) < 0 := fun v hv0 hv ↦
    hperp v hv0 (by rwa [Matrix.mulVec_mulVec])
  obtain ⟨ρ, hρ, hpos⟩ := exists_nonneg_neg_sub_posDef_of_ker_mulVec hR (Bᵀ * M) hΨ
  have hMs : Mᵀ = M := hM.isHermitian.eq
  have hgram : (Bᵀ * M)ᵀ * (Bᵀ * M) = M * B * Bᵀ * M := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hMs]; simp only [Matrix.mul_assoc]
  rw [hgram] at hpos
  exact ⟨ρ, hρ, hpos⟩

/-- **Pointwise Finsler dual LMI synthesis**: under the perpendicular contraction condition on
`R_prim = M' + Aᵀ * M + M * A + (2 * lam) • M`, taking `Y = -((ρ / 2) • Bᵀ)` gives
`B * Y + Yᵀ * Bᵀ = -ρ • (B * Bᵀ)` and satisfies the strict dual contraction LMI. -/
theorem finsler_dualContractionLMI {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
    {W : Matrix ι ι ℝ} (hW : W.PosDef) {W' A : Matrix ι ι ℝ} (hW' : W'.IsSymm)
    (B : Matrix ι m ℝ) (lam : ℝ)
    (hperp : ∀ v : ι → ℝ, v ≠ 0 → Bᵀ *ᵥ (W⁻¹ *ᵥ v) = 0 →
      v ⬝ᵥ ((-W⁻¹ * W' * W⁻¹ + Aᵀ * W⁻¹ + W⁻¹ * A + (2 * lam) • W⁻¹) *ᵥ v) < 0) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧
      let Y : Matrix m ι ℝ := -((ρ / 2) • Bᵀ)
      B * Y + Yᵀ * Bᵀ = -(ρ • (B * Bᵀ)) ∧
        (-(-W' + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ + (2 * lam) • W)).PosDef := by
  let M : Matrix ι ι ℝ := W⁻¹
  let R : Matrix ι ι ℝ := -M * W' * M + Aᵀ * M + M * A + (2 * lam) • M
  have hMs : Mᵀ = M := hW.inv.isHermitian.eq
  have hR : R.IsSymm := by
    dsimp only [R]
    have h1 : (-M * W' * M).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_neg,
        hMs, hW'.eq]
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    have h2 : (Aᵀ * M + M * A).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hMs, add_comm]
    have h3 : ((2 * lam) • M).IsSymm := (show M.IsSymm from hMs).smul (2 * lam)
    simpa only [add_assoc] using h1.add (h2.add h3)
  obtain ⟨ρ, hρ, hpos⟩ := finsler_contraction_gain hR hW.inv B hperp
  let Y : Matrix m ι ℝ := -((ρ / 2) • Bᵀ)
  have hBY : B * Y + Yᵀ * Bᵀ = -(ρ • (B * Bᵀ)) := by
    dsimp only [Y]
    rw [Matrix.transpose_neg, Matrix.transpose_smul, Matrix.transpose_transpose,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, ← neg_add,
      ← smul_add, ← two_smul ℝ, smul_smul]
    congr 1; ring_nf
  refine ⟨ρ, hρ, hBY, ?_⟩
  let K : Matrix m ι ℝ := Y * M
  have hK_eq : (B * K)ᵀ * M + M * (B * K) = -(ρ • (M * B * Bᵀ * M)) := by
    dsimp only [K, Y]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_neg,
      Matrix.transpose_smul, Matrix.transpose_transpose, hMs]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [← neg_add, ← smul_add, ← two_smul ℝ, smul_smul]
    congr 1; ring_nf
  have hR_eq : R - ρ • (M * B * Bᵀ * M) =
      -M * W' * M + (A + B * K)ᵀ * M + M * (A + B * K) + (2 * lam) • M := by
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    have hrearr : -M * W' * M + (Aᵀ * M + (B * K)ᵀ * M) + (M * A + M * (B * K)) + (2 * lam) • M =
        R + ((B * K)ᵀ * M + M * (B * K)) := by dsimp only [R]; abel
    rw [hrearr, hK_eq, sub_eq_add_neg]
  rw [hR_eq] at hpos
  exact (neg_dualContractionLMI_posDef_iff hW W' A B Y lam).mpr hpos

end FinslerLemma

section RVCCMDissipation

private lemma rvccm_quad_expand {ι m p q : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {W : Matrix ι ι ℝ} (hW : W.PosDef) (W' A : Matrix ι ι ℝ)
    (B : Matrix ι m ℝ) (Y : Matrix m ι ℝ) (B_d : Matrix ι p ℝ)
    (C : Matrix q ι ℝ) (D : Matrix q m ℝ) (D_d : Matrix q p ℝ)
    (α : ℝ) (δ_χ : ι → ℝ) (δ_d : p → ℝ) :
    let M := W⁻¹
    let K := Y * M
    let M' := -M * W' * M
    let A_c := A + B * K
    let C_c := C + D * K
    let T₁₁ := Matrix.fromBlocks (-W' + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ)
      B_d B_dᵀ (-α • (1 : Matrix p p ℝ))
    let T₁₂ := Matrix.fromRows ((C * W + D * Y)ᵀ) D_dᵀ
    let v : (ι ⊕ p) → ℝ := Sum.elim (M *ᵥ δ_χ) δ_d
    v ⬝ᵥ (T₁₁ + T₁₂ * (α⁻¹ • (1 : Matrix q q ℝ)) * T₁₂ᵀ) *ᵥ v =
      δ_χ ⬝ᵥ (M' + A_cᵀ * M + M * A_c) *ᵥ δ_χ + 2 * (δ_χ ⬝ᵥ (M *ᵥ (B_d *ᵥ δ_d))) -
        α * (δ_d ⬝ᵥ δ_d) +
        (1 / α) * ((C_c *ᵥ δ_χ + D_d *ᵥ δ_d) ⬝ᵥ (C_c *ᵥ δ_χ + D_d *ᵥ δ_d)) := by
  intro M K M' A_c C_c T₁₁ T₁₂ v
  obtain ⟨_, hMs, hWM, _⟩ := symm_mul_inv hW
  have hcongr := dualContractionLMI_congr_primal hW W' A B Y 0
  simp only [mul_zero, zero_smul, add_zero] at hcongr
  have hw1 : (M *ᵥ δ_χ) ⬝ᵥ (-W' + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ) *ᵥ (M *ᵥ δ_χ) =
      δ_χ ⬝ᵥ (M' + A_cᵀ * M + M * A_c) *ᵥ δ_χ := by
    symm
    rw [← hcongr, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  have hcross : (M *ᵥ δ_χ) ⬝ᵥ (B_d *ᵥ δ_d) = δ_χ ⬝ᵥ (M *ᵥ (B_d *ᵥ δ_d)) := by
    symm; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMs]
  have hcross2 : δ_d ⬝ᵥ (B_dᵀ *ᵥ (M *ᵥ δ_χ)) = δ_χ ⬝ᵥ (M *ᵥ (B_d *ᵥ δ_d)) := by
    rw [← hcross, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hT₁₁ : v ⬝ᵥ (T₁₁ *ᵥ v) =
      δ_χ ⬝ᵥ (M' + A_cᵀ * M + M * A_c) *ᵥ δ_χ + 2 * (δ_χ ⬝ᵥ (M *ᵥ (B_d *ᵥ δ_d))) -
        α * (δ_d ⬝ᵥ δ_d) := by
    dsimp only [T₁₁, v]
    rw [Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, Matrix.neg_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_neg, dotProduct_smul, smul_eq_mul,
      neg_smul]
    rw [hw1, hcross, hcross2]; ring
  have hT₁₂v : T₁₂ᵀ *ᵥ v = C_c *ᵥ δ_χ + D_d *ᵥ δ_d := by
    dsimp only [T₁₂, v]
    rw [Matrix.transpose_fromRows, Matrix.transpose_transpose, Matrix.transpose_transpose,
      Matrix.fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_mulVec]
    have hCM : (C * W + D * Y) * M = C_c := by
      dsimp only [M, K, C_c]
      rw [Matrix.add_mul, Matrix.mul_assoc, hWM, Matrix.mul_one, Matrix.mul_assoc]
    rw [hCM]
  have hT₁₂ : v ⬝ᵥ ((T₁₂ * (α⁻¹ • (1 : Matrix q q ℝ)) * T₁₂ᵀ) *ᵥ v) =
      (1 / α) * ((C_c *ᵥ δ_χ + D_d *ᵥ δ_d) ⬝ᵥ (C_c *ᵥ δ_χ + D_d *ᵥ δ_d)) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hT₁₂v, one_div]
  rw [Matrix.add_mulVec, dotProduct_add, hT₁₁, hT₁₂]

/-- **$3 \times 3$ Block Schur-Complement Differential $L_2$-Gain Lemma**: if the $3 \times 3$ dual
RVCCM block LMI is negative semidefinite (`≤ 0`) with `W.PosDef` and `α > 0`, then for all
perturbation vectors `δ_χ` and `δ_d`, the differential dissipation inequality holds with
`M = W⁻¹`, `K = Y * M`, `M' = -M * W' * M`, `A_c = A + B * K`, and `C_c = C + D * K`. -/
theorem rvccm_lmi_implies_differential_dissipation {ι m p q : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype m] [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q]
    {W : Matrix ι ι ℝ} (hW : W.PosDef) (W' A : Matrix ι ι ℝ) (B : Matrix ι m ℝ)
    (Y : Matrix m ι ℝ) (B_d : Matrix ι p ℝ) (C : Matrix q ι ℝ) (D : Matrix q m ℝ)
    (D_d : Matrix q p ℝ) {α : ℝ} (hα : 0 < α)
    (hLMI : Matrix.fromBlocks
      (Matrix.fromBlocks (-W' + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ)
        B_d B_dᵀ (-α • (1 : Matrix p p ℝ)))
      (Matrix.fromRows ((C * W + D * Y)ᵀ) D_dᵀ)
      (Matrix.fromRows ((C * W + D * Y)ᵀ) D_dᵀ)ᵀ
      (-α • (1 : Matrix q q ℝ)) ≤ 0)
    (δ_χ : ι → ℝ) (δ_d : p → ℝ) :
    let M := W⁻¹
    let K := Y * M
    let M' := -M * W' * M
    let A_c := A + B * K
    let C_c := C + D * K
    δ_χ ⬝ᵥ (M' + A_cᵀ * M + M * A_c) *ᵥ δ_χ + 2 * (δ_χ ⬝ᵥ (M *ᵥ (B_d *ᵥ δ_d))) ≤
      -(1 / α) * ((C_c *ᵥ δ_χ + D_d *ᵥ δ_d) ⬝ᵥ (C_c *ᵥ δ_χ + D_d *ᵥ δ_d)) +
        α * (δ_d ⬝ᵥ δ_d) := by
  intro M K M' A_c C_c
  have hq_pos : (α • (1 : Matrix q q ℝ)).PosDef := Matrix.PosDef.one.smul hα
  have hLMI' : Matrix.fromBlocks
      (Matrix.fromBlocks (-W' + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ)
        B_d B_dᵀ (-α • (1 : Matrix p p ℝ)))
      (Matrix.fromRows ((C * W + D * Y)ᵀ) D_dᵀ)
      (Matrix.fromRows ((C * W + D * Y)ᵀ) D_dᵀ)ᵀ
      (-(α • (1 : Matrix q q ℝ))) ≤ 0 := by simpa only [neg_smul] using hLMI
  have hschur := (Matrix.fromBlocks_le_zero_iff_of_posDef₂₂ _ _ hq_pos).mp hLMI'
  have hinv_q : (α • (1 : Matrix q q ℝ))⁻¹ = α⁻¹ • (1 : Matrix q q ℝ) :=
    Matrix.inv_eq_right_inv (by simp [hα.ne'])
  rw [hinv_q] at hschur
  have hquad := Matrix.dotProduct_mulVec_nonpos_of_le_zero hschur (Sum.elim (M *ᵥ δ_χ) δ_d)
  rw [rvccm_quad_expand hW W' A B Y B_d C D D_d α δ_χ δ_d] at hquad
  linarith

/-- **Strict $3 \times 3$ Block Schur-Complement Differential $L_2$-Gain Lemma**: when the
$3 \times 3$ dual RVCCM block matrix is strictly negative definite, strict differential dissipation
holds for every nonzero `(δ_χ, δ_d)`. -/
theorem rvccm_lmi_strict_implies_differential_dissipation {ι m p q : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype m] [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q]
    {W : Matrix ι ι ℝ} (hW : W.PosDef) (W' A : Matrix ι ι ℝ) (B : Matrix ι m ℝ)
    (Y : Matrix m ι ℝ) (B_d : Matrix ι p ℝ) (C : Matrix q ι ℝ) (D : Matrix q m ℝ)
    (D_d : Matrix q p ℝ) {α : ℝ} (hα : 0 < α)
    (hLMI : (-Matrix.fromBlocks
      (Matrix.fromBlocks (-W' + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ)
        B_d B_dᵀ (-α • (1 : Matrix p p ℝ)))
      (Matrix.fromRows ((C * W + D * Y)ᵀ) D_dᵀ)
      (Matrix.fromRows ((C * W + D * Y)ᵀ) D_dᵀ)ᵀ
      (-α • (1 : Matrix q q ℝ))).PosDef)
    {δ_χ : ι → ℝ} {δ_d : p → ℝ} (hne : δ_χ ≠ 0 ∨ δ_d ≠ 0) :
    let M := W⁻¹
    let K := Y * M
    let M' := -M * W' * M
    let A_c := A + B * K
    let C_c := C + D * K
    δ_χ ⬝ᵥ (M' + A_cᵀ * M + M * A_c) *ᵥ δ_χ + 2 * (δ_χ ⬝ᵥ (M *ᵥ (B_d *ᵥ δ_d))) <
      -(1 / α) * ((C_c *ᵥ δ_χ + D_d *ᵥ δ_d) ⬝ᵥ (C_c *ᵥ δ_χ + D_d *ᵥ δ_d)) +
        α * (δ_d ⬝ᵥ δ_d) := by
  intro M K M' A_c C_c
  have hq_pos : (α • (1 : Matrix q q ℝ)).PosDef := Matrix.PosDef.one.smul hα
  have hLMI' : (-Matrix.fromBlocks
      (Matrix.fromBlocks (-W' + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ)
        B_d B_dᵀ (-α • (1 : Matrix p p ℝ)))
      (Matrix.fromRows ((C * W + D * Y)ᵀ) D_dᵀ)
      (Matrix.fromRows ((C * W + D * Y)ᵀ) D_dᵀ)ᵀ
      (-(α • (1 : Matrix q q ℝ)))).PosDef := by simpa only [neg_smul] using hLMI
  have hschur := (Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ _ _ hq_pos).mp hLMI'
  have hinv_q : (α • (1 : Matrix q q ℝ))⁻¹ = α⁻¹ • (1 : Matrix q q ℝ) :=
    Matrix.inv_eq_right_inv (by simp [hα.ne'])
  rw [hinv_q] at hschur
  have hv_ne : Sum.elim (M *ᵥ δ_χ) δ_d ≠ 0 := by
    intro h0
    rcases hne with hχ | hd
    · exact hχ (hW.inv.mulVec_injective
        (by rw [Matrix.mulVec_zero]; exact funext fun i ↦ congrFun h0 (Sum.inl i)))
    · exact hd (funext fun j ↦ congrFun h0 (Sum.inr j))
  have hpos : 0 < (Sum.elim (M *ᵥ δ_χ) δ_d) ⬝ᵥ
      (-(Matrix.fromBlocks (-W' + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ)
        B_d B_dᵀ (-α • (1 : Matrix p p ℝ)) +
        Matrix.fromRows ((C * W + D * Y)ᵀ) D_dᵀ * (α⁻¹ • (1 : Matrix q q ℝ)) *
          (Matrix.fromRows ((C * W + D * Y)ᵀ) D_dᵀ)ᵀ)) *ᵥ (Sum.elim (M *ᵥ δ_χ) δ_d) := by
    simpa only [star_trivial] using hschur.dotProduct_mulVec_pos hv_ne
  rw [Matrix.neg_mulVec, dotProduct_neg, rvccm_quad_expand hW W' A B Y B_d C D D_d α δ_χ δ_d]
    at hpos
  linarith

end RVCCMDissipation

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Scalar non-vacuity witness: `x t = c * Real.exp (-t)` is globally exponentially stable
relative to `0` with `R = 1` and `lam = 1`. -/
theorem isGloballyExpStableAt_exp_witness (c : ℝ) :
    IsGloballyExpStableAt (fun t : ℝ ↦ c * Real.exp (-t)) 0 1 1 := by
  rw [isGloballyExpStableAt_iff]
  refine ⟨zero_lt_one, zero_lt_one, fun t _ ↦ ?_⟩
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_mul, neg_zero, Real.exp_zero,
    mul_one, one_mul, neg_mul, abs_of_pos (Real.exp_pos (-t))]
  linarith

/-- Scalar negative witness: constant nonzero offset `x t = 1` fails `IsGloballyExpStableAt`
relative to `0` for every `(R, lam)`. -/
theorem not_isGloballyExpStableAt_const_witness (R lam : ℝ) :
    ¬ IsGloballyExpStableAt (fun _ : ℝ ↦ (1 : ℝ)) 0 R lam := by
  rw [isGloballyExpStableAt_iff]
  rintro ⟨hR, hlam, hbound⟩
  have hneg : Tendsto (fun t : ℝ ↦ R * Real.exp (-lam * t) * ‖(1 : ℝ) - 0‖) atTop (nhds 0) := by
    have ht : Tendsto (fun t : ℝ ↦ -lam * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id
    simpa only [Function.comp_def, mul_zero, zero_mul] using
      ((tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp ht)).mul tendsto_const_nhds)
  have hge : ∀ᶠ t : ℝ in atTop, (1 : ℝ) ≤ R * Real.exp (-lam * t) * ‖(1 : ℝ) - 0‖ :=
    eventually_atTop.mpr ⟨1, fun t ht ↦ by simpa using hbound t (by linarith)⟩
  linarith [ge_of_tendsto hneg hge]

/-- Concrete `Fin 2` witness for `IsUniformlyBoundedMatrixField`: the diagonal metric
`diag(1, 2)` is uniformly bounded with `a₁ = 1 ≤ a₂ = 2`, positive definite, and invertible. -/
theorem isUniformlyBoundedMatrixField_fin_two_witness :
    let M : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![1, 2]
    IsUniformlyBoundedMatrixField M Set.univ 1 2 ∧ (M 0).PosDef ∧ IsUnit (M 0) := by
  intro M
  have hM : IsUniformlyBoundedMatrixField M Set.univ 1 2 := by
    rw [isUniformlyBoundedMatrixField_iff]
    refine ⟨zero_lt_one, by norm_num, fun _ _ ↦ ⟨Matrix.isSymm_diagonal _, fun v ↦ ?_⟩⟩
    simp only [M, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> nlinarith [sq_nonneg (v 1)]
  exact ⟨hM, hM.posDef (Set.mem_univ 0), hM.isUnit (Set.mem_univ 0)⟩

/-- Concrete `Fin 2` positive witness for `finsler_dualContractionLMI` and
`dualContractionLMI_le_zero_iff`: for unstable `A = diag(-1, 1)` and `B = [0; 1]` with `W = 1`,
`W' = 0`, `lam = 1/2`, the perpendicular condition holds on `ker(Bᵀ)` and Finsler synthesis
produces `Y = [0, -2]` satisfying both the strict dual and primal contraction LMIs. -/
theorem finsler_and_dualContractionLMI_fin_two_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let Y : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, -2]]
    (∀ v : Fin 2 → ℝ, v ≠ 0 → Bᵀ *ᵥ (W⁻¹ *ᵥ v) = 0 →
      v ⬝ᵥ ((-W⁻¹ * (0 : Matrix (Fin 2) (Fin 2) ℝ) * W⁻¹ +
        Aᵀ * W⁻¹ + W⁻¹ * A + (2 * (1 / 2 : ℝ)) • W⁻¹) *ᵥ v) < 0) ∧
      (-(0 + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ + (2 * (1 / 2 : ℝ)) • W)).PosDef ∧
      (-0 + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ + (2 * (1 / 2 : ℝ)) • W ≤ 0) ∧
      ((0 : Matrix (Fin 2) (Fin 2) ℝ) + (A + B * (Y * W⁻¹))ᵀ * W⁻¹ +
        W⁻¹ * (A + B * (Y * W⁻¹)) + (2 * (1 / 2 : ℝ)) • W⁻¹ ≤ 0) := by
  intro W A B Y
  have hW : W.PosDef := Matrix.PosDef.one
  have hperp : ∀ v : Fin 2 → ℝ, v ≠ 0 → Bᵀ *ᵥ (W⁻¹ *ᵥ v) = 0 →
      v ⬝ᵥ ((-W⁻¹ * (0 : Matrix (Fin 2) (Fin 2) ℝ) * W⁻¹ +
        Aᵀ * W⁻¹ + W⁻¹ * A + (2 * (1 / 2 : ℝ)) • W⁻¹) *ᵥ v) < 0 := by
    intro v hv0 hv
    have hv1 : v 1 = 0 := by
      have h0 := congrFun hv 0
      simpa [W, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    have hv0_ne : v 0 ≠ 0 := fun h0 ↦ hv0 (by ext i; fin_cases i <;> assumption)
    have hquad : v ⬝ᵥ ((-W⁻¹ * (0 : Matrix (Fin 2) (Fin 2) ℝ) * W⁻¹ +
        Aᵀ * W⁻¹ + W⁻¹ * A + (2 * (1 / 2 : ℝ)) • W⁻¹) *ᵥ v) = -(v 0) ^ 2 := by
      simp [W, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1]; ring
    rw [hquad]; linarith [sq_pos_of_ne_zero hv0_ne]
  have hdiag : -(0 + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ + (2 * (1 / 2 : ℝ)) • W) =
      Matrix.diagonal ![1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, A, B, Y, Matrix.mul_apply]; norm_num
  have hpos_dual : (-(0 + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ + (2 * (1 / 2 : ℝ)) • W)).PosDef := by
    rw [hdiag]
    have h1 : Matrix.diagonal ![(1 : ℝ), 1] = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [h1]; exact Matrix.PosDef.one
  have hle_dual : -0 + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ + (2 * (1 / 2 : ℝ)) • W ≤ 0 := by
    rw [Matrix.le_iff, zero_sub]; simpa [neg_zero] using hpos_dual.posSemidef
  have hle_prim := (dualContractionLMI_le_zero_iff hW 0 A B Y (1 / 2)).mp hle_dual
  simp only [Matrix.mul_zero, Matrix.zero_mul] at hle_prim
  exact ⟨hperp, hpos_dual, hle_dual, hle_prim⟩

/-- Sharpness counterexample: in `Fin 2`, if feedback `Y = 0` and orthogonality `Bᵀ *ᵥ (M *ᵥ v)
= 0` is omitted, the open-loop perpendicular inequality fails at `v = ![0, 1]`. -/
theorem not_ccm_perpendicular_without_orthogonality_fin_two :
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let v : Fin 2 → ℝ := ![0, 1]
    Bᵀ *ᵥ (W⁻¹ *ᵥ v) ≠ 0 ∧
      ¬ (v ⬝ᵥ ((-W⁻¹ * (0 : Matrix (Fin 2) (Fin 2) ℝ) * W⁻¹ +
        Aᵀ * W⁻¹ + W⁻¹ * A + (2 * (1 / 2 : ℝ)) • W⁻¹) *ᵥ v) ≤ 0) := by
  intro W A B v
  refine ⟨fun h0 ↦ ?_, by simp [W, A, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num⟩
  have h1 := congrFun h0 0
  simp [W, B, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1

/-- Concrete `Fin 2` positive witness for `rvccm_lmi_implies_differential_dissipation`:
with `W = 1`, `W' = 0`, `A = diag(-1, 1)`, `B = [0; 1]`, `Y = [0, -3]`, `B_d = 1`, `C = 1`,
`D = 0`, `D_d = 0`, `α = 2`, the $3 \times 3$ dual RVCCM block matrix is negative semidefinite
and yields the differential $L_2$-gain dissipation inequality. -/
theorem rvccm_lmi_fin_two_witness (δ_χ δ_d : Fin 2 → ℝ) :
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let Y : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, -3]]
    let B_d : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D : Matrix (Fin 2) (Fin 1) ℝ := 0
    let D_d : Matrix (Fin 2) (Fin 2) ℝ := 0
    let L_full := Matrix.fromBlocks
      (Matrix.fromBlocks (-0 + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ)
        B_d B_dᵀ (-(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
      (Matrix.fromRows ((C * W + D * Y)ᵀ) D_dᵀ)
      (Matrix.fromRows ((C * W + D * Y)ᵀ) D_dᵀ)ᵀ
      (-(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    L_full ≤ 0 ∧
      δ_χ ⬝ᵥ ((-W⁻¹ * 0 * W⁻¹ + (A + B * (Y * W⁻¹))ᵀ * W⁻¹ + W⁻¹ * (A + B * (Y * W⁻¹))) *ᵥ δ_χ) +
        2 * (δ_χ ⬝ᵥ (W⁻¹ *ᵥ (B_d *ᵥ δ_d))) ≤
        -(1 / 2) * (((C + D * (Y * W⁻¹)) *ᵥ δ_χ + D_d *ᵥ δ_d) ⬝ᵥ
          ((C + D * (Y * W⁻¹)) *ᵥ δ_χ + D_d *ᵥ δ_d)) + 2 * (δ_d ⬝ᵥ δ_d) := by
  intro W A B Y B_d C D D_d L_full
  have h2pos : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have h2inv : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := Matrix.inv_eq_right_inv (by simp)
  have hL_le : L_full ≤ 0 := by
    dsimp only [L_full]
    have hL' : Matrix.fromBlocks
        (Matrix.fromBlocks (-0 + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ)
          B_d B_dᵀ (-((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))))
        (Matrix.fromRows ((C * W + D * Y)ᵀ) D_dᵀ)
        (Matrix.fromRows ((C * W + D * Y)ᵀ) D_dᵀ)ᵀ
        (-((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ≤ 0 := by
      rw [Matrix.fromBlocks_le_zero_iff_of_posDef₂₂ _ _ h2pos, h2inv]
      have hschur_1 :
          Matrix.fromBlocks (-0 + A * W + W * Aᵀ + B * Y + Yᵀ * Bᵀ)
            B_d B_dᵀ (-((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) +
          Matrix.fromRows ((C * W + D * Y)ᵀ) D_dᵀ * ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
            (Matrix.fromRows ((C * W + D * Y)ᵀ) D_dᵀ)ᵀ =
          Matrix.fromBlocks (Matrix.diagonal ![-3 / 2, -7 / 2]) 1 (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ
            (-((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.transpose_fromRows,
          Matrix.fromRows_mul_fromCols]
        ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
          simp [W, A, B, Y, B_d, C, D, D_d, Matrix.mul_apply] <;> norm_num
      rw [hschur_1, Matrix.fromBlocks_le_zero_iff_of_posDef₂₂ _ _ h2pos, h2inv]
      have hschur_2 :
          Matrix.diagonal ![(-3 / 2 : ℝ), -7 / 2] +
            1 * ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * 1ᵀ =
          Matrix.diagonal ![(-1 : ℝ), -3] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
      rw [hschur_2, Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
      refine ⟨Matrix.isSymm_diagonal _, fun v ↦ ?_⟩
      simp only [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    simpa only [neg_smul] using hL'
  exact ⟨hL_le, rvccm_lmi_implies_differential_dissipation
    (Matrix.PosDef.one : W.PosDef) 0 A B Y B_d C D D_d (by norm_num : (0 : ℝ) < 2) hL_le δ_χ δ_d⟩

end Witnesses

end Dynamics

end
