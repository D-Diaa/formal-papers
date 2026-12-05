module

public import PaperLib.NumericalAnalysis.InverseProblem.Core.TikhonovMorozovLandweber
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Bakushinskii's Veto, Iteratively Regularized Gauss–Newton, and Tangential Cone Discrepancy

Foundational theorems for iterative nonlinear regularization using standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

1. **Bakushinskii's veto**: `bakushinskii_veto`, `bakushinskii_veto_tendsto`,
   `bakushinskii_veto_paramChoice`, `unbounded_inv_of_isCompactOperator`, and
   `bakushinskii_veto_of_isCompactOperator`.
2. **Iteratively regularized Gauss–Newton (IRGN)**: `irgnStep`, `irgnIter`, variational excess
   and uniqueness, `irgnStep_norm_error_le`, `irgnIter_norm_le_of_alpha_ge`,
   `irgnIter_exact_converges`, and `bakushinskii_regularizedNewton_sourceRate` (`O(δ^(1/2))`).
3. **Tangential cone condition and discrepancy principle**: `nonlinLandweberStep`,
   `nonlinLandweberIter` monotonicity and finite Morozov termination, IRGN discrepancy estimates,
   and `englscherzer_tangentialCone_discrepancy`.
4. **Scalar quadratic model**: `quadScalarMap` (`x ↦ x + c * x ^ 2`), its Fréchet derivative,
   and tangential cone verification.
-/

universe u v
namespace PaperLib.NumericalAnalysis.BrezziFETIBayesInv
open Filter PaperLib.NumericalAnalysis.InverseRegularization Topology
open scoped ENNReal InnerProductSpace NNReal
public section
noncomputable section

private lemma div_sqrt_mul_self {a : ℝ} (ha : 0 < a) : a / √a = √a := by
  rw [div_eq_iff (Real.sqrt_pos.mpr ha).ne', Real.mul_self_sqrt ha.le]


/-! ## Bakushinskii's Veto and Iteratively Regularized Gauss–Newton (IRGN) -/

section BakushinskiiVeto
/-- **Bakushinskii's veto**: no purely noise-free heuristic map `Γ : H₂ → H₁` converges for all
`x : H₁` when `T : H₁ →L[ℝ] H₂` has unbounded inverse on its range. -/
theorem bakushinskii_veto {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (T : H₁ →L[ℝ] H₂) (hunb : ∀ C : ℝ, 0 < C → ∃ x : H₁, C * ‖T x‖ < ‖x‖) (Γ : H₂ → H₁) :
    ¬ ∀ (x : H₁) (yseq : ℝ → H₂), (∀ δ : ℝ, 0 < δ → ‖yseq δ - T x‖ ≤ δ) →
      Tendsto (fun δ ↦ Γ (yseq δ)) (𝓝[>] 0) (𝓝 x) := by
  intro hconv
  have hzero : ∀ x : H₁, Γ (T x) = x := fun x ↦ (tendsto_nhds_unique
    (hconv x (fun _ ↦ T x) fun δ hδ ↦ by simp [hδ.le]) tendsto_const_nhds).symm
  have hunit : ∀ n : ℕ, ∃ u : H₁, ‖u‖ = 1 ∧ ‖T u‖ ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨v, hv⟩ := hunb ((n : ℝ) + 1) (by positivity)
    have hv_pos : 0 < ‖v‖ := lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) hv
    refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
      inv_mul_cancel₀ hv_pos.ne'], ?_⟩
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_le_iff₀ hv_pos,
      mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < ↑n + 1), mul_comm]; exact hv.le
  choose u hu_norm hu_T using hunit
  let yseq : ℝ → H₂ := fun δ ↦ if 0 < δ ∧ δ ≤ 1 then T (u (Nat.floor (1 / δ))) else 0
  have hyseq_bd : ∀ δ : ℝ, 0 < δ → ‖yseq δ - T 0‖ ≤ δ := fun δ hδ ↦ by
    rw [map_zero, sub_zero]; dsimp only [yseq]; split_ifs
    · exact (hu_T _).trans ((one_div_le_one_div_of_le (div_pos one_pos hδ)
        (by simpa using (Nat.lt_succ_floor (1 / δ)).le)).trans_eq (one_div_one_div δ))
    · simp [hδ.le]
  have h1n : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1),
      Filter.Eventually.of_forall fun _ ↦ Set.mem_Ioi.mpr (by positivity)⟩
  have hcomp := ((hconv 0 yseq hyseq_bd).comp h1n).norm; rw [norm_zero] at hcomp
  change Tendsto (fun n : ℕ ↦ ‖Γ (yseq (1 / ((n : ℝ) + 1)))‖) atTop (𝓝 0) at hcomp
  have hnorm_eq : (fun n : ℕ ↦ ‖Γ (yseq (1 / ((n : ℝ) + 1)))‖) = fun _ ↦ (1 : ℝ) :=
    funext fun n ↦ by dsimp only [yseq]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by positivity,
      div_le_one_of_le₀ (by linarith) (by positivity)⟩ h), hzero, hu_norm]
  rw [hnorm_eq] at hcomp; exact zero_ne_one (tendsto_nhds_unique hcomp tendsto_const_nhds)

/-- Neighborhood-continuity form of Bakushinskii's veto. -/
theorem bakushinskii_veto_tendsto {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (T : H₁ →L[ℝ] H₂) (hunb : ∀ C : ℝ, 0 < C → ∃ x : H₁, C * ‖T x‖ < ‖x‖) (Γ : H₂ → H₁) :
    ¬ ∀ x : H₁, Tendsto Γ (𝓝 (T x)) (𝓝 x) := fun htend ↦
  bakushinskii_veto T hunb Γ fun x yseq hyseq ↦ (htend x).comp <|
    Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ⟨ε, hε, fun {δ} hδ hdist ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ] at hdist
      rw [dist_eq_norm]; exact (hyseq δ hδ).trans_lt hdist⟩

/-- Parameter-choice form of Bakushinskii's veto: no noise-free rule `α : H₂ → ℝ` converges. -/
theorem bakushinskii_veto_paramChoice {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (T : H₁ →L[ℝ] H₂) (hunb : ∀ C : ℝ, 0 < C → ∃ x : H₁, C * ‖T x‖ < ‖x‖)
    (R : ℝ → H₂ → H₁) (α : H₂ → ℝ) :
    ¬ ∀ (x : H₁) (yseq : ℝ → H₂), (∀ δ : ℝ, 0 < δ → ‖yseq δ - T x‖ ≤ δ) →
      Tendsto (fun δ ↦ R (α (yseq δ)) (yseq δ)) (𝓝[>] 0) (𝓝 x) :=
  bakushinskii_veto T hunb (fun y ↦ R (α y) y)

/-- Every compact operator on an infinite-dimensional complete normed space has unbounded
inverse. -/
theorem unbounded_inv_of_isCompactOperator {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] (hinf : ¬ FiniteDimensional ℝ H₁)
    (T : H₁ →L[ℝ] H₂) (hT : IsCompactOperator (T : H₁ → H₂)) :
    ∀ C : ℝ, 0 < C → ∃ x : H₁, C * ‖T x‖ < ‖x‖ := by
  by_contra hnot; push Not at hnot; obtain ⟨C, hC_pos, hC⟩ := hnot
  have hseq : IsSeqCompact (Metric.closedBall (0 : H₁) 1) := fun x hx ↦ by
    obtain ⟨_, _, φ, hφ_mono, hφ_lim⟩ :=
      (hT.isCompact_closure_image_closedBall 1).isSeqCompact fun n ↦ subset_closure ⟨x n, hx n, rfl⟩
    have hCauchy : CauchySeq (fun n ↦ x (φ n)) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ_lim.cauchySeq (ε / C) (div_pos hε hC_pos)
      refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
      refine (hC _).trans_lt ?_; rw [map_sub, ← dist_eq_norm]
      exact (mul_lt_mul_of_pos_left (hN m hm n hn) hC_pos).trans_eq (mul_div_cancel₀ ε hC_pos.ne')
    obtain ⟨xlim, hxlim⟩ := cauchySeq_tendsto_of_complete hCauchy
    exact ⟨xlim, IsClosed.mem_of_tendsto Metric.isClosed_closedBall hxlim
      (Filter.Eventually.of_forall fun n ↦ hx (φ n)), φ, hφ_mono, hxlim⟩
  exact hinf (FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one hseq.isCompact)

/-- **Bakushinskii's veto for compact operators** on infinite-dimensional Banach/Hilbert spaces. -/
theorem bakushinskii_veto_of_isCompactOperator {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] (hinf : ¬ FiniteDimensional ℝ H₁)
    (T : H₁ →L[ℝ] H₂) (hT : IsCompactOperator (T : H₁ → H₂)) (Γ : H₂ → H₁) :
    ¬ ∀ (x : H₁) (yseq : ℝ → H₂), (∀ δ : ℝ, 0 < δ → ‖yseq δ - T x‖ ≤ δ) →
      Tendsto (fun δ ↦ Γ (yseq δ)) (𝓝[>] 0) (𝓝 x) :=
  bakushinskii_veto T (unbounded_inv_of_isCompactOperator hinf T hT) Γ
end BakushinskiiVeto

section IRGNTheory
variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
/-- One step of the Iteratively Regularized Gauss–Newton (IRGN) method via `tikhonovSolution`. -/
def irgnStep (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂) (x₀ : H₁) (yδ : H₂)
    (x : H₁) (α : ℝ) : H₁ := x₀ + tikhonovSolution (F' x) α (yδ - F x + F' x (x - x₀))

/-- Definitional unfolding of `irgnStep`. -/
theorem irgnStep_def (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂) (x₀ : H₁) (yδ : H₂)
    (x : H₁) (α : ℝ) :
    irgnStep F F' x₀ yδ x α = x₀ + tikhonovSolution (F' x) α (yδ - F x + F' x (x - x₀)) := by
  rfl

/-- Incremental resolvent representation of `irgnStep` around `x` for `α > 0`. -/
theorem irgnStep_eq_add (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂) (x₀ : H₁) (yδ : H₂)
    (x : H₁) {α : ℝ} (hα : 0 < α) : irgnStep F F' x₀ yδ x α =
      x + tikhonovResolvent (F' x) α ((F' x).adjoint (yδ - F x) + α • (x₀ - x)) := by
  let A := F' x; let R := tikhonovResolvent A α
  have hN : R ((normalOp A + α • (1 : H₁ →L[ℝ] H₁)) (x - x₀)) = x - x₀ :=
    congrArg (fun f : H₁ →L[ℝ] H₁ ↦ f (x - x₀)) (tikhonovResolvent_mul_eq_one A hα)
  rw [irgnStep_def, tikhonovSolution_eq]; change x₀ + R (A.adjoint (yδ - F x + A (x - x₀))) = _
  rw [show A.adjoint (yδ - F x + A (x - x₀)) = (normalOp A + α • (1 : H₁ →L[ℝ] H₁)) (x - x₀) +
      (A.adjoint (yδ - F x) + α • (x₀ - x)) by
    simp only [map_add, add_apply, normalOp_apply, smul_apply, one_apply_eq_self, smul_sub]; abel,
    map_add, hN]; abel

/-- Exact variational excess identity for the linearized IRGN functional around `irgnStep`. -/
theorem irgnStep_variational_excess (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂) (x₀ : H₁)
    (yδ : H₂) (x : H₁) {α : ℝ} (hα : 0 < α) (z : H₁) :
    ‖F x + F' x (z - x) - yδ‖ ^ 2 + α * ‖z - x₀‖ ^ 2 =
      ‖F x + F' x (irgnStep F F' x₀ yδ x α - x) - yδ‖ ^ 2 +
        α * ‖irgnStep F F' x₀ yδ x α - x₀‖ ^ 2 +
        ‖F' x (z - irgnStep F F' x₀ yδ x α)‖ ^ 2 + α * ‖z - irgnStep F F' x₀ yδ x α‖ ^ 2 := by
  let ylin := yδ - F x + F' x (x - x₀); let xsol := tikhonovSolution (F' x) α ylin
  have hxsol : irgnStep F F' x₀ yδ x α = x₀ + xsol := irgnStep_def F F' x₀ yδ x α
  have hex := tikhonovFunctional_eq_add (F' x) hα ylin (z - x₀)
  simp only [tikhonovFunctional_apply] at hex
  have h1 : F' x (z - x₀) - ylin = F x + F' x (z - x) - yδ := by
    dsimp [ylin]; rw [show z - x₀ = (z - x) + (x - x₀) by abel, map_add]; abel
  have h2 : F' x xsol - ylin = F x + F' x (irgnStep F F' x₀ yδ x α - x) - yδ := by
    rw [hxsol, show x₀ + xsol - x = xsol - (x - x₀) by abel, map_sub]; dsimp [ylin]; abel
  have h3 : (z - x₀) - xsol = z - irgnStep F F' x₀ yδ x α := by rw [hxsol]; abel
  have h4 : xsol = irgnStep F F' x₀ yδ x α - x₀ := by rw [hxsol]; abel
  dsimp only [xsol] at h2 h3 h4; rw [h1, h2, h3, h4] at hex; exact hex

/-- `irgnStep F F' x₀ yδ x α` is the unique global minimizer of the linearized Tikhonov
functional. -/
theorem isMinOn_irgnStep (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂) (x₀ : H₁) (yδ : H₂)
    (x : H₁) {α : ℝ} (hα : 0 < α) : IsMinOn (fun z ↦ ‖F x + F' x (z - x) - yδ‖ ^ 2 +
      α * ‖z - x₀‖ ^ 2) Set.univ (irgnStep F F' x₀ yδ x α) := fun z _ ↦ by
  change _ ≤ ‖F x + F' x (z - x) - yδ‖ ^ 2 + α * ‖z - x₀‖ ^ 2
  rw [irgnStep_variational_excess F F' x₀ yδ x hα z]
  linarith [sq_nonneg ‖F' x (z - irgnStep F F' x₀ yδ x α)‖,
    mul_nonneg hα.le (sq_nonneg ‖z - irgnStep F F' x₀ yδ x α‖)]

/-- Uniqueness of the global minimizer of the linearized IRGN functional. -/
theorem eq_irgnStep_of_isMinOn (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂) (x₀ : H₁) (yδ : H₂)
    (x : H₁) {α : ℝ} (hα : 0 < α) {z : H₁}
    (hz : IsMinOn (fun w ↦ ‖F x + F' x (w - x) - yδ‖ ^ 2 + α * ‖w - x₀‖ ^ 2) Set.univ z) :
    z = irgnStep F F' x₀ yδ x α := by
  by_contra hne; have hmin := hz (Set.mem_univ (irgnStep F F' x₀ yδ x α))
  change ‖F x + F' x (z - x) - yδ‖ ^ 2 + α * ‖z - x₀‖ ^ 2 ≤ _ at hmin
  rw [irgnStep_variational_excess F F' x₀ yδ x hα z] at hmin
  linarith [sq_nonneg ‖F' x (z - irgnStep F F' x₀ yδ x α)‖,
    mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))]

/-- The Iteratively Regularized Gauss–Newton (IRGN) sequence starting at `x₀`. -/
def irgnIter (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂) (x₀ : H₁) (yδ : H₂) (α : ℕ → ℝ) : ℕ → H₁
  | 0 => x₀ | k + 1 => irgnStep F F' x₀ yδ (irgnIter F F' x₀ yδ α k) (α k)

/-- Initial iterate of `irgnIter`. -/
@[simp, grind =] theorem irgnIter_zero (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂) (x₀ : H₁) (yδ : H₂)
    (α : ℕ → ℝ) : irgnIter F F' x₀ yδ α 0 = x₀ := by rfl

/-- Recursive step of `irgnIter`. -/
@[simp, grind =] theorem irgnIter_succ (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂) (x₀ : H₁) (yδ : H₂)
    (α : ℕ → ℝ) (k : ℕ) : irgnIter F F' x₀ yδ α (k + 1) =
      irgnStep F F' x₀ yδ (irgnIter F F' x₀ yδ α k) (α k) := by rfl

/-- **Exact IRGN error decomposition** around `x_exact` for `α > 0`. -/
theorem irgnStep_error_eq (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂) (x₀ : H₁) (yδ : H₂)
    (x x_exact : H₁) {α : ℝ} (hα : 0 < α) : irgnStep F F' x₀ yδ x α - x_exact =
      tikhonovResolvent (F' x) α
        ((F' x).adjoint ((yδ - F x_exact) - (F x - F x_exact - F' x (x - x_exact)))) +
        α • tikhonovResolvent (F' x) α (x₀ - x_exact) := by
  let A := F' x; let R := tikhonovResolvent A α
  have hN : x₀ - x_exact = R ((normalOp A + α • (1 : H₁ →L[ℝ] H₁)) (x₀ - x_exact)) :=
    (congrArg (fun f : H₁ →L[ℝ] H₁ ↦ f (x₀ - x_exact)) (tikhonovResolvent_mul_eq_one A hα)).symm
  have hsum : irgnStep F F' x₀ yδ x α - x_exact =
      (x₀ - x_exact) + R (A.adjoint (yδ - F x + A (x - x₀))) := by
    rw [irgnStep_def, tikhonovSolution_eq]; abel
  rw [hsum]; conv_lhs => rw [hN]
  rw [← map_add, ← map_smul, ← map_add]; congr 1
  simp only [add_apply, normalOp_apply, smul_apply, one_apply_eq_self]
  have hadj : A.adjoint (A (x₀ - x_exact)) + A.adjoint (yδ - F x + A (x - x₀)) =
      A.adjoint ((yδ - F x_exact) - (F x - F x_exact - A (x - x_exact))) := by
    rw [← map_add]; congr 1
    calc A (x₀ - x_exact) + (yδ - F x + A (x - x₀))
        = (yδ - F x) + (A (x₀ - x_exact) + A (x - x₀)) := by abel
      _ = (yδ - F x) + A ((x₀ - x_exact) + (x - x₀)) := by rw [← A.map_add]
      _ = (yδ - F x) + A (x - x_exact) := by
          rw [show (x₀ - x_exact) + (x - x₀) = x - x_exact by abel]
      _ = (yδ - F x_exact) - (F x - F x_exact - A (x - x_exact)) := by abel
  rw [add_right_comm (A.adjoint (A (x₀ - x_exact))) (α • (x₀ - x_exact)), hadj]

/-- Exact IRGN error decomposition along `irgnIter`. -/
theorem irgnIter_error_eq (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂) (x₀ : H₁) (yδ : H₂)
    (α : ℕ → ℝ) (x_exact : H₁) (k : ℕ) (hα : 0 < α k) :
    irgnIter F F' x₀ yδ α (k + 1) - x_exact =
      tikhonovResolvent (F' (irgnIter F F' x₀ yδ α k)) (α k)
          ((F' (irgnIter F F' x₀ yδ α k)).adjoint ((yδ - F x_exact) -
            (F (irgnIter F F' x₀ yδ α k) - F x_exact -
              F' (irgnIter F F' x₀ yδ α k) (irgnIter F F' x₀ yδ α k - x_exact)))) +
        α k • tikhonovResolvent (F' (irgnIter F F' x₀ yδ α k)) (α k) (x₀ - x_exact) :=
  irgnStep_error_eq F F' x₀ yδ (irgnIter F F' x₀ yδ α k) x_exact hα

/-- Segment Taylor remainder estimate `‖F v - F u - F' u (v - u)‖ ≤ (L / 2) * ‖v - u‖ ^ 2`. -/
theorem norm_sub_fderiv_le_half_mul_sq {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (F : E₁ → E₂) (F' : E₁ → E₁ →L[ℝ] E₂) {u v : E₁} {L : ℝ}
    (hF : ∀ z ∈ segment ℝ u v, HasFDerivAt F (F' z) z)
    (hLip : ∀ z ∈ segment ℝ u v, ‖F' z - F' u‖ ≤ L * ‖z - u‖) :
    ‖F v - F u - F' u (v - u)‖ ≤ (L / 2) * ‖v - u‖ ^ 2 := by
  let d : E₁ := v - u; let γ : ℝ → E₁ := fun t ↦ u + t • d
  let φ : ℝ → E₂ := fun t ↦ F (γ t) - F u - t • F' u d
  let φ' : ℝ → E₂ := fun t ↦ (F' (γ t) - F' u) d
  let B : ℝ → ℝ := fun t ↦ (L / 2) * ‖d‖ ^ 2 * t ^ 2; let B' : ℝ → ℝ := fun t ↦ L * ‖d‖ ^ 2 * t
  have hγ_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ segment ℝ u v :=
    fun t ht ↦ (segment_eq_image' ℝ u v).symm ▸ ⟨t, ht, rfl⟩
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hγ : HasDerivAt γ d t :=
      ((hasDerivAt_const t u).fun_add ((hasDerivAt_id t).smul_const d)).congr_deriv (by simp)
    have hcomp : HasDerivAt (fun s : ℝ ↦ F (γ s)) (F' (γ t) d) t := by
      simpa [Function.comp_def] using ((hF (γ t) (hγ_seg t ht)).comp t hγ.hasFDerivAt).hasDerivAt
    exact ((hcomp.fun_sub (hasDerivAt_const t (F u))).fun_sub
      ((hasDerivAt_id t).smul_const (F' u d))).congr_deriv (by simp [φ'])
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦
    ((hasDerivAt_pow 2 t).const_mul ((L / 2) * ‖d‖ ^ 2)).congr_deriv (by dsimp [B']; ring)
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖φ' t‖ ≤ B' t := fun t ht ↦
    ((F' (γ t) - F' u).le_opNorm d).trans ((mul_le_mul_of_nonneg_right
      (hLip (γ t) (hγ_seg t (Set.Ico_subset_Icc_self ht))) (norm_nonneg d)).trans_eq (by
        rw [show ‖γ t - u‖ = t * ‖d‖ by
          rw [show γ t - u = t • d by simp [γ], norm_smul, Real.norm_of_nonneg ht.1]]
        dsimp [B']; ring))
  simpa [φ, γ, d, B] using image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [φ, γ, B]) hB_deriv hbound (Set.right_mem_Icc.mpr zero_le_one)

private lemma opNorm_comp_tikhonovOp_le (A : H₁ →L[ℝ] H₂) {α : ℝ} (hα : 0 < α) (z : H₂) :
    ‖A (tikhonovOp A α z)‖ ≤ ‖z‖ := by
  let v := tikhonovOp A α z
  have hsum : ‖z‖ ^ 2 = ‖A v‖ ^ 2 + 2 * ⟪A v, z - A v⟫_ℝ + ‖z - A v‖ ^ 2 := by
    conv_lhs => rw [show z = A v + (z - A v) by abel, norm_add_sq_real]
  have hinner : 0 ≤ ⟪A v, z - A v⟫_ℝ := by
    have hne := normalOp_add_smul_tikhonovSolution A hα z
    simp only [add_apply, smul_apply, one_apply_eq_self, normalOp_apply] at hne
    rw [← A.adjoint_inner_right, real_inner_comm, map_sub,
      show A.adjoint z - A.adjoint (A v) = α • v by
        rw [show v = tikhonovSolution A α z from (tikhonovSolution_def A α z).symm, ← hne]; abel,
      real_inner_smul_left, real_inner_self_eq_norm_sq]; exact mul_nonneg hα.le (sq_nonneg _)
  exact le_of_sq_le_sq (by linarith [sq_nonneg ‖z - A v‖]) (norm_nonneg _)

private lemma irgnStep_error_split (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂) (x₀ : H₁) (yδ : H₂)
    (x x_exact : H₁) (w : H₂) {α : ℝ} (hα : 0 < α) (hsrc : x₀ - x_exact = (F' x_exact).adjoint w) :
    irgnStep F F' x₀ yδ x α - x_exact = tikhonovOp (F' x) α
        ((yδ - F x_exact) - (F x - F x_exact - F' x (x - x_exact)) + α • w) +
      α • tikhonovResolvent (F' x) α ((F' x_exact - F' x).adjoint w) := by
  rw [irgnStep_error_eq F F' x₀ yδ x x_exact hα, hsrc,
    show (F' x_exact).adjoint w = (F' x).adjoint w + (F' x_exact - F' x).adjoint w by
      rw [map_sub, sub_apply]; abel, map_add, map_add, map_smul, smul_add, add_assoc]
  simp only [tikhonovOp_apply]

private lemma norm_adjoint_sub_le (A B : H₁ →L[ℝ] H₂) (w : H₂) {L d : ℝ}
    (hlip : ‖B - A‖ ≤ L * d) : ‖(A - B).adjoint w‖ ≤ L * d * ‖w‖ :=
  ((A - B).adjoint.le_opNorm w).trans <| by
    rw [LinearIsometryEquiv.norm_map, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right hlip (norm_nonneg w)

/-- Master IRGN one-step error bound under Lipschitz `F'` and source condition. -/
theorem irgnStep_norm_error_le (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂) (x₀ : H₁) (yδ : H₂)
    (x x_exact : H₁) (w : H₂) {α δ L : ℝ} (hα : 0 < α) (hyδ : ‖yδ - F x_exact‖ ≤ δ)
    (htay : ‖F x - F x_exact - F' x (x - x_exact)‖ ≤ (L / 2) * ‖x - x_exact‖ ^ 2)
    (hlip : ‖F' x - F' x_exact‖ ≤ L * ‖x - x_exact‖)
    (hsrc : x₀ - x_exact = (F' x_exact).adjoint w) :
    ‖irgnStep F F' x₀ yδ x α - x_exact‖ ≤ δ / (2 * √α) + (L / (4 * √α)) * ‖x - x_exact‖ ^ 2 +
        (√α / 2) * ‖w‖ + L * ‖w‖ * ‖x - x_exact‖ := by
  let A := F' x; let R := tikhonovResolvent A α; let K := tikhonovOp A α
  have hK := opNorm_tikhonovOp_le A hα; have hR := opNorm_tikhonovResolvent_le A hα
  have h1 : ‖K ((yδ - F x_exact) - (F x - F x_exact - A (x - x_exact)))‖ ≤
      δ / (2 * √α) + (L / (4 * √α)) * ‖x - x_exact‖ ^ 2 :=
    ((K.le_opNorm _).trans (mul_le_mul hK ((norm_sub_le _ _).trans (add_le_add hyδ htay))
      (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have h2 : ‖α • K w‖ ≤ (√α / 2) * ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg hα.le]
    calc α * ‖K w‖ ≤ α * (1 / (2 * √α) * ‖w‖) :=
          mul_le_mul_of_nonneg_left ((K.le_opNorm w).trans (by gcongr)) hα.le
      _ = (α / √α) / 2 * ‖w‖ := by ring
      _ = (√α / 2) * ‖w‖ := by rw [div_sqrt_mul_self hα]
  have h3 : ‖α • R ((F' x_exact - A).adjoint w)‖ ≤ L * ‖w‖ * ‖x - x_exact‖ := by
    rw [norm_smul, Real.norm_of_nonneg hα.le]
    exact (mul_le_mul_of_nonneg_left ((R.le_opNorm _).trans (mul_le_mul hR
      (norm_adjoint_sub_le (F' x_exact) A w hlip) (norm_nonneg _) (by positivity))) hα.le).trans_eq
      (by rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]; ring)
  rw [irgnStep_error_split F F' x₀ yδ x x_exact w hα hsrc, map_add, map_smul, add_assoc]
  linarith [norm_add_le (K ((yδ - F x_exact) - (F x - F x_exact - A (x - x_exact))))
    (α • K w + α • R ((F' x_exact - A).adjoint w)),
    norm_add_le (α • K w) (α • R ((F' x_exact - A).adjoint w)), h1, h2, h3]

/-- Inductive IRGN error bound `‖x_k - x_exact‖ ≤ C₀ * √(α₀ * q ^ k)` prior to stopping. -/
theorem irgnIter_norm_le_of_alpha_ge (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂) (x₀ x_exact : H₁)
    (yδ : H₂) (w : H₂) {α₀ q c₁ δ L r : ℝ} (hα₀ : 0 < α₀) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hc₁ : 0 < c₁) (hL : 0 ≤ L) (hsrc : x₀ - x_exact = (F' x_exact).adjoint w)
    (hLw : L * ‖w‖ ≤ q / 4) (hLc₁ : L ≤ (q / 2) * c₁) (hα₀_lb : q * ‖F' x_exact‖ ^ 2 ≤ α₀)
    (hr : ((1 / c₁ + ‖w‖) / √q) * √α₀ ≤ r)
    (hF : ∀ z ∈ Metric.closedBall x_exact r, HasFDerivAt F (F' z) z)
    (hLip : ∀ u ∈ Metric.closedBall x_exact r, ∀ v ∈ Metric.closedBall x_exact r,
      ‖F' u - F' v‖ ≤ L * ‖u - v‖) (hyδ : ‖yδ - F x_exact‖ ≤ δ) :
    let α := fun j : ℕ ↦ α₀ * q ^ j; let C₀ := (1 / c₁ + ‖w‖) / √q
    ∀ k : ℕ, (∀ j < k, c₁ * δ ≤ α j) → ‖irgnIter F F' x₀ yδ α k - x_exact‖ ≤ C₀ * √(α k) := by
  intro α C₀ k hk_ge; have hC₀_nn : 0 ≤ C₀ := by positivity
  induction k with
  | zero =>
      rw [irgnIter_zero, hsrc]
      have hle : ‖(F' x_exact).adjoint w‖ ≤ ‖F' x_exact‖ * ‖w‖ := by
        simpa [LinearIsometryEquiv.norm_map] using (F' x_exact).adjoint.le_opNorm w
      have hsq : ‖F' x_exact‖ ≤ √(α₀ / q) :=
        Real.le_sqrt_of_sq_le ((le_div_iff₀ hq₀).mpr (by linarith))
      refine (hle.trans (mul_le_mul_of_nonneg_right hsq (norm_nonneg w))).trans ?_
      rw [show √(α₀ / q) * ‖w‖ = (‖w‖ / √q) * √(α 0) by
        simp only [α, pow_zero, mul_one, Real.sqrt_div hα₀.le]; ring]
      gcongr; dsimp [C₀]; exact div_le_div_of_nonneg_right (by linarith [one_div_pos.mpr hc₁])
        (Real.sqrt_nonneg q)
  | succ k ih =>
      let x := irgnIter F F' x₀ yδ α k
      have hk_prev : ‖x - x_exact‖ ≤ C₀ * √(α k) := ih fun j hj ↦ hk_ge j (Nat.lt_succ_of_lt hj)
      have hαk_pos : 0 < α k := mul_pos hα₀ (pow_pos hq₀ k)
      have hxk_ball : x ∈ Metric.closedBall x_exact r := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hk_prev.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (mul_le_of_le_one_right hα₀.le (pow_le_one₀ hq₀.le hq₁.le))) hC₀_nn).trans hr)
      have hx_dag_ball : x_exact ∈ Metric.closedBall x_exact r := Metric.mem_closedBall.mpr <| by
        rw [dist_self]; exact (mul_nonneg hC₀_nn (Real.sqrt_nonneg _)).trans hr
      have hseg := (convex_closedBall x_exact r).segment_subset hxk_ball hx_dag_ball
      have htay : ‖F x - F x_exact - F' x (x - x_exact)‖ ≤ (L / 2) * ‖x - x_exact‖ ^ 2 := by
        have hrem := norm_sub_fderiv_le_half_mul_sq F F' (fun z hz ↦ hF z (hseg hz))
          (fun z hz ↦ hLip z (hseg hz) _ hxk_ball)
        rw [show F x - F x_exact - F' x (x - x_exact) = -(F x_exact - F x - F' x (x_exact - x)) by
          rw [← neg_sub x x_exact, map_neg]; abel, norm_neg]
        exact hrem.trans_eq (by rw [norm_sub_rev x_exact])
      have hstep := irgnStep_norm_error_le F F' x₀ yδ x x_exact w
        hαk_pos hyδ htay (hLip _ hxk_ball _ hx_dag_ball) hsrc
      have hδ_le : δ / (2 * √(α k)) ≤ √(α k) / (2 * c₁) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hk_ge k (Nat.lt_succ_self k), Real.mul_self_sqrt hαk_pos.le]
      have hsq_k : ‖x - x_exact‖ ^ 2 ≤ C₀ ^ 2 * α k := by
        simpa only [mul_pow, Real.sq_sqrt hαk_pos.le] using
          pow_le_pow_left₀ (norm_nonneg _) hk_prev 2
      have hquad : (L / (4 * √(α k))) * ‖x - x_exact‖ ^ 2 ≤ (L * C₀ ^ 2 / 4) * √(α k) := by
        calc (L / (4 * √(α k))) * ‖x - x_exact‖ ^ 2
            ≤ (L / (4 * √(α k))) * (C₀ ^ 2 * α k) := mul_le_mul_of_nonneg_left hsq_k (by positivity)
          _ = (L * C₀ ^ 2 / 4) * (α k / √(α k)) := by ring
          _ = (L * C₀ ^ 2 / 4) * √(α k) := by rw [div_sqrt_mul_self hαk_pos]
      have hq_le_sqrt : q ≤ √q := Real.le_sqrt_of_sq_le (by nlinarith)
      have hLC₀ : L * C₀ ≤ (3 / 4 : ℝ) * √q := by
        have hdiv : L / c₁ ≤ q / 2 := (div_le_iff₀ hc₁).mpr hLc₁
        calc L * C₀ = (L / c₁ + L * ‖w‖) / √q := by dsimp [C₀]; ring
          _ ≤ ((3 / 4 : ℝ) * q) / √q :=
              div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg q)
          _ = (3 / 4 : ℝ) * √q := by rw [mul_div_assoc, div_sqrt_mul_self hq₀]
      have hcomb : 1 / (2 * c₁) + L * C₀ ^ 2 / 4 + ‖w‖ / 2 + L * ‖w‖ * C₀ ≤ √q * C₀ := by
        have hc_eq : 1 / (2 * c₁) + ‖w‖ / 2 = (√q / 2) * C₀ := by dsimp [C₀]; field_simp
        nlinarith [mul_le_mul_of_nonneg_right hLC₀ hC₀_nn,
          mul_le_mul_of_nonneg_right (by linarith : L * ‖w‖ ≤ √q / 4) hC₀_nn,
          mul_nonneg (Real.sqrt_nonneg q) hC₀_nn]
      have hα_succ : √q * √(α k) = √(α (k + 1)) := by
        rw [← Real.sqrt_mul hq₀.le]; congr 1; dsimp [α]; rw [pow_succ]; ring
      have hlin : L * ‖w‖ * ‖x - x_exact‖ ≤ L * ‖w‖ * C₀ * √(α k) :=
        (mul_le_mul_of_nonneg_left hk_prev (by positivity)).trans_eq (by ring)
      rw [irgnIter_succ]
      refine (hstep.trans (add_le_add (add_le_add (add_le_add hδ_le hquad) le_rfl) hlin)).trans ?_
      rw [show √(α k) / (2 * c₁) + (L * C₀ ^ 2 / 4) * √(α k) + (√(α k) / 2) * ‖w‖ +
          L * ‖w‖ * C₀ * √(α k) =
        (1 / (2 * c₁) + L * C₀ ^ 2 / 4 + ‖w‖ / 2 + L * ‖w‖ * C₀) * √(α k) by ring]
      exact (mul_le_mul_of_nonneg_right hcomb (Real.sqrt_nonneg _)).trans_eq
        (by rw [mul_right_comm, hα_succ, mul_comm])

private lemma sqrt_pow_nonneg {q : ℝ} (hq : 0 ≤ q) : ∀ k : ℕ, √(q ^ k) = (√q) ^ k
  | 0 => by simp
  | k + 1 => by rw [pow_succ, Real.sqrt_mul (pow_nonneg hq k), sqrt_pow_nonneg hq k, pow_succ]

/-- Exact-data geometric convergence of IRGN (`δ = 0`). -/
theorem irgnIter_exact_converges (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂) (x₀ x_exact : H₁)
    (w : H₂) {α₀ q c₁ L r : ℝ} (hα₀ : 0 < α₀) (hq₀ : 0 < q) (hq₁ : q < 1) (hc₁ : 0 < c₁)
    (hL : 0 ≤ L) (hsrc : x₀ - x_exact = (F' x_exact).adjoint w) (hLw : L * ‖w‖ ≤ q / 4)
    (hLc₁ : L ≤ (q / 2) * c₁) (hα₀_lb : q * ‖F' x_exact‖ ^ 2 ≤ α₀)
    (hr : ((1 / c₁ + ‖w‖) / √q) * √α₀ ≤ r)
    (hF : ∀ z ∈ Metric.closedBall x_exact r, HasFDerivAt F (F' z) z)
    (hLip : ∀ u ∈ Metric.closedBall x_exact r, ∀ v ∈ Metric.closedBall x_exact r,
      ‖F' u - F' v‖ ≤ L * ‖u - v‖) :
    Tendsto (fun k ↦ irgnIter F F' x₀ (F x_exact) (fun j ↦ α₀ * q ^ j) k) atTop (𝓝 x_exact) := by
  let α := fun j : ℕ ↦ α₀ * q ^ j; let C₀ := (1 / c₁ + ‖w‖) / √q
  have hbd : ∀ k : ℕ, ‖irgnIter F F' x₀ (F x_exact) α k - x_exact‖ ≤ C₀ * √α₀ * (√q) ^ k :=
    fun k ↦ (irgnIter_norm_le_of_alpha_ge F F' x₀ x_exact (F x_exact) w (δ := 0) hα₀ hq₀ hq₁ hc₁ hL
      hsrc hLw hLc₁ hα₀_lb hr hF hLip (by simp) k
      (fun j _ ↦ by rw [mul_zero]; exact (mul_pos hα₀ (pow_pos hq₀ j)).le)).trans_eq
      (by rw [Real.sqrt_mul hα₀.le, sqrt_pow_nonneg hq₀.le]; ring)
  rw [tendsto_iff_norm_sub_tendsto_zero]; refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
  have hsq : √q < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hq₀.le hq₁
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg q) hsq).const_mul (C₀ * √α₀)

/-- Existence of an a priori geometric IRGN stopping index `k_*`. -/
theorem exists_irgn_apriori_stop {α₀ q c₁ δ : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hc₁ : 0 < c₁)
    (hδ : 0 < δ) : ∃ k_star : ℕ, α₀ * q ^ k_star ≤ c₁ * δ ∧ (∀ j < k_star, c₁ * δ < α₀ * q ^ j) ∧
      (c₁ * δ ≤ α₀ → q * (c₁ * δ) ≤ α₀ * q ^ k_star) := by
  have hex : ∃ k : ℕ, α₀ * q ^ k ≤ c₁ * δ :=
    (((by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq₁).const_mul α₀ :
      Tendsto (fun k : ℕ ↦ α₀ * q ^ k) atTop (𝓝 0))).eventually
      (Iic_mem_nhds (mul_pos hc₁ hδ))).exists
  classical
  let k_star := Nat.find hex
  refine ⟨k_star, Nat.find_spec hex, fun j hj ↦ lt_of_not_ge (Nat.find_min hex hj), fun h0 ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k_star with hk0 | hk_pos
  · rw [hk0, pow_zero, mul_one]; exact (mul_le_of_le_one_left (by positivity) hq₁.le).trans h0
  · have hprev := lt_of_not_ge (Nat.find_min hex (Nat.pred_lt hk_pos.ne'))
    calc q * (c₁ * δ) ≤ q * (α₀ * q ^ (k_star - 1)) := mul_le_mul_of_nonneg_left hprev.le hq₀.le
      _ = α₀ * q ^ k_star := by
        rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt hk_pos)]

/-- **Bakushinskii's regularized Gauss–Newton source-condition convergence rate**: `O(δ^(1/2))`
error at `α_{k_*} ≈ δ` under Lipschitz `F'` and source condition `x₀ - x† = (F' x†)* w`. -/
theorem bakushinskii_regularizedNewton_sourceRate (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂)
    (x₀ x_exact : H₁) (yδ : H₂) (w : H₂) {α₀ q c₁ c₂ δ L r : ℝ} (hα₀ : 0 < α₀) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hc₁ : 0 < c₁) (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hsrc : x₀ - x_exact = (F' x_exact).adjoint w) (hLw : L * ‖w‖ ≤ q / 4)
    (hLc₁ : L ≤ (q / 2) * c₁) (hα₀_lb : q * ‖F' x_exact‖ ^ 2 ≤ α₀)
    (hr : ((1 / c₁ + ‖w‖) / √q) * √α₀ ≤ r)
    (hF : ∀ z ∈ Metric.closedBall x_exact r, HasFDerivAt F (F' z) z)
    (hLip : ∀ u ∈ Metric.closedBall x_exact r, ∀ v ∈ Metric.closedBall x_exact r,
      ‖F' u - F' v‖ ≤ L * ‖u - v‖) (hyδ : ‖yδ - F x_exact‖ ≤ δ)
    {k_star : ℕ} (hk_pre : ∀ j < k_star, c₁ * δ ≤ α₀ * q ^ j)
    (hk_stop : α₀ * q ^ k_star ≤ c₂ * δ) :
    ‖irgnIter F F' x₀ yδ (fun j ↦ α₀ * q ^ j) k_star - x_exact‖ ≤
      ((1 / c₁ + ‖w‖) / √q) * √c₂ * √δ := by
  have hk := irgnIter_norm_le_of_alpha_ge F F' x₀ x_exact yδ w hα₀ hq₀ hq₁ hc₁ hL
    hsrc hLw hLc₁ hα₀_lb hr hF hLip hyδ k_star hk_pre
  have hc₂ : 0 ≤ c₂ := by
    by_cases hδ0 : δ = 0
    · by_contra hc2; push Not at hc2
      have hpos := mul_pos hα₀ (pow_pos hq₀ k_star); rw [hδ0, mul_zero] at hk_stop; linarith
    · exact nonneg_of_mul_nonneg_left ((mul_pos hα₀ (pow_pos hq₀ k_star)).le.trans hk_stop)
        (lt_of_le_of_ne hδ (Ne.symm hδ0))
  exact hk.trans ((mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hk_stop).trans_eq
    (Real.sqrt_mul hc₂ δ)) (by positivity)).trans_eq (by ring))

/-- One-step IRGN nonlinear residual bound under Lipschitz `F'` and source condition. -/
theorem irgnStep_residual_le_of_lip (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂) (x₀ x x_exact : H₁)
    (yδ : H₂) (w : H₂) {α δ L : ℝ} (hα : 0 < α) (hyδ : ‖yδ - F x_exact‖ ≤ δ)
    (htay_x : ‖F x - F x_exact - F' x (x - x_exact)‖ ≤ (L / 2) * ‖x - x_exact‖ ^ 2)
    (htay_z : ‖F (irgnStep F F' x₀ yδ x α) - F x_exact -
      F' x_exact (irgnStep F F' x₀ yδ x α - x_exact)‖ ≤
      (L / 2) * ‖irgnStep F F' x₀ yδ x α - x_exact‖ ^ 2)
    (hlip : ‖F' x - F' x_exact‖ ≤ L * ‖x - x_exact‖)
    (hsrc : x₀ - x_exact = (F' x_exact).adjoint w) :
    let z := irgnStep F F' x₀ yδ x α
    ‖yδ - F z‖ ≤ 2 * δ + (L / 2) * ‖x - x_exact‖ ^ 2 + α * ‖w‖ +
      (1 / 2) * L * ‖w‖ * √α * ‖x - x_exact‖ +
      (L / 2) * ‖z - x_exact‖ ^ 2 + L * ‖x - x_exact‖ * ‖z - x_exact‖ := by
  intro z; let A := F' x; let K := tikhonovOp A α; let R := tikhonovResolvent A α
  have hAK : ‖A (K ((yδ - F x_exact) - (F x - F x_exact - A (x - x_exact)) + α • w))‖ ≤
      δ + (L / 2) * ‖x - x_exact‖ ^ 2 + α * ‖w‖ :=
    (opNorm_comp_tikhonovOp_le A hα _).trans <| by
      linarith [norm_add_le ((yδ - F x_exact) - (F x - F x_exact - A (x - x_exact))) (α • w),
        norm_sub_le (yδ - F x_exact) (F x - F x_exact - A (x - x_exact)),
        show ‖α • w‖ = α * ‖w‖ by rw [norm_smul, Real.norm_of_nonneg hα.le]]
  have hAR : ‖A (α • R ((F' x_exact - A).adjoint w))‖ ≤ (1 / 2) * L * ‖w‖ * √α * ‖x - x_exact‖ := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg hα.le]
    have hop : ‖A ∘L R‖ ≤ 1 / (2 * √α) := by
      have hadj : (A ∘L R).adjoint = K := by
        ext v; simp [K, R, tikhonovOp_apply, (isSelfAdjoint_tikhonovResolvent A α).adjoint_eq]
      rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (A ∘L R), hadj]
      exact opNorm_tikhonovOp_le A hα
    calc α * ‖A (R ((F' x_exact - A).adjoint w))‖
        ≤ α * ((1 / (2 * √α)) * (L * ‖x - x_exact‖ * ‖w‖)) :=
          mul_le_mul_of_nonneg_left (((A ∘L R).le_opNorm _).trans (mul_le_mul hop
            (norm_adjoint_sub_le (F' x_exact) A w hlip) (norm_nonneg _) (by positivity))) hα.le
      _ = (1 / 2) * L * ‖w‖ * (α / √α) * ‖x - x_exact‖ := by ring
      _ = (1 / 2) * L * ‖w‖ * √α * ‖x - x_exact‖ := by rw [div_sqrt_mul_self hα]
  have hAe : ‖A (z - x_exact)‖ ≤ δ + (L / 2) * ‖x - x_exact‖ ^ 2 + α * ‖w‖ +
      (1 / 2) * L * ‖w‖ * √α * ‖x - x_exact‖ := by
    rw [irgnStep_error_split F F' x₀ yδ x x_exact w hα hsrc, map_add]
    exact (norm_add_le _ _).trans (add_le_add hAK hAR)
  have hFdiff : ‖(F' x_exact - A) (z - x_exact)‖ ≤ L * ‖x - x_exact‖ * ‖z - x_exact‖ :=
    ((F' x_exact - A).le_opNorm _).trans
      (by rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hlip (norm_nonneg _))
  rw [show yδ - F z = (yδ - F x_exact) - A (z - x_exact) -
    (F z - F x_exact - F' x_exact (z - x_exact)) - (F' x_exact - A) (z - x_exact) by
    rw [sub_apply, map_sub]; abel]
  linarith [norm_sub_le ((yδ - F x_exact) - A (z - x_exact) -
    (F z - F x_exact - F' x_exact (z - x_exact))) ((F' x_exact - A) (z - x_exact)),
    norm_sub_le ((yδ - F x_exact) - A (z - x_exact)) (F z - F x_exact - F' x_exact (z - x_exact)),
    norm_sub_le (yδ - F x_exact) (A (z - x_exact)), htay_z, hFdiff, hAe]
end IRGNTheory

/-! ## Tangential Cone Condition, Nonlinear Landweber, and Discrepancy Principle -/

section TangentialConeDiscrepancy
variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
/-- One step of the nonlinear Landweber iteration `x ↦ x + ω • (F' x).adjoint (yδ - F x)`. -/
def nonlinLandweberStep (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂) (ω : ℝ) (yδ : H₂) (x : H₁) :
    H₁ := x + ω • (F' x).adjoint (yδ - F x)

/-- Definitional unfolding of `nonlinLandweberStep`. -/
theorem nonlinLandweberStep_def (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂) (ω : ℝ) (yδ : H₂)
    (x : H₁) : nonlinLandweberStep F F' ω yδ x = x + ω • (F' x).adjoint (yδ - F x) := by rfl

/-- Nonlinear Landweber iteration sequence starting at `x₀`. -/
def nonlinLandweberIter (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂) (x₀ : H₁) (ω : ℝ) (yδ : H₂) :
    ℕ → H₁
  | 0 => x₀ | k + 1 => nonlinLandweberStep F F' ω yδ (nonlinLandweberIter F F' x₀ ω yδ k)

/-- Initial iterate of `nonlinLandweberIter`. -/
@[simp, grind =] theorem nonlinLandweberIter_zero (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂)
    (x₀ : H₁) (ω : ℝ) (yδ : H₂) : nonlinLandweberIter F F' x₀ ω yδ 0 = x₀ := by rfl

/-- Recursive step of `nonlinLandweberIter`. -/
@[simp, grind =] theorem nonlinLandweberIter_succ (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂)
    (x₀ : H₁) (ω : ℝ) (yδ : H₂) (k : ℕ) : nonlinLandweberIter F F' x₀ ω yδ (k + 1) =
      nonlinLandweberStep F F' ω yδ (nonlinLandweberIter F F' x₀ ω yδ k) := by rfl

private lemma landweber_cone_coeff_pos {ω η τ : ℝ} (hω : 0 < ω) (hη₀ : 0 ≤ η) (hη : η < 1 / 2)
    (hτ : 2 * (1 + η) / (1 - 2 * η) < τ) : 0 < ω * (1 - 2 * η - 2 * (1 + η) / τ) := by
  have h12 : 0 < 1 - 2 * η := by linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le (div_pos (by linarith) h12) hτ.le
  exact mul_pos hω (sub_pos.mpr ((div_lt_iff₀ hτ_pos).mpr (by linarith [(div_lt_iff₀ h12).mp hτ])))

/-- **Nonlinear Landweber monotonicity under Scherzer's tangential cone condition**. -/
theorem nonlinLandweberStep_mono_of_tangentialCone (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂)
    (u x_exact : H₁) (yδ : H₂) {ω η τ δ : ℝ} (hω : 0 < ω) (hωF : ω * ‖F' u‖ ^ 2 ≤ 1)
    (hη₀ : 0 ≤ η) (hη : η < 1 / 2) (hτ : 2 * (1 + η) / (1 - 2 * η) < τ)
    (hyδ : ‖yδ - F x_exact‖ ≤ δ)
    (hcone : ‖F x_exact - F u - F' u (x_exact - u)‖ ≤ η * ‖F x_exact - F u‖)
    (hdisc : τ * δ ≤ ‖yδ - F u‖) :
    0 < ω * (1 - 2 * η - 2 * (1 + η) / τ) ∧
      ‖nonlinLandweberStep F F' ω yδ u - x_exact‖ ^ 2 ≤
        ‖u - x_exact‖ ^ 2 - ω * (1 - 2 * η - 2 * (1 + η) / τ) * ‖yδ - F u‖ ^ 2 := by
  have hc_pos := landweber_cone_coeff_pos hω hη₀ hη hτ
  have hτ_pos : 0 < τ := lt_trans (div_pos (by linarith) (by linarith)) hτ; refine ⟨hc_pos, ?_⟩
  let A := F' u; let r := yδ - F u; let d := yδ - F x_exact
  let t := F x_exact - F u - A (x_exact - u)
  have hAe : A (u - x_exact) = -r + (d + t) := by
    dsimp [r, d, t]; rw [← neg_sub x_exact u, map_neg]; abel
  have hsq : ‖nonlinLandweberStep F F' ω yδ u - x_exact‖ ^ 2 =
      ‖u - x_exact‖ ^ 2 + 2 * ω * ⟪A (u - x_exact), r⟫_ℝ + ω ^ 2 * ‖A.adjoint r‖ ^ 2 := by
    rw [nonlinLandweberStep_def, add_sub_right_comm, norm_add_sq_real, norm_smul,
      Real.norm_of_nonneg hω.le, real_inner_smul_right, A.adjoint_inner_right]; ring
  have hinner_eq : ⟪A (u - x_exact), r⟫_ℝ = -‖r‖ ^ 2 + ⟪d + t, r⟫_ℝ := by
    rw [hAe, inner_add_left, inner_neg_left, real_inner_self_eq_norm_sq]
  have ht_bd : ‖t‖ ≤ η * (δ + ‖r‖) := hcone.trans <| by
    rw [show F x_exact - F u = r - d by dsimp [r, d]; abel]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by rw [add_comm]; gcongr)) hη₀
  have hinner_bd : ⟪d + t, r⟫_ℝ ≤ ((1 + η) * δ + η * ‖r‖) * ‖r‖ :=
    ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (norm_add_le _ _)
      (norm_nonneg _))).trans (by nlinarith [norm_nonneg r])
  have hω_sq : ω ^ 2 * ‖A.adjoint r‖ ^ 2 ≤ ω * ‖r‖ ^ 2 := by
    have hadj : ‖A.adjoint r‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖r‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) ((A.adjoint.le_opNorm r).trans_eq
        (by rw [LinearIsometryEquiv.norm_map])) 2).trans_eq (mul_pow _ _ _)
    calc ω ^ 2 * ‖A.adjoint r‖ ^ 2 ≤ ω ^ 2 * (‖A‖ ^ 2 * ‖r‖ ^ 2) := by gcongr
      _ = ω * ((ω * ‖F' u‖ ^ 2) * ‖r‖ ^ 2) := by dsimp [A]; ring
      _ ≤ ω * (1 * ‖r‖ ^ 2) := by gcongr
      _ = ω * ‖r‖ ^ 2 := by ring
  have hδ_le : δ ≤ ‖r‖ / τ := (le_div_iff₀ hτ_pos).mpr (by linarith)
  have hmul : 2 * ω * (1 + η) * δ * ‖r‖ ≤ 2 * ω * (1 + η) * (‖r‖ / τ) * ‖r‖ := by gcongr
  have hid : 2 * ω * (1 + η) * (‖r‖ / τ) * ‖r‖ = ω * (2 * (1 + η) / τ) * ‖r‖ ^ 2 := by ring
  nlinarith [hsq, hinner_eq, hinner_bd, hω_sq, hmul, hid]

/-- Telescoping cumulative residual bound for `nonlinLandweberIter` prior to Morozov stopping. -/
theorem nonlinLandweberIter_sum_residual_le (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂)
    (x₀ x_exact : H₁) (yδ : H₂) {ω η τ δ ρ : ℝ} (hω : 0 < ω) (hη₀ : 0 ≤ η) (hη : η < 1 / 2)
    (hτ : 2 * (1 + η) / (1 - 2 * η) < τ) (hyδ : ‖yδ - F x_exact‖ ≤ δ) (hx₀ : ‖x₀ - x_exact‖ ≤ ρ)
    (hM : ∀ u ∈ Metric.closedBall x_exact ρ, ω * ‖F' u‖ ^ 2 ≤ 1)
    (hcone : ∀ u ∈ Metric.closedBall x_exact ρ,
      ‖F x_exact - F u - F' u (x_exact - u)‖ ≤ η * ‖F x_exact - F u‖)
    (k : ℕ) (hpre : ∀ j < k, τ * δ ≤ ‖yδ - F (nonlinLandweberIter F F' x₀ ω yδ j)‖) :
    nonlinLandweberIter F F' x₀ ω yδ k ∈ Metric.closedBall x_exact ρ ∧
      ‖nonlinLandweberIter F F' x₀ ω yδ k - x_exact‖ ^ 2 +
        (ω * (1 - 2 * η - 2 * (1 + η) / τ)) *
          ∑ j ∈ Finset.range k, ‖yδ - F (nonlinLandweberIter F F' x₀ ω yδ j)‖ ^ 2 ≤
        ‖x₀ - x_exact‖ ^ 2 := by
  let u := nonlinLandweberIter F F' x₀ ω yδ; let c := ω * (1 - 2 * η - 2 * (1 + η) / τ)
  induction k with
  | zero => simp [hx₀, Metric.mem_closedBall, dist_eq_norm]
  | succ k ih =>
      obtain ⟨hk_ball, hk_sum⟩ := ih fun j hj ↦ hpre j (Nat.lt_succ_of_lt hj)
      obtain ⟨hc_pos, hmono⟩ := nonlinLandweberStep_mono_of_tangentialCone F F' (u k) x_exact yδ
        hω (hM (u k) hk_ball) hη₀ hη hτ hyδ (hcone (u k) hk_ball) (hpre k (Nat.lt_succ_self k))
      have hmono' : ‖u (k + 1) - x_exact‖ ^ 2 ≤ ‖u k - x_exact‖ ^ 2 - c * ‖yδ - F (u k)‖ ^ 2 := by
        simpa only [u, c, nonlinLandweberIter_succ] using hmono
      have hk_sum' : ‖u k - x_exact‖ ^ 2 + c * ∑ j ∈ Finset.range k, ‖yδ - F (u j)‖ ^ 2 ≤
          ‖x₀ - x_exact‖ ^ 2 := hk_sum
      have hsum_succ : ‖u (k + 1) - x_exact‖ ^ 2 +
          c * ∑ j ∈ Finset.range (k + 1), ‖yδ - F (u j)‖ ^ 2 ≤ ‖x₀ - x_exact‖ ^ 2 := by
        rw [Finset.sum_range_succ, mul_add]; linarith
      have hsum_nn : 0 ≤ c * ∑ j ∈ Finset.range (k + 1), ‖yδ - F (u j)‖ ^ 2 :=
        mul_nonneg hc_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      exact ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; exact (le_of_sq_le_sq (by linarith)
        (norm_nonneg _)).trans hx₀, hsum_succ⟩

/-- **Finite termination of Morozov's discrepancy principle for nonlinear Landweber**. -/
theorem nonlinLandweberIter_discrepancy_finiteTermination (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂)
    (x₀ x_exact : H₁) (yδ : H₂) {ω η τ δ ρ : ℝ} (hω : 0 < ω) (hη₀ : 0 ≤ η) (hη : η < 1 / 2)
    (hτ : 2 * (1 + η) / (1 - 2 * η) < τ) (hδ : 0 < δ) (hyδ : ‖yδ - F x_exact‖ ≤ δ)
    (hx₀ : ‖x₀ - x_exact‖ ≤ ρ) (hM : ∀ u ∈ Metric.closedBall x_exact ρ, ω * ‖F' u‖ ^ 2 ≤ 1)
    (hcone : ∀ u ∈ Metric.closedBall x_exact ρ,
      ‖F x_exact - F u - F' u (x_exact - u)‖ ≤ η * ‖F x_exact - F u‖) :
    let u := nonlinLandweberIter F F' x₀ ω yδ; let c := ω * (1 - 2 * η - 2 * (1 + η) / τ)
    ∃ k_star : ℕ, ‖yδ - F (u k_star)‖ ≤ τ * δ ∧ (∀ j < k_star, τ * δ < ‖yδ - F (u j)‖) ∧
      ‖u k_star - x_exact‖ ^ 2 + c * ∑ j ∈ Finset.range k_star, ‖yδ - F (u j)‖ ^ 2 ≤
        ‖x₀ - x_exact‖ ^ 2 ∧ (k_star : ℝ) * (c * (τ * δ) ^ 2) ≤ ‖x₀ - x_exact‖ ^ 2 := by
  intro u c; have hc_pos := landweber_cone_coeff_pos hω hη₀ hη hτ
  have hτ_pos : 0 < τ := lt_trans (div_pos (by linarith) (by linarith)) hτ
  have hsum_lb : ∀ m : ℕ, (∀ j < m, τ * δ ≤ ‖yδ - F (u j)‖) →
      (m : ℝ) * (c * (τ * δ) ^ 2) ≤ c * ∑ j ∈ Finset.range m, ‖yδ - F (u j)‖ ^ 2 := fun m hm ↦ by
    have ht : (m : ℝ) * (τ * δ) ^ 2 ≤ ∑ j ∈ Finset.range m, ‖yδ - F (u j)‖ ^ 2 := by
      simpa using Finset.sum_le_sum (s := Finset.range m) (f := fun _ ↦ (τ * δ) ^ 2)
        (g := fun j ↦ ‖yδ - F (u j)‖ ^ 2) fun j hj ↦
          pow_le_pow_left₀ (by positivity) (hm j (Finset.mem_range.mp hj)) 2
    exact (mul_le_mul_of_nonneg_left ht hc_pos.le).trans_eq' (by ring)
  have hex : ∃ k : ℕ, ‖yδ - F (u k)‖ ≤ τ * δ := by
    by_contra hnone; push Not at hnone
    obtain ⟨N, hN⟩ := exists_nat_gt (‖x₀ - x_exact‖ ^ 2 / (c * (τ * δ) ^ 2))
    have hsum := (nonlinLandweberIter_sum_residual_le F F' x₀ x_exact yδ hω hη₀ hη hτ hyδ
      hx₀ hM hcone N fun j _ ↦ (hnone j).le).2
    have hmul := hsum_lb N fun j _ ↦ (hnone j).le
    have hlt := (div_lt_iff₀ (mul_pos hc_pos (sq_pos_of_pos (mul_pos hτ_pos hδ)))).mp hN
    linarith [sq_nonneg ‖u N - x_exact‖]
  classical
  let k_star := Nat.find hex
  have hk_min : ∀ j < k_star, τ * δ < ‖yδ - F (u j)‖ :=
    fun j hj ↦ lt_of_not_ge (Nat.find_min hex hj)
  have hk_sum := (nonlinLandweberIter_sum_residual_le F F' x₀ x_exact yδ hω hη₀ hη hτ hyδ
    hx₀ hM hcone k_star fun j hj ↦ (hk_min j hj).le).2
  exact ⟨k_star, Nat.find_spec hex, hk_min, hk_sum, by
    linarith [hsum_lb k_star fun j hj ↦ (hk_min j hj).le, sq_nonneg ‖u k_star - x_exact‖]⟩

/-- Exact-data nonlinear Landweber residual convergence `‖F u_k - F x_exact‖ → 0`. -/
theorem nonlinLandweberIter_exact_residual_tendsto_zero (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂)
    (x₀ x_exact : H₁) {ω η ρ : ℝ} (hω : 0 < ω) (hη₀ : 0 ≤ η) (hη : η < 1 / 2)
    (hx₀ : ‖x₀ - x_exact‖ ≤ ρ) (hM : ∀ u ∈ Metric.closedBall x_exact ρ, ω * ‖F' u‖ ^ 2 ≤ 1)
    (hcone : ∀ u ∈ Metric.closedBall x_exact ρ,
      ‖F x_exact - F u - F' u (x_exact - u)‖ ≤ η * ‖F x_exact - F u‖) :
    Tendsto (fun k ↦ ‖F (nonlinLandweberIter F F' x₀ ω (F x_exact) k) - F x_exact‖)
      atTop (𝓝 0) := by
  let τ := 2 * (1 + η) / (1 - 2 * η) + 1
  have hτ : 2 * (1 + η) / (1 - 2 * η) < τ := by dsimp [τ]; linarith
  have hc_pos := landweber_cone_coeff_pos hω hη₀ hη hτ
  have hsum : ∀ k : ℕ, ∑ j ∈ Finset.range k,
      ‖F (nonlinLandweberIter F F' x₀ ω (F x_exact) j) - F x_exact‖ ^ 2 ≤
      ‖x₀ - x_exact‖ ^ 2 / (ω * (1 - 2 * η - 2 * (1 + η) / τ)) := fun k ↦ by
    have hk := (nonlinLandweberIter_sum_residual_le F F' x₀ x_exact (F x_exact) (δ := 0) hω hη₀ hη
      hτ (by simp) hx₀ hM hcone k (fun j _ ↦ by simp [norm_nonneg])).2
    have hsum_eq : ∑ j ∈ Finset.range k,
        ‖F x_exact - F (nonlinLandweberIter F F' x₀ ω (F x_exact) j)‖ ^ 2 =
        ∑ j ∈ Finset.range k, ‖F (nonlinLandweberIter F F' x₀ ω (F x_exact) j) - F x_exact‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [norm_sub_rev]
    rw [hsum_eq] at hk
    exact (le_div_iff₀ hc_pos).mpr (by
      linarith [sq_nonneg ‖nonlinLandweberIter F F' x₀ ω (F x_exact) k - x_exact‖])
  simpa [Real.sqrt_sq (norm_nonneg _)] using
    (summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum).tendsto_atTop_zero.sqrt

/-- **IRGN residual bound under the tangential cone condition**:
`(1 - η) * ‖yδ - F z‖ ≤ ‖F x + F' x (z - x) - yδ‖ + η * ‖yδ - F x‖`. -/
theorem irgnStep_residual_le_of_tangentialCone (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂) (x₀ : H₁)
    (yδ : H₂) (x : H₁) {α η : ℝ} (hη₀ : 0 ≤ η)
    (hcone : ‖F (irgnStep F F' x₀ yδ x α) - F x - F' x (irgnStep F F' x₀ yδ x α - x)‖ ≤
      η * ‖F (irgnStep F F' x₀ yδ x α) - F x‖) :
    (1 - η) * ‖yδ - F (irgnStep F F' x₀ yδ x α)‖ ≤
      ‖F x + F' x (irgnStep F F' x₀ yδ x α - x) - yδ‖ + η * ‖yδ - F x‖ := by
  let z := irgnStep F F' x₀ yδ x α
  have htri : ‖yδ - F z‖ ≤ ‖F x + F' x (z - x) - yδ‖ + ‖F z - F x - F' x (z - x)‖ := by
    rw [show yδ - F z = (yδ - (F x + F' x (z - x))) - (F z - F x - F' x (z - x)) by abel]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_sub_rev])
  have hFz : ‖F z - F x‖ ≤ ‖yδ - F z‖ + ‖yδ - F x‖ := by
    rw [show F z - F x = (yδ - F x) - (yδ - F z) by abel]
    exact (norm_sub_le _ _).trans_eq (add_comm _ _)
  linarith [mul_le_mul_of_nonneg_left hFz hη₀]

/-- **IRGN variational discrepancy stability under the tangential cone condition**. -/
theorem irgnStep_discrepancy_error_le_of_tangentialCone (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂)
    (x₀ x x_exact : H₁) (yδ : H₂) {α η θ τ δ : ℝ} (hα : 0 < α) (hη₀ : 0 ≤ η) (hηθ : η < θ)
    (hτ : (1 + η) / (θ - η) ≤ τ) (hyδ : ‖yδ - F x_exact‖ ≤ δ)
    (hcone : ‖F x_exact - F x - F' x (x_exact - x)‖ ≤ η * ‖F x_exact - F x‖)
    (hdisc : τ * δ ≤ ‖yδ - F x‖)
    (hlin : θ * ‖yδ - F x‖ ≤ ‖F x + F' x (irgnStep F F' x₀ yδ x α - x) - yδ‖) :
    let z := irgnStep F F' x₀ yδ x α
    α * ‖z - x_exact‖ ^ 2 + α * ‖z - x₀‖ ^ 2 +
        (θ ^ 2 - (η + (1 + η) / τ) ^ 2) * ‖yδ - F x‖ ^ 2 ≤ α * ‖x₀ - x_exact‖ ^ 2 ∧
      ‖z - x_exact‖ ≤ ‖x₀ - x_exact‖ := by
  intro z; have hθ_sub : 0 < θ - η := sub_pos.mpr hηθ
  have hτ_pos : 0 < τ := lt_of_lt_of_le (div_pos (by linarith) hθ_sub) hτ
  have hex := irgnStep_variational_excess F F' x₀ yδ x hα x_exact
  have hlhs_le : ‖F x + F' x (x_exact - x) - yδ‖ ≤ (η + (1 + η) / τ) * ‖yδ - F x‖ := by
    have hFx : ‖F x_exact - F x‖ ≤ ‖yδ - F x‖ + δ := by
      rw [show F x_exact - F x = (yδ - F x) - (yδ - F x_exact) by abel]
      exact (norm_sub_le _ _).trans (by gcongr)
    have hδ_le : δ ≤ ‖yδ - F x‖ / τ := (le_div_iff₀ hτ_pos).mpr (by linarith)
    calc ‖F x + F' x (x_exact - x) - yδ‖
        ≤ ‖-(yδ - F x_exact)‖ + ‖F x_exact - F x - F' x (x_exact - x)‖ := by
          rw [show F x + F' x (x_exact - x) - yδ =
            -(yδ - F x_exact) - (F x_exact - F x - F' x (x_exact - x)) by abel]
          exact norm_sub_le _ _
      _ ≤ (1 + η) * δ + η * ‖yδ - F x‖ := by
          rw [norm_neg]; linarith [hcone.trans (mul_le_mul_of_nonneg_left hFx hη₀)]
      _ ≤ (1 + η) * (‖yδ - F x‖ / τ) + η * ‖yδ - F x‖ := by gcongr
      _ = (η + (1 + η) / τ) * ‖yδ - F x‖ := by field_simp [hτ_pos.ne']; ring
  have hsq1 : ‖F x + F' x (x_exact - x) - yδ‖ ^ 2 ≤ (η + (1 + η) / τ) ^ 2 * ‖yδ - F x‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hlhs_le 2).trans_eq (mul_pow _ _ _)
  have hsq2 : θ ^ 2 * ‖yδ - F x‖ ^ 2 ≤ ‖F x + F' x (z - x) - yδ‖ ^ 2 :=
    (mul_pow _ _ _).symm.trans_le
      (pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) hlin 2)
  have hvar : α * ‖z - x_exact‖ ^ 2 + α * ‖z - x₀‖ ^ 2 +
      (θ ^ 2 - (η + (1 + η) / τ) ^ 2) * ‖yδ - F x‖ ^ 2 ≤ α * ‖x₀ - x_exact‖ ^ 2 := by
    rw [norm_sub_rev x_exact x₀, norm_sub_rev x_exact z] at hex
    linarith [sq_nonneg ‖F' x (x_exact - z)‖]
  have hgap : η + (1 + η) / τ ≤ θ := by
    linarith [(div_le_iff₀ hτ_pos).mpr (((div_le_iff₀ hθ_sub).mp hτ).trans_eq (mul_comm _ _))]
  have hc_nn : 0 ≤ θ ^ 2 - (η + (1 + η) / τ) ^ 2 := by
    have : (η + (1 + η) / τ) ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ (by positivity) hgap 2; linarith
  exact ⟨hvar, le_of_sq_le_sq ((mul_le_mul_iff_right₀ hα).mp (by
    linarith [mul_nonneg hα.le (sq_nonneg ‖z - x₀‖), mul_nonneg hc_nn (sq_nonneg ‖yδ - F x‖)]))
    (norm_nonneg _)⟩

/-- **Engl–Scherzer tangential cone and Morozov discrepancy theorem**. -/
theorem englscherzer_tangentialCone_discrepancy (F : H₁ → H₂) (F' : H₁ → H₁ →L[ℝ] H₂)
    (x₀ x_exact : H₁) (yδ : H₂) {ω η τ δ ρ : ℝ} (hω : 0 < ω) (hη₀ : 0 ≤ η) (hη : η < 1 / 2)
    (hτ : 2 * (1 + η) / (1 - 2 * η) < τ) (hδ : 0 < δ) (hyδ : ‖yδ - F x_exact‖ ≤ δ)
    (hx₀ : ‖x₀ - x_exact‖ ≤ ρ) (hM : ∀ u ∈ Metric.closedBall x_exact ρ, ω * ‖F' u‖ ^ 2 ≤ 1)
    (hcone : ∀ u ∈ Metric.closedBall x_exact ρ,
      ‖F x_exact - F u - F' u (x_exact - u)‖ ≤ η * ‖F x_exact - F u‖) :
    let u := nonlinLandweberIter F F' x₀ ω yδ; let c := ω * (1 - 2 * η - 2 * (1 + η) / τ)
    (0 < c ∧ ∀ x ∈ Metric.closedBall x_exact ρ, τ * δ ≤ ‖yδ - F x‖ →
      ‖nonlinLandweberStep F F' ω yδ x - x_exact‖ ^ 2 ≤ ‖x - x_exact‖ ^ 2 - c * ‖yδ - F x‖ ^ 2) ∧
    (∃ k_star : ℕ, ‖yδ - F (u k_star)‖ ≤ τ * δ ∧ (∀ j < k_star, τ * δ < ‖yδ - F (u j)‖) ∧
      ‖u k_star - x_exact‖ ^ 2 + c * ∑ j ∈ Finset.range k_star, ‖yδ - F (u j)‖ ^ 2 ≤
        ‖x₀ - x_exact‖ ^ 2) ∧
    (∀ x ∈ Metric.closedBall x_exact ρ, ∀ {α θ : ℝ}, 0 < α → η < θ →
      (1 + η) / (θ - η) ≤ τ → τ * δ ≤ ‖yδ - F x‖ →
      θ * ‖yδ - F x‖ ≤ ‖F x + F' x (irgnStep F F' x₀ yδ x α - x) - yδ‖ →
      ‖F (irgnStep F F' x₀ yδ x α) - F x - F' x (irgnStep F F' x₀ yδ x α - x)‖ ≤
        η * ‖F (irgnStep F F' x₀ yδ x α) - F x‖ →
      (1 - η) * ‖yδ - F (irgnStep F F' x₀ yδ x α)‖ ≤
        ‖F x + F' x (irgnStep F F' x₀ yδ x α - x) - yδ‖ + η * ‖yδ - F x‖ ∧
      ‖irgnStep F F' x₀ yδ x α - x_exact‖ ≤ ‖x₀ - x_exact‖) := by
  intro u c
  obtain ⟨k_star, hk1, hk2, hk3, _⟩ := nonlinLandweberIter_discrepancy_finiteTermination
    F F' x₀ x_exact yδ hω hη₀ hη hτ hδ hyδ hx₀ hM hcone
  refine ⟨⟨landweber_cone_coeff_pos hω hη₀ hη hτ, fun x hx hdisc ↦
      (nonlinLandweberStep_mono_of_tangentialCone F F' x x_exact yδ hω (hM x hx) hη₀ hη hτ hyδ
        (hcone x hx) hdisc).2⟩,
    ⟨k_star, hk1, hk2, hk3⟩, fun x hx α θ hα hηθ hτ_irgn hdisc hlin hcone_step ↦ ⟨
      irgnStep_residual_le_of_tangentialCone F F' x₀ yδ x hη₀ hcone_step,
      (irgnStep_discrepancy_error_le_of_tangentialCone F F' x₀ x x_exact yδ hα hη₀ hηθ hτ_irgn
        hyδ (hcone x hx) hdisc hlin).2⟩⟩
end TangentialConeDiscrepancy

/-! ## Scalar Quadratic Model -/

section ConcreteWitnesses
/-- Scalar quadratic forward map `F(x) = x + c * x ^ 2`. -/
def quadScalarMap (c x : ℝ) : ℝ := x + c * x ^ 2

/-- Definitional unfolding of `quadScalarMap`. -/
theorem quadScalarMap_def (c x : ℝ) : quadScalarMap c x = x + c * x ^ 2 := by rfl

/-- Pointwise evaluation of `quadScalarMap`. -/
@[simp, grind =] theorem quadScalarMap_apply (c x : ℝ) :
    quadScalarMap c x = x + c * x ^ 2 := by rfl

/-- Fréchet derivative of `quadScalarMap c` at `x`. -/
theorem quadScalarMap_hasFDerivAt (c x : ℝ) :
    HasFDerivAt (quadScalarMap c) ((1 + 2 * c * x) • ContinuousLinearMap.id ℝ ℝ) x := by
  have hd : HasDerivAt (quadScalarMap c) (1 + (0 * x ^ 2 + c * ((2 : ℕ) * x ^ (2 - 1)))) x :=
    (hasDerivAt_id' x).fun_add ((hasDerivAt_const x c).fun_mul (hasDerivAt_pow 2 x))
  have hd' : HasDerivAt (quadScalarMap c) (1 + 2 * c * x) x :=
    hd.congr_deriv (by norm_num; ring)
  exact hd'.hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun y ↦ by simp [smul_eq_mul, mul_comm])

/-- Tangential cone condition for `quadScalarMap (1 / 32)` on `closedBall 0 2` with `η = 1 / 7`. -/
theorem quadScalarMap_tangentialCone {u v : ℝ}
    (hu : u ∈ Metric.closedBall (0 : ℝ) 2) (hv : v ∈ Metric.closedBall (0 : ℝ) 2) :
    ‖quadScalarMap (1 / 32) u - quadScalarMap (1 / 32) v -
      ((1 + 2 * (1 / 32) * v) • ContinuousLinearMap.id ℝ ℝ) (u - v)‖ ≤
      (1 / 7 : ℝ) * ‖quadScalarMap (1 / 32) u - quadScalarMap (1 / 32) v‖ := by
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hu hv
  rw [show quadScalarMap (1 / 32) u - quadScalarMap (1 / 32) v -
      ((1 + 2 * (1 / 32) * v) • ContinuousLinearMap.id ℝ ℝ) (u - v) = (1 / 32) * (u - v) ^ 2 by
        simp [quadScalarMap, smul_eq_mul]; ring,
    show quadScalarMap (1 / 32) u - quadScalarMap (1 / 32) v =
      (u - v) * (1 + (1 / 32) * (u + v)) by simp [quadScalarMap]; ring,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)]
  have hlow : (7 / 8 : ℝ) ≤ |1 + (1 / 32) * (u + v)| :=
    (by linarith [abs_le.mp hu, abs_le.mp hv] : (7 / 8 : ℝ) ≤ 1 + (1 / 32) * (u + v)).trans
      (le_abs_self _)
  have hupp : |u - v| ≤ 4 := by have := abs_sub u v; linarith
  nlinarith [abs_nonneg (u - v), mul_le_mul_of_nonneg_left hlow (abs_nonneg (u - v)),
    mul_le_mul_of_nonneg_left hupp (abs_nonneg (u - v))]

/-- **Witness 4 (IRGN and tangential cone on `quadScalarMap (1 / 32)`)**. -/
private theorem witness_irgn_and_tangentialCone_quadScalarMap {δ : ℝ} (hδ_pos : 0 < δ)
    {yδ : ℝ} (hyδ : ‖yδ - quadScalarMap (1 / 32) 0‖ ≤ δ) :
    let F := quadScalarMap (1 / 32)
    let F' : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ (1 + 2 * (1 / 32) * x) • ContinuousLinearMap.id ℝ ℝ
    (∃ k_star : ℕ, ‖irgnIter F F' (1 / 4) yδ (fun j ↦ (1 / 2) ^ j) k_star - 0‖ ≤
        ((1 + 1 / 4) / √(1 / 2)) * √1 * √δ) ∧
    (∃ k_land : ℕ, ‖yδ - F (nonlinLandweberIter F F' (1 / 4) (1 / 2) yδ k_land)‖ ≤ 4 * δ ∧
      ∀ j < k_land, 4 * δ < ‖yδ - F (nonlinLandweberIter F F' (1 / 4) (1 / 2) yδ j)‖) := by
  intro F F'
  have hLip : ∀ u ∈ Metric.closedBall (0 : ℝ) 2, ∀ v ∈ Metric.closedBall (0 : ℝ) 2,
      ‖F' u - F' v‖ ≤ (1 / 16 : ℝ) * ‖u - v‖ := fun u _ v _ ↦ by
    rw [show F' u - F' v = ((1 / 16 : ℝ) * (u - v)) • ContinuousLinearMap.id ℝ ℝ from
        ContinuousLinearMap.ext fun y ↦ by simp [F', smul_eq_mul]; ring,
      norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]; rfl
  have hr : ((1 / (1 : ℝ) + ‖(1 / 4 : ℝ)‖) / √(1 / 2 : ℝ)) * √(1 : ℝ) ≤ 2 := by
    rw [Real.norm_of_nonneg (by norm_num), Real.sqrt_one, mul_one]
    refine le_of_sq_le_sq ?_ zero_le_two; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  obtain ⟨k_star, hk_stop, hk_pre, _⟩ := exists_irgn_apriori_stop (α₀ := 1) (q := 1 / 2) (c₁ := 1)
    (δ := δ) (by norm_num) (by norm_num) one_pos hδ_pos
  have hk_irgn := bakushinskii_regularizedNewton_sourceRate F F' (1 / 4) 0 yδ (1 / 4)
    (α₀ := 1) (q := 1 / 2) (c₁ := 1) (c₂ := 1) (δ := δ) (L := 1 / 16) (r := 2)
    one_pos (by norm_num) (by norm_num) one_pos (by norm_num) hδ_pos.le
    (by simp [F', ContinuousLinearMap.adjoint_id])
    (by rw [Real.norm_of_nonneg (by norm_num)]; norm_num) (by norm_num)
    (by simp [F', ContinuousLinearMap.norm_id]; norm_num) hr
    (fun z _ ↦ quadScalarMap_hasFDerivAt (1 / 32) z) hLip hyδ
    (fun j hj ↦ (hk_pre j hj).le) (by simpa using hk_stop)
  have hM : ∀ u ∈ Metric.closedBall (0 : ℝ) 2, (1 / 2 : ℝ) * ‖F' u‖ ^ 2 ≤ 1 := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hu
    have hnorm : ‖F' u‖ ≤ 9 / 8 := by
      dsimp [F']; rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [abs_le.mp hu]
    nlinarith [norm_nonneg (F' u)]
  obtain ⟨_, ⟨k_land, hk1, hk2, _⟩, _⟩ := englscherzer_tangentialCone_discrepancy F F' (1 / 4) 0 yδ
    (ω := 1 / 2) (η := 1 / 7) (τ := 4) (δ := δ) (ρ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hδ_pos hyδ (by norm_num) hM
    fun u hu ↦ quadScalarMap_tangentialCone (Metric.mem_closedBall.mpr (by norm_num)) hu
  exact ⟨⟨k_star, by simpa using hk_irgn⟩, ⟨k_land, hk1, hk2⟩⟩
end ConcreteWitnesses
end
end
end PaperLib.NumericalAnalysis.BrezziFETIBayesInv
