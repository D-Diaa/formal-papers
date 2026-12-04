module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Probability.StochasticApproximation.VarianceReduction
public import PaperLib.Optimization.FirstOrder.StochasticGradientABC
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Holder

/-!
# Smooth Nonconvex Stationarity and the Polyak–Łojasiewicz Hierarchy

This module develops the core theory of smooth nonconvex first-order optimization in real Hilbert
spaces, working under standard Lean axioms.

## Main Results

- **Smooth descent and deterministic gradient descent**:
  `Optimization.Nonconvex.Core.smooth_descent_lemma`,
  `Optimization.Nonconvex.Core.gd_smoothNonconvex_avgGradSq_rate`,
  `Optimization.Nonconvex.Core.gd_smoothNonconvex_minGradSq_rate`, and
  `Optimization.Nonconvex.Core.gd_pl_linear_rate`.
- **Karimi–Nutini–Schmidt (2016) Polyak–Łojasiewicz hierarchy**:
  the predicates `SatisfiesPolyakLojasiewicz`, `SatisfiesEssentialStrongConvexity`,
  `SatisfiesWeakStrongConvexity`, `SatisfiesRestrictedSecant`, `SatisfiesErrorBound`, and
  `SatisfiesQuadraticGrowth`, together with the complete chain of implications
  `SC → ESC → WSC → RSI → EB ↔ PL` (up to smoothness constants) and the sharp Hilbert-space
  theorem `Optimization.Nonconvex.Core.pl_implies_quadraticGrowth_and_errorBound` proved
  elementarily via discrete gradient descent as the step size tends to `0⁺`.
- **Stochastic gradient descent in nonconvex and PL regimes**:
  `Optimization.Nonconvex.Core.sgd_smoothNonconvex_rate`,
  `Optimization.Nonconvex.Core.sgd_pl_lastIterate_rate`, and the combined headline theorem
  `Optimization.Nonconvex.Core.sgd_smoothNonconvex_and_pl_rates`.
- **Positive and negative witnesses**:
  `TauCeti.plNonconvexWitness` (`t ↦ t ^ 2 + 3 * sin t ^ 2`) satisfies `L = 8` smoothness,
  PL, QG, and EB with constant `1 / 32` while failing convexity, whereas `x ↦ x ^ 4` fails both
  PL and QG for every `μ > 0`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology

public section

namespace Optimization.Nonconvex.Core

/-! ## Section 1: Smooth Descent Lemma and Deterministic Gradient Descent -/

section GDIterDefs

variable {H : Type*} [Sub H] [SMul ℝ H]

/-- Constant-stepsize gradient descent iterates `x_{k+1} = x_k - η • g x_k`. -/
def gdIter (g : H → H) (η : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => gdIter g η x₀ k - η • g (gdIter g η x₀ k)

/-- Unapplied recursion characterization of `gdIter`. -/
theorem gdIter_def (g : H → H) (η : ℝ) (x₀ : H) (k : ℕ) :
    gdIter g η x₀ k =
      match k with
      | 0 => x₀
      | m + 1 => gdIter g η x₀ m - η • g (gdIter g η x₀ m) := by
  cases k <;> rfl

/-- Initial iterate of constant-stepsize gradient descent. -/
@[simp, grind =]
theorem gdIter_zero (g : H → H) (η : ℝ) (x₀ : H) : gdIter g η x₀ 0 = x₀ := by rfl

/-- One-step recursion of constant-stepsize gradient descent. -/
@[simp, grind =]
theorem gdIter_succ (g : H → H) (η : ℝ) (x₀ : H) (k : ℕ) :
    gdIter g η x₀ (k + 1) = gdIter g η x₀ k - η • g (gdIter g η x₀ k) := by rfl

/-- Constant-stepsize gradient descent coincides with function iteration. -/
theorem gdIter_eq_iterate (g : H → H) (η : ℝ) (x₀ : H) (k : ℕ) :
    gdIter g η x₀ k = (fun u ↦ u - η • g u)^[k] x₀ := by
  induction k with
  | zero => exact gdIter_zero g η x₀
  | succ k ih =>
    rw [gdIter_succ, ih, Function.iterate_succ_apply']

end GDIterDefs

section DeterministicGD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Smooth Descent Lemma**: for an `L`-smooth function `f` with gradient `g` on a real inner
product space, `f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2`. -/
theorem smooth_descent_lemma {L : ℝ} {f : H → ℝ} {g : H → H}
    (hf : TauCeti.HasLipschitzGrad L f g) (x y : H) :
    f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 :=
  hf.apply_le_add_inner_add_div_norm_sq x y

/-- One-step gradient descent decrease for an `L`-smooth function at step size `η`. -/
private theorem gd_one_step_descent {L η : ℝ} {f : H → ℝ} {g : H → H}
    (hf : TauCeti.HasLipschitzGrad L f g) (x : H) :
    f (x - η • g x) ≤ f x - η * (1 - L * η / 2) * ‖g x‖ ^ 2 := by
  have h := smooth_descent_lemma hf x (x - η • g x)
  have hsub : (x - η • g x) - x = -(η • g x) := by abel
  rw [hsub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs] at h
  linarith

/-- Average squared gradient norm `O(L (f x₀ - fStar) / T)` rate for smooth nonconvex gradient
descent at step size `η = 1 / L`. -/
theorem gd_smoothNonconvex_avgGradSq_rate {L fStar : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hf : TauCeti.HasLipschitzGrad L f g) (hlow : ∀ x : H, fStar ≤ f x)
    (x₀ : H) {T : ℕ} (hT : 0 < T) :
    (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ‖g (gdIter g (1 / L) x₀ k)‖ ^ 2 ≤
      2 * L * (f x₀ - fStar) / T := by
  have hstep : ∀ k : ℕ,
      1 / (2 * L) * ‖g (gdIter g (1 / L) x₀ k)‖ ^ 2 ≤
        f (gdIter g (1 / L) x₀ k) - f (gdIter g (1 / L) x₀ (k + 1)) := by
    intro k
    have hd := gd_one_step_descent (η := 1 / L) hf (gdIter g (1 / L) x₀ k)
    have hcoeff : (1 / L) * (1 - L * (1 / L) / 2) = 1 / (2 * L) := by
      field_simp [hL.ne']
      ring
    rw [← gdIter_succ, hcoeff] at hd
    linarith
  have hsum :
      1 / (2 * L) * ∑ k ∈ Finset.range T, ‖g (gdIter g (1 / L) x₀ k)‖ ^ 2 ≤
        f x₀ - f (gdIter g (1 / L) x₀ T) := by
    calc
      1 / (2 * L) * ∑ k ∈ Finset.range T, ‖g (gdIter g (1 / L) x₀ k)‖ ^ 2
          = ∑ k ∈ Finset.range T, 1 / (2 * L) * ‖g (gdIter g (1 / L) x₀ k)‖ ^ 2 := by
            rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range T,
            (f (gdIter g (1 / L) x₀ k) - f (gdIter g (1 / L) x₀ (k + 1))) :=
            Finset.sum_le_sum fun k _ ↦ hstep k
      _ = f (gdIter g (1 / L) x₀ 0) - f (gdIter g (1 / L) x₀ T) :=
            Finset.sum_range_sub' (fun k ↦ f (gdIter g (1 / L) x₀ k)) T
      _ = f x₀ - f (gdIter g (1 / L) x₀ T) := by rw [gdIter_zero]
  have hsum_le :
      ∑ k ∈ Finset.range T, ‖g (gdIter g (1 / L) x₀ k)‖ ^ 2 ≤ 2 * L * (f x₀ - fStar) := by
    have hlowT : fStar ≤ f (gdIter g (1 / L) x₀ T) := hlow _
    have h1 : 1 / (2 * L) * ∑ k ∈ Finset.range T, ‖g (gdIter g (1 / L) x₀ k)‖ ^ 2 ≤
        f x₀ - fStar := hsum.trans (by linarith)
    have h2L : 0 < 2 * L := by positivity
    calc
      ∑ k ∈ Finset.range T, ‖g (gdIter g (1 / L) x₀ k)‖ ^ 2
          = (2 * L) * (1 / (2 * L) * ∑ k ∈ Finset.range T, ‖g (gdIter g (1 / L) x₀ k)‖ ^ 2) := by
            field_simp [h2L.ne']
      _ ≤ (2 * L) * (f x₀ - fStar) :=
            mul_le_mul_of_nonneg_left h1 h2L.le
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  calc
    (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ‖g (gdIter g (1 / L) x₀ k)‖ ^ 2
        ≤ (T : ℝ)⁻¹ * (2 * L * (f x₀ - fStar)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hTpos.le)
    _ = 2 * L * (f x₀ - fStar) / T := by ring

/-- Minimum squared gradient norm `O(L (f x₀ - fStar) / T)` rate over the first `T` iterates of
smooth nonconvex gradient descent at step size `η = 1 / L`. -/
theorem gd_smoothNonconvex_minGradSq_rate {L fStar : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hf : TauCeti.HasLipschitzGrad L f g) (hlow : ∀ x : H, fStar ≤ f x)
    (x₀ : H) {T : ℕ} (hT : 0 < T) :
    (Finset.range T).inf' ⟨0, Finset.mem_range.mpr hT⟩
        (fun k ↦ ‖g (gdIter g (1 / L) x₀ k)‖ ^ 2) ≤
      2 * L * (f x₀ - fStar) / T := by
  set m := (Finset.range T).inf' ⟨0, Finset.mem_range.mpr hT⟩
    (fun k ↦ ‖g (gdIter g (1 / L) x₀ k)‖ ^ 2)
  have hle_sum :
      (T : ℝ) * m ≤ ∑ k ∈ Finset.range T, ‖g (gdIter g (1 / L) x₀ k)‖ ^ 2 := by
    calc
      (T : ℝ) * m = ∑ _k ∈ Finset.range T, m := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range T, ‖g (gdIter g (1 / L) x₀ k)‖ ^ 2 :=
        Finset.sum_le_sum fun k hk ↦ Finset.inf'_le _ hk
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hm_le_avg :
      m ≤ (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ‖g (gdIter g (1 / L) x₀ k)‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hle_sum (inv_nonneg.mpr hTpos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hTpos.ne', one_mul] at hmul
    exact hmul
  exact hm_le_avg.trans (gd_smoothNonconvex_avgGradSq_rate hL hf hlow x₀ hT)

/-- Existential form of the `O(L (f x₀ - fStar) / T)` smooth nonconvex gradient descent rate. -/
theorem gd_smoothNonconvex_exists_gradSq_rate {L fStar : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hf : TauCeti.HasLipschitzGrad L f g) (hlow : ∀ x : H, fStar ≤ f x)
    (x₀ : H) {T : ℕ} (hT : 0 < T) :
    ∃ k < T, ‖g (gdIter g (1 / L) x₀ k)‖ ^ 2 ≤ 2 * L * (f x₀ - fStar) / T := by
  obtain ⟨k, hk, heq⟩ :=
    Finset.exists_mem_eq_inf' ⟨0, Finset.mem_range.mpr hT⟩
      (fun k ↦ ‖g (gdIter g (1 / L) x₀ k)‖ ^ 2)
  refine ⟨k, Finset.mem_range.mp hk, ?_⟩
  rw [← heq]
  exact gd_smoothNonconvex_minGradSq_rate hL hf hlow x₀ hT

end DeterministicGD

/-! ## Section 2: Karimi–Nutini–Schmidt (2016) Polyak–Łojasiewicz Hierarchy -/

section GlobalMinSetDefs

/-- The set of global minimizers of `f : H → ℝ`. -/
def globalMinSet {H : Type*} (f : H → ℝ) : Set H :=
  {x | IsMinOn f Set.univ x}

/-- Defining equality for `globalMinSet`. -/
theorem globalMinSet_def {H : Type*} (f : H → ℝ) :
    globalMinSet f = {x | IsMinOn f Set.univ x} := by rfl

/-- Membership characterization for `globalMinSet`. -/
@[simp, grind =]
theorem mem_globalMinSet_iff {H : Type*} {f : H → ℝ} {x : H} :
    x ∈ globalMinSet f ↔ IsMinOn f Set.univ x := by rfl

/-- Any two global minimizers achieve the same objective value. -/
theorem eq_of_mem_globalMinSet {H : Type*} {f : H → ℝ} {x y : H}
    (hx : x ∈ globalMinSet f) (hy : y ∈ globalMinSet f) : f x = f y :=
  le_antisymm (hx (Set.mem_univ y)) (hy (Set.mem_univ x))

/-- The set of global minimizers of a continuous function is closed. -/
theorem isClosed_globalMinSet {H : Type*} [TopologicalSpace H] {f : H → ℝ}
    (hf : Continuous f) : IsClosed (globalMinSet f) := by
  have heq : globalMinSet f = ⋂ y : H, f ⁻¹' Set.Iic (f y) := by
    ext x
    simp [globalMinSet, IsMinOn, IsMinFilter]
  rw [heq]
  exact isClosed_iInter fun y ↦ isClosed_Iic.preimage hf

/-- In a finite-dimensional real normed space, the nonempty global minimizer set of a continuous
function is proximinal. -/
theorem exists_proj_globalMinSet_of_finiteDimensional {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → ℝ} (hf : Continuous f) (hne : (globalMinSet f).Nonempty) (x : H) :
    ∃ x_p ∈ globalMinSet f, ‖x - x_p‖ = Metric.infDist x (globalMinSet f) := by
  obtain ⟨x_p, hx_p, hdist⟩ := (isClosed_globalMinSet hf).exists_infDist_eq_dist hne x
  exact ⟨x_p, hx_p, by rw [← dist_eq_norm, hdist]⟩

/-- In a complete real Hilbert space, a nonempty convex global minimizer set of a continuous
function is proximinal. -/
theorem exists_proj_globalMinSet_of_convex {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} (hf : Continuous f) (hne : (globalMinSet f).Nonempty)
    (hconv : Convex ℝ (globalMinSet f)) (x : H) :
    ∃ x_p ∈ globalMinSet f, ‖x - x_p‖ = Metric.infDist x (globalMinSet f) := by
  have hcomp : IsComplete (globalMinSet f) := (isClosed_globalMinSet hf).isComplete
  obtain ⟨x_p, hx_p, hnorm⟩ := exists_norm_eq_iInf_of_complete_convex hne hcomp hconv x
  refine ⟨x_p, hx_p, le_antisymm ?_ ?_⟩
  · rw [hnorm]
    refine (Metric.le_infDist hne).mpr fun y hy ↦ ?_
    rw [dist_eq_norm]
    have hbdd : BddBelow (Set.range fun w : globalMinSet f ↦ ‖x - (w : H)‖) :=
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
    exact ciInf_le hbdd ⟨y, hy⟩
  · rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hx_p

end GlobalMinSetDefs

section NormedHierarchyPredicates

variable {H : Type*} [NormedAddCommGroup H]

/-- **Polyak–Łojasiewicz (PL) condition**: `0 < μ` and for all `x`, `fStar ≤ f x` and
`μ * (f x - fStar) ≤ (1 / 2) * ‖g x‖ ^ 2`. -/
def SatisfiesPolyakLojasiewicz (μ fStar : ℝ) (f : H → ℝ) (g : H → H) : Prop :=
  0 < μ ∧ ∀ x : H, fStar ≤ f x ∧ μ * (f x - fStar) ≤ (1 / 2 : ℝ) * ‖g x‖ ^ 2

/-- Defining equality for `SatisfiesPolyakLojasiewicz`. -/
theorem satisfiesPolyakLojasiewicz_def (μ fStar : ℝ) (f : H → ℝ) (g : H → H) :
    SatisfiesPolyakLojasiewicz μ fStar f g =
      (0 < μ ∧ ∀ x : H, fStar ≤ f x ∧ μ * (f x - fStar) ≤ (1 / 2 : ℝ) * ‖g x‖ ^ 2) := by rfl

/-- Characterization of `SatisfiesPolyakLojasiewicz`. -/
@[simp, grind =]
theorem satisfiesPolyakLojasiewicz_iff {μ fStar : ℝ} {f : H → ℝ} {g : H → H} :
    SatisfiesPolyakLojasiewicz μ fStar f g ↔
      0 < μ ∧ ∀ x : H, fStar ≤ f x ∧ μ * (f x - fStar) ≤ (1 / 2 : ℝ) * ‖g x‖ ^ 2 := by rfl

/-- Positivity of the PL constant. -/
theorem SatisfiesPolyakLojasiewicz.pos {μ fStar : ℝ} {f : H → ℝ} {g : H → H}
    (h : SatisfiesPolyakLojasiewicz μ fStar f g) : 0 < μ := h.1

/-- Global lower bound implied by PL. -/
theorem SatisfiesPolyakLojasiewicz.le_apply {μ fStar : ℝ} {f : H → ℝ} {g : H → H}
    (h : SatisfiesPolyakLojasiewicz μ fStar f g) (x : H) : fStar ≤ f x := (h.2 x).1

/-- Nonnegativity of the optimality gap under PL. -/
theorem SatisfiesPolyakLojasiewicz.sub_nonneg {μ fStar : ℝ} {f : H → ℝ} {g : H → H}
    (h : SatisfiesPolyakLojasiewicz μ fStar f g) (x : H) : 0 ≤ f x - fStar :=
  _root_.sub_nonneg.mpr (h.le_apply x)

/-- Gradient domination inequality under PL. -/
theorem SatisfiesPolyakLojasiewicz.mul_sub_le {μ fStar : ℝ} {f : H → ℝ} {g : H → H}
    (h : SatisfiesPolyakLojasiewicz μ fStar f g) (x : H) :
    μ * (f x - fStar) ≤ (1 / 2 : ℝ) * ‖g x‖ ^ 2 := (h.2 x).2

/-- Monotonicity of `SatisfiesPolyakLojasiewicz` in the constant `0 < μ' ≤ μ`. -/
theorem SatisfiesPolyakLojasiewicz.mono {μ μ' fStar : ℝ} {f : H → ℝ} {g : H → H}
    (h : SatisfiesPolyakLojasiewicz μ fStar f g) (hμ' : 0 < μ') (hle : μ' ≤ μ) :
    SatisfiesPolyakLojasiewicz μ' fStar f g :=
  ⟨hμ', fun x ↦ ⟨h.le_apply x,
    (mul_le_mul_of_nonneg_right hle (h.sub_nonneg x)).trans (h.mul_sub_le x)⟩⟩

/-- Equivalence between `SatisfiesPolyakLojasiewicz` and `TauCeti.IsPolyakLojasiewicz`. -/
theorem satisfiesPolyakLojasiewicz_iff_tauCeti {μ fStar : ℝ} {f : H → ℝ} {g : H → H} :
    SatisfiesPolyakLojasiewicz μ fStar f g ↔ TauCeti.IsPolyakLojasiewicz μ fStar f g := by
  simp only [satisfiesPolyakLojasiewicz_iff, TauCeti.isPolyakLojasiewicz_iff]
  constructor <;> rintro ⟨hμ, h⟩ <;> refine ⟨hμ, fun x ↦ ⟨(h x).1, by linarith [(h x).2]⟩⟩

/-- **Error Bound (EB) condition**: `globalMinSet f` is nonempty and
`μ * Metric.infDist x (globalMinSet f) ≤ ‖g x‖` for all `x`. -/
def SatisfiesErrorBound (μ : ℝ) (f : H → ℝ) (g : H → H) : Prop :=
  0 < μ ∧ (globalMinSet f).Nonempty ∧ ∀ x : H, μ * Metric.infDist x (globalMinSet f) ≤ ‖g x‖

/-- Defining equality for `SatisfiesErrorBound`. -/
theorem satisfiesErrorBound_def (μ : ℝ) (f : H → ℝ) (g : H → H) :
    SatisfiesErrorBound μ f g =
      (0 < μ ∧ (globalMinSet f).Nonempty ∧
        ∀ x : H, μ * Metric.infDist x (globalMinSet f) ≤ ‖g x‖) := by rfl

/-- Characterization of `SatisfiesErrorBound`. -/
@[simp, grind =]
theorem satisfiesErrorBound_iff {μ : ℝ} {f : H → ℝ} {g : H → H} :
    SatisfiesErrorBound μ f g ↔
      0 < μ ∧ (globalMinSet f).Nonempty ∧
        ∀ x : H, μ * Metric.infDist x (globalMinSet f) ≤ ‖g x‖ := by rfl

/-- Positivity of the EB constant. -/
theorem SatisfiesErrorBound.pos {μ : ℝ} {f : H → ℝ} {g : H → H}
    (h : SatisfiesErrorBound μ f g) : 0 < μ := h.1

/-- Nonemptiness of the global minimizer set implied by EB. -/
theorem SatisfiesErrorBound.nonempty_globalMinSet {μ : ℝ} {f : H → ℝ} {g : H → H}
    (h : SatisfiesErrorBound μ f g) : (globalMinSet f).Nonempty := h.2.1

/-- Monotonicity of `SatisfiesErrorBound` in `0 < μ' ≤ μ`. -/
theorem SatisfiesErrorBound.mono {μ μ' : ℝ} {f : H → ℝ} {g : H → H}
    (h : SatisfiesErrorBound μ f g) (hμ' : 0 < μ') (hle : μ' ≤ μ) :
    SatisfiesErrorBound μ' f g :=
  ⟨hμ', h.2.1, fun x ↦
    (mul_le_mul_of_nonneg_right hle Metric.infDist_nonneg).trans (h.2.2 x)⟩

/-- **Quadratic Growth (QG) condition**: `globalMinSet f` is nonempty, `fStar ≤ f x`, and
`μ / 2 * Metric.infDist x (globalMinSet f) ^ 2 ≤ f x - fStar` for all `x`. -/
def SatisfiesQuadraticGrowth (μ fStar : ℝ) (f : H → ℝ) : Prop :=
  0 < μ ∧ (globalMinSet f).Nonempty ∧
    ∀ x : H, fStar ≤ f x ∧ μ / 2 * Metric.infDist x (globalMinSet f) ^ 2 ≤ f x - fStar

/-- Defining equality for `SatisfiesQuadraticGrowth`. -/
theorem satisfiesQuadraticGrowth_def (μ fStar : ℝ) (f : H → ℝ) :
    SatisfiesQuadraticGrowth μ fStar f =
      (0 < μ ∧ (globalMinSet f).Nonempty ∧ ∀ x : H,
        fStar ≤ f x ∧ μ / 2 * Metric.infDist x (globalMinSet f) ^ 2 ≤ f x - fStar) := by rfl

/-- Characterization of `SatisfiesQuadraticGrowth`. -/
@[simp, grind =]
theorem satisfiesQuadraticGrowth_iff {μ fStar : ℝ} {f : H → ℝ} :
    SatisfiesQuadraticGrowth μ fStar f ↔
      0 < μ ∧ (globalMinSet f).Nonempty ∧ ∀ x : H,
        fStar ≤ f x ∧ μ / 2 * Metric.infDist x (globalMinSet f) ^ 2 ≤ f x - fStar := by rfl

/-- Positivity of the QG constant. -/
theorem SatisfiesQuadraticGrowth.pos {μ fStar : ℝ} {f : H → ℝ}
    (h : SatisfiesQuadraticGrowth μ fStar f) : 0 < μ := h.1

/-- Nonemptiness of the global minimizer set implied by QG. -/
theorem SatisfiesQuadraticGrowth.nonempty_globalMinSet {μ fStar : ℝ} {f : H → ℝ}
    (h : SatisfiesQuadraticGrowth μ fStar f) : (globalMinSet f).Nonempty := h.2.1

/-- Global lower bound implied by QG. -/
theorem SatisfiesQuadraticGrowth.le_apply {μ fStar : ℝ} {f : H → ℝ}
    (h : SatisfiesQuadraticGrowth μ fStar f) (x : H) : fStar ≤ f x := (h.2.2 x).1

/-- Monotonicity of `SatisfiesQuadraticGrowth` in `0 < μ' ≤ μ`. -/
theorem SatisfiesQuadraticGrowth.mono {μ μ' fStar : ℝ} {f : H → ℝ}
    (h : SatisfiesQuadraticGrowth μ fStar f) (hμ' : 0 < μ') (hle : μ' ≤ μ) :
    SatisfiesQuadraticGrowth μ' fStar f :=
  ⟨hμ', h.2.1, fun x ↦ ⟨(h.2.2 x).1, by
    have h0 := (h.2.2 x).2
    have hsq : 0 ≤ Metric.infDist x (globalMinSet f) ^ 2 := sq_nonneg _
    nlinarith⟩⟩

end NormedHierarchyPredicates

section InnerProductHierarchy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Essential Strong Convexity (ESC)**: strong convexity inequality for pairs sharing a metric
projection onto `globalMinSet f`. -/
def SatisfiesEssentialStrongConvexity (μ : ℝ) (f : H → ℝ) (g : H → H) : Prop :=
  0 < μ ∧ ∀ x y x_p : H, x_p ∈ globalMinSet f →
    ‖x - x_p‖ = Metric.infDist x (globalMinSet f) →
    ‖y - x_p‖ = Metric.infDist y (globalMinSet f) →
    f x + ⟪g x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y

/-- Defining equality for `SatisfiesEssentialStrongConvexity`. -/
theorem satisfiesEssentialStrongConvexity_def (μ : ℝ) (f : H → ℝ) (g : H → H) :
    SatisfiesEssentialStrongConvexity μ f g =
      (0 < μ ∧ ∀ x y x_p : H, x_p ∈ globalMinSet f →
        ‖x - x_p‖ = Metric.infDist x (globalMinSet f) →
        ‖y - x_p‖ = Metric.infDist y (globalMinSet f) →
        f x + ⟪g x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y) := by rfl

/-- Characterization of `SatisfiesEssentialStrongConvexity`. -/
@[simp, grind =]
theorem satisfiesEssentialStrongConvexity_iff {μ : ℝ} {f : H → ℝ} {g : H → H} :
    SatisfiesEssentialStrongConvexity μ f g ↔
      0 < μ ∧ ∀ x y x_p : H, x_p ∈ globalMinSet f →
        ‖x - x_p‖ = Metric.infDist x (globalMinSet f) →
        ‖y - x_p‖ = Metric.infDist y (globalMinSet f) →
        f x + ⟪g x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by rfl

/-- Positivity of the ESC constant. -/
theorem SatisfiesEssentialStrongConvexity.pos {μ : ℝ} {f : H → ℝ} {g : H → H}
    (h : SatisfiesEssentialStrongConvexity μ f g) : 0 < μ := h.1

/-- Monotonicity of `SatisfiesEssentialStrongConvexity` in `0 < μ' ≤ μ`. -/
theorem SatisfiesEssentialStrongConvexity.mono {μ μ' : ℝ} {f : H → ℝ} {g : H → H}
    (h : SatisfiesEssentialStrongConvexity μ f g) (hμ' : 0 < μ') (hle : μ' ≤ μ) :
    SatisfiesEssentialStrongConvexity μ' f g :=
  ⟨hμ', fun x y x_p hxp hx hy ↦ by
    have h0 := h.2 x y x_p hxp hx hy
    have hsq : 0 ≤ ‖y - x‖ ^ 2 := sq_nonneg _
    nlinarith⟩

/-- **Weak Strong Convexity (WSC)**: strong convexity inequality between `x` and a metric
projection `x_p` of `x` onto `globalMinSet f`. -/
def SatisfiesWeakStrongConvexity (μ : ℝ) (f : H → ℝ) (g : H → H) : Prop :=
  0 < μ ∧ ∀ x x_p : H, x_p ∈ globalMinSet f →
    ‖x - x_p‖ = Metric.infDist x (globalMinSet f) →
    f x + ⟪g x, x_p - x⟫ + μ / 2 * ‖x_p - x‖ ^ 2 ≤ f x_p

/-- Defining equality for `SatisfiesWeakStrongConvexity`. -/
theorem satisfiesWeakStrongConvexity_def (μ : ℝ) (f : H → ℝ) (g : H → H) :
    SatisfiesWeakStrongConvexity μ f g =
      (0 < μ ∧ ∀ x x_p : H, x_p ∈ globalMinSet f →
        ‖x - x_p‖ = Metric.infDist x (globalMinSet f) →
        f x + ⟪g x, x_p - x⟫ + μ / 2 * ‖x_p - x‖ ^ 2 ≤ f x_p) := by rfl

/-- Characterization of `SatisfiesWeakStrongConvexity`. -/
@[simp, grind =]
theorem satisfiesWeakStrongConvexity_iff {μ : ℝ} {f : H → ℝ} {g : H → H} :
    SatisfiesWeakStrongConvexity μ f g ↔
      0 < μ ∧ ∀ x x_p : H, x_p ∈ globalMinSet f →
        ‖x - x_p‖ = Metric.infDist x (globalMinSet f) →
        f x + ⟪g x, x_p - x⟫ + μ / 2 * ‖x_p - x‖ ^ 2 ≤ f x_p := by rfl

/-- Positivity of the WSC constant. -/
theorem SatisfiesWeakStrongConvexity.pos {μ : ℝ} {f : H → ℝ} {g : H → H}
    (h : SatisfiesWeakStrongConvexity μ f g) : 0 < μ := h.1

/-- Monotonicity of `SatisfiesWeakStrongConvexity` in `0 < μ' ≤ μ`. -/
theorem SatisfiesWeakStrongConvexity.mono {μ μ' : ℝ} {f : H → ℝ} {g : H → H}
    (h : SatisfiesWeakStrongConvexity μ f g) (hμ' : 0 < μ') (hle : μ' ≤ μ) :
    SatisfiesWeakStrongConvexity μ' f g :=
  ⟨hμ', fun x x_p hxp hx ↦ by
    have h0 := h.2 x x_p hxp hx
    have hsq : 0 ≤ ‖x_p - x‖ ^ 2 := sq_nonneg _
    nlinarith⟩

/-- **Restricted Secant Inequality (RSI)**: `μ * ‖x - x_p‖ ^ 2 ≤ ⟪g x, x - x_p⟫` for any metric
projection `x_p` of `x` onto `globalMinSet f`. -/
def SatisfiesRestrictedSecant (μ : ℝ) (f : H → ℝ) (g : H → H) : Prop :=
  0 < μ ∧ ∀ x x_p : H, x_p ∈ globalMinSet f →
    ‖x - x_p‖ = Metric.infDist x (globalMinSet f) →
    μ * ‖x - x_p‖ ^ 2 ≤ ⟪g x, x - x_p⟫

/-- Defining equality for `SatisfiesRestrictedSecant`. -/
theorem satisfiesRestrictedSecant_def (μ : ℝ) (f : H → ℝ) (g : H → H) :
    SatisfiesRestrictedSecant μ f g =
      (0 < μ ∧ ∀ x x_p : H, x_p ∈ globalMinSet f →
        ‖x - x_p‖ = Metric.infDist x (globalMinSet f) →
        μ * ‖x - x_p‖ ^ 2 ≤ ⟪g x, x - x_p⟫) := by rfl

/-- Characterization of `SatisfiesRestrictedSecant`. -/
@[simp, grind =]
theorem satisfiesRestrictedSecant_iff {μ : ℝ} {f : H → ℝ} {g : H → H} :
    SatisfiesRestrictedSecant μ f g ↔
      0 < μ ∧ ∀ x x_p : H, x_p ∈ globalMinSet f →
        ‖x - x_p‖ = Metric.infDist x (globalMinSet f) →
        μ * ‖x - x_p‖ ^ 2 ≤ ⟪g x, x - x_p⟫ := by rfl

/-- Positivity of the RSI constant. -/
theorem SatisfiesRestrictedSecant.pos {μ : ℝ} {f : H → ℝ} {g : H → H}
    (h : SatisfiesRestrictedSecant μ f g) : 0 < μ := h.1

/-- Monotonicity of `SatisfiesRestrictedSecant` in `0 < μ' ≤ μ`. -/
theorem SatisfiesRestrictedSecant.mono {μ μ' : ℝ} {f : H → ℝ} {g : H → H}
    (h : SatisfiesRestrictedSecant μ f g) (hμ' : 0 < μ') (hle : μ' ≤ μ) :
    SatisfiesRestrictedSecant μ' f g :=
  ⟨hμ', fun x x_p hxp hx ↦
    (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans (h.2 x x_p hxp hx)⟩

/-- **SC → ESC**: differentiable `μ`-strong convexity implies essential strong convexity with the
same constant `μ`. -/
theorem strongConvex_implies_essentialStrongConvex {μ : ℝ} {f : H → ℝ} {g : H → H}
    (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ f)
    (hd : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x) :
    SatisfiesEssentialStrongConvexity μ f g :=
  ⟨hμ, fun x y _ _ _ _ ↦ hconv.add_inner_add_half_le_of_hasFDerivAt (hd x) y⟩

/-- **ESC → WSC**: essential strong convexity implies weak strong convexity with the same
constant `μ`. -/
theorem essentialStrongConvex_implies_weakStrongConvex {μ : ℝ} {f : H → ℝ} {g : H → H}
    (hesc : SatisfiesEssentialStrongConvexity μ f g) :
    SatisfiesWeakStrongConvexity μ f g :=
  ⟨hesc.pos, fun x x_p hxp hx ↦ by
    have hxp_dist : ‖x_p - x_p‖ = Metric.infDist x_p (globalMinSet f) := by
      rw [sub_self, norm_zero, Metric.infDist_zero_of_mem hxp]
    exact hesc.2 x x_p x_p hxp hx hxp_dist⟩

/-- **WSC → RSI**: weak strong convexity with constant `μ` implies the restricted secant
inequality with constant `μ / 2`. -/
theorem weakStrongConvex_implies_restrictedSecant {μ : ℝ} {f : H → ℝ} {g : H → H}
    (hwsc : SatisfiesWeakStrongConvexity μ f g) :
    SatisfiesRestrictedSecant (μ / 2) f g := by
  refine ⟨by linarith [hwsc.pos], fun x x_p hxp hx ↦ ?_⟩
  have h1 := hwsc.2 x x_p hxp hx
  have hmin : f x_p ≤ f x := hxp (Set.mem_univ x)
  have hinner : ⟪g x, x_p - x⟫ = -⟪g x, x - x_p⟫ := by
    rw [← inner_neg_right, neg_sub]
  rw [hinner, norm_sub_rev] at h1
  linarith

/-- **RSI → EB**: on a space where `globalMinSet f` is proximinal, the restricted secant
inequality implies the error bound with the same constant `μ`. -/
theorem restrictedSecant_implies_errorBound {μ : ℝ} {f : H → ℝ} {g : H → H}
    (hproj : ∀ x : H, ∃ x_p ∈ globalMinSet f, ‖x - x_p‖ = Metric.infDist x (globalMinSet f))
    (hrsi : SatisfiesRestrictedSecant μ f g) :
    SatisfiesErrorBound μ f g := by
  have hne : (globalMinSet f).Nonempty := by obtain ⟨x_p, hxp, _⟩ := hproj 0; exact ⟨x_p, hxp⟩
  refine ⟨hrsi.pos, hne, fun x ↦ ?_⟩
  obtain ⟨x_p, hxp, hdist⟩ := hproj x
  rw [← hdist]
  rcases eq_or_lt_of_le (norm_nonneg (x - x_p)) with hzero | hpos
  · rw [← hzero, mul_zero]
    exact norm_nonneg _
  · have h1 := hrsi.2 x x_p hxp hdist
    have hcs : ⟪g x, x - x_p⟫ ≤ ‖g x‖ * ‖x - x_p‖ := real_inner_le_norm (g x) (x - x_p)
    have hmul : (μ * ‖x - x_p‖) * ‖x - x_p‖ ≤ ‖g x‖ * ‖x - x_p‖ := by
      have : (μ * ‖x - x_p‖) * ‖x - x_p‖ = μ * ‖x - x_p‖ ^ 2 := by ring
      linarith
    exact le_of_mul_le_mul_right hmul hpos

/-- **EB → PL**: for an `L`-smooth function attaining its global minimum `fStar`, the `μ`-error
bound implies the Polyak–Łojasiewicz inequality with constant `μ ^ 2 / (2 * L)` (without
requiring proximinality). -/
theorem errorBound_implies_pl {L μ fStar : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hf : TauCeti.HasLipschitzGrad L f g)
    (hminVal : ∀ x_p ∈ globalMinSet f, f x_p = fStar)
    (heb : SatisfiesErrorBound μ f g) :
    SatisfiesPolyakLojasiewicz (μ ^ 2 / (2 * L)) fStar f g := by
  have hne : (globalMinSet f).Nonempty := heb.nonempty_globalMinSet
  have hlow : ∀ x : H, fStar ≤ f x := by
    obtain ⟨x_0, hx_0⟩ := hne
    intro x
    rw [← hminVal x_0 hx_0]
    exact hx_0 (Set.mem_univ x)
  refine ⟨by have := heb.pos; positivity, fun x ↦ ⟨hlow x, ?_⟩⟩
  have hgap : 0 ≤ f x - fStar := sub_nonneg.mpr (hlow x)
  have hsqrt_le : Real.sqrt (2 * (f x - fStar) / L) ≤ Metric.infDist x (globalMinSet f) := by
    refine (Metric.le_infDist hne).mpr fun x_p hxp ↦ ?_
    have hquad := hf.sub_le_half_mul_norm_sub_sq_of_isMin hxp x
    rw [hminVal x_p hxp, ← dist_eq_norm] at hquad
    have hdiv : 2 * (f x - fStar) / L ≤ dist x x_p ^ 2 := by
      rw [div_le_iff₀ hL]
      linarith
    calc
      Real.sqrt (2 * (f x - fStar) / L) ≤ Real.sqrt (dist x x_p ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = dist x x_p := Real.sqrt_sq dist_nonneg
  have hquad_inf : f x - fStar ≤ L / 2 * Metric.infDist x (globalMinSet f) ^ 2 := by
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hsqrt_le
    rw [Real.mul_self_sqrt (by positivity), ← sq] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ L / 2)
    have hsimp : L / 2 * (2 * (f x - fStar) / L) = f x - fStar := by
      field_simp [hL.ne']
    linarith
  have heb_sq : μ ^ 2 * Metric.infDist x (globalMinSet f) ^ 2 ≤ ‖g x‖ ^ 2 := by
    have hmul := mul_self_le_mul_self
      (mul_nonneg heb.pos.le Metric.infDist_nonneg) (heb.2.2 x)
    nlinarith
  have hcoeff : μ ^ 2 / (2 * L) * (L / 2) = (1 / 4 : ℝ) * μ ^ 2 := by
    field_simp [hL.ne']
    ring
  have h1 : μ ^ 2 / (2 * L) * (f x - fStar) ≤
      μ ^ 2 / (2 * L) * (L / 2 * Metric.infDist x (globalMinSet f) ^ 2) :=
    mul_le_mul_of_nonneg_left hquad_inf (by have := heb.pos; positivity)
  have h2 : μ ^ 2 / (2 * L) * (L / 2 * Metric.infDist x (globalMinSet f) ^ 2) =
      (1 / 4 : ℝ) * (μ ^ 2 * Metric.infDist x (globalMinSet f) ^ 2) := by
    calc
      μ ^ 2 / (2 * L) * (L / 2 * Metric.infDist x (globalMinSet f) ^ 2)
          = (μ ^ 2 / (2 * L) * (L / 2)) * Metric.infDist x (globalMinSet f) ^ 2 := by ring
      _ = (1 / 4 : ℝ) * (μ ^ 2 * Metric.infDist x (globalMinSet f) ^ 2) := by rw [hcoeff]; ring
  nlinarith [sq_nonneg ‖g x‖]

/-- Telescoping sum over `Finset.Ico m n`. -/
private theorem sum_Ico_sub_succ {M : Type*} [AddCommGroup M] (u : ℕ → M) {m n : ℕ}
    (hmn : m ≤ n) :
    ∑ k ∈ Finset.Ico m n, (u (k + 1) - u k) = u n - u m := by
  induction hmn with
  | refl => simp
  | @step n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn, ih]
    abel

/-- If `f` is `L`-smooth, satisfies `μ`-PL, and is strictly above `fStar` at some point, then
`μ ≤ L`. -/
private theorem pl_le_smooth_of_gt {L μ fStar : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hf : TauCeti.HasLipschitzGrad L f g)
    (hpl : SatisfiesPolyakLojasiewicz μ fStar f g) {x : H} (hx : fStar < f x) :
    μ ≤ L := by
  have hd := gd_one_step_descent (η := 1 / L) hf x
  have hcoeff : (1 / L) * (1 - L * (1 / L) / 2) = 1 / (2 * L) := by
    field_simp [hL.ne']
    ring
  rw [hcoeff] at hd
  have hlow : fStar ≤ f (x - (1 / L) • g x) := hpl.le_apply _
  have hgrad_le : ‖g x‖ ^ 2 ≤ 2 * L * (f x - fStar) := by
    have h1 : 1 / (2 * L) * ‖g x‖ ^ 2 ≤ f x - fStar := by linarith
    have h2L : 0 < 2 * L := by positivity
    calc
      ‖g x‖ ^ 2 = (2 * L) * (1 / (2 * L) * ‖g x‖ ^ 2) := by field_simp [h2L.ne']
      _ ≤ (2 * L) * (f x - fStar) := mul_le_mul_of_nonneg_left h1 h2L.le
  have hplx := hpl.mul_sub_le x
  have hpos : 0 < f x - fStar := sub_pos.mpr hx
  nlinarith

/-- One-step discrete square-root potential inequality under smoothness and PL:
`(1 - L * η / 2) * √(μ / 2) * ‖x_{k+1} - x_k‖ ≤ √(f x_k - fStar) - √(f x_{k+1} - fStar)`. -/
private theorem pl_sqrt_step_bound {L μ fStar η : ℝ} {f : H → ℝ} {g : H → H}
    (hf : TauCeti.HasLipschitzGrad L f g)
    (hpl : SatisfiesPolyakLojasiewicz μ fStar f g)
    (hη_pos : 0 < η) (hη_lt : L * η < 2) (x : H) :
    (1 - L * η / 2) * Real.sqrt (μ / 2) * ‖(x - η • g x) - x‖ ≤
      Real.sqrt (f x - fStar) - Real.sqrt (f (x - η • g x) - fStar) := by
  set c := 1 - L * η / 2
  set a := f x - fStar
  set b := f (x - η • g x) - fStar
  have hc : 0 < c := by dsimp [c]; linarith
  have ha : 0 ≤ a := hpl.sub_nonneg x
  have hb : 0 ≤ b := hpl.sub_nonneg (x - η • g x)
  have hd : η * c * ‖g x‖ ^ 2 ≤ a - b := by
    have h := gd_one_step_descent (η := η) hf x
    dsimp [a, b, c]
    linarith
  have hnorm_step : ‖(x - η • g x) - x‖ = η * ‖g x‖ := by
    have hsub : (x - η • g x) - x = -(η • g x) := by abel
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
  rw [hnorm_step]
  rcases ha.eq_or_lt with ha0 | ha_pos
  · have hsq : η * c * ‖g x‖ ^ 2 ≤ 0 := by linarith
    have hsq0 : ‖g x‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq (mul_pos hη_pos hc)
    have hgn : ‖g x‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg ‖g x‖))
    have hb0 : b = 0 := by
      rw [← ha0, hgn] at hd
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_sub] at hd
      linarith
    rw [hgn, ← ha0, hb0, mul_zero, mul_zero, sub_self]
  · have hba : b ≤ a := by
      have : 0 ≤ η * c * ‖g x‖ ^ 2 := by positivity
      linarith
    have hsqrt_a_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
    have hsum_pos : 0 < Real.sqrt a + Real.sqrt b := by
      linarith [Real.sqrt_nonneg b]
    have hsum_le : Real.sqrt a + Real.sqrt b ≤ 2 * Real.sqrt a := by
      linarith [Real.sqrt_le_sqrt hba]
    have hprod_eq : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
      nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]
    have hpl_sqrt : 2 * Real.sqrt (μ / 2) * Real.sqrt a ≤ ‖g x‖ := by
      have hsq_lhs : (2 * Real.sqrt (μ / 2) * Real.sqrt a) ^ 2 = 2 * μ * a := by
        have hμ2 : 0 ≤ μ / 2 := by linarith [hpl.pos]
        calc
          (2 * Real.sqrt (μ / 2) * Real.sqrt a) ^ 2
              = 4 * (Real.sqrt (μ / 2) * Real.sqrt (μ / 2)) * (Real.sqrt a * Real.sqrt a) := by
                ring
          _ = 4 * (μ / 2) * a := by rw [Real.mul_self_sqrt hμ2, Real.mul_self_sqrt ha]
          _ = 2 * μ * a := by ring
      have hsq_le : (2 * Real.sqrt (μ / 2) * Real.sqrt a) ^ 2 ≤ ‖g x‖ ^ 2 := by
        rw [hsq_lhs]
        linarith [hpl.mul_sub_le x]
      exact le_of_sq_le_sq hsq_le (norm_nonneg _)
    have hmul_le :
        (c * Real.sqrt (μ / 2) * (η * ‖g x‖)) * (Real.sqrt a + Real.sqrt b) ≤
          (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by
      rw [hprod_eq]
      calc
        (c * Real.sqrt (μ / 2) * (η * ‖g x‖)) * (Real.sqrt a + Real.sqrt b)
            ≤ (c * Real.sqrt (μ / 2) * (η * ‖g x‖)) * (2 * Real.sqrt a) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = η * c * ‖g x‖ * (2 * Real.sqrt (μ / 2) * Real.sqrt a) := by ring
        _ ≤ η * c * ‖g x‖ * ‖g x‖ :=
              mul_le_mul_of_nonneg_left hpl_sqrt (by positivity)
        _ = η * c * ‖g x‖ ^ 2 := by ring
        _ ≤ a - b := hd
    exact le_of_mul_le_mul_right hmul_le hsum_pos

/-- Pointwise convergence of discrete GD under smoothness and PL for `0 < η < 1 / L`, yielding
a global minimizer `x_∞` with `(1 - L * η / 2) * √(μ / 2) * ‖x_∞ - x₀‖ ≤ √(f x₀ - fStar)`. -/
private theorem pl_gd_exists_min_and_dist_bound [CompleteSpace H]
    {L μ fStar η : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hf : TauCeti.HasLipschitzGrad L f g)
    (hpl : SatisfiesPolyakLojasiewicz μ fStar f g)
    (hμL : μ ≤ L) (hη_pos : 0 < η) (hη_lt : η < 1 / L) (x₀ : H) :
    ∃ x_inf ∈ globalMinSet f,
      (1 - L * η / 2) * Real.sqrt (μ / 2) * ‖x_inf - x₀‖ ≤ Real.sqrt (f x₀ - fStar) := by
  set x : ℕ → H := gdIter g η x₀
  set Δ : ℕ → ℝ := fun k ↦ f (x k) - fStar
  set c : ℝ := 1 - L * η / 2
  set α : ℝ := c * Real.sqrt (μ / 2)
  have hLη_lt1 : L * η < 1 := (lt_div_iff₀' hL).mp hη_lt
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hα_pos : 0 < α := mul_pos hc_pos (Real.sqrt_pos.mpr (by linarith [hpl.pos]))
  have hΔ_nonneg : ∀ k, 0 ≤ Δ k := fun k ↦ hpl.sub_nonneg (x k)
  have hstep_sqrt : ∀ k, α * ‖x (k + 1) - x k‖ ≤ Real.sqrt (Δ k) - Real.sqrt (Δ (k + 1)) := by
    intro k
    simpa [x, Δ, c, α, gdIter_succ] using
      pl_sqrt_step_bound hf hpl hη_pos (by linarith) (x k)
  have hΔ_anti : Antitone Δ := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hd := gd_one_step_descent (η := η) hf (x k)
    have hnonneg : 0 ≤ η * (1 - L * η / 2) * ‖g (x k)‖ ^ 2 := by positivity
    dsimp [Δ]
    have hxsucc : x (k + 1) = x k - η • g (x k) := gdIter_succ g η x₀ k
    rw [hxsucc]
    linarith
  have hIco_bound : ∀ m n, m ≤ n → α * ‖x n - x m‖ ≤ Real.sqrt (Δ m) - Real.sqrt (Δ n) := by
    intro m n hmn
    have hnorm_le : ‖x n - x m‖ ≤ ∑ k ∈ Finset.Ico m n, ‖x (k + 1) - x k‖ := by
      have htelesc : x n - x m = ∑ k ∈ Finset.Ico m n, (x (k + 1) - x k) :=
        (sum_Ico_sub_succ x hmn).symm
      rw [htelesc]
      exact norm_sum_le _ _
    have htel_sqrt :
        ∑ k ∈ Finset.Ico m n, (Real.sqrt (Δ k) - Real.sqrt (Δ (k + 1))) =
          Real.sqrt (Δ m) - Real.sqrt (Δ n) := by
      have h1 := sum_Ico_sub_succ (fun k ↦ -Real.sqrt (Δ k)) hmn
      have h2 : ∀ k, -Real.sqrt (Δ (k + 1)) - -Real.sqrt (Δ k) =
          Real.sqrt (Δ k) - Real.sqrt (Δ (k + 1)) := fun k ↦ by ring
      simp_rw [h2] at h1
      linarith
    calc
      α * ‖x n - x m‖ ≤ α * ∑ k ∈ Finset.Ico m n, ‖x (k + 1) - x k‖ :=
        mul_le_mul_of_nonneg_left hnorm_le hα_pos.le
      _ = ∑ k ∈ Finset.Ico m n, α * ‖x (k + 1) - x k‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.Ico m n, (Real.sqrt (Δ k) - Real.sqrt (Δ (k + 1))) :=
        Finset.sum_le_sum fun k _ ↦ hstep_sqrt k
      _ = Real.sqrt (Δ m) - Real.sqrt (Δ n) := htel_sqrt
  set q : ℝ := 1 - 2 * μ * η * c
  have hq_nonneg : 0 ≤ q := by
    dsimp [q, c]
    have h1 : 2 * μ * η * (1 - L * η / 2) ≤ 2 * L * η * (1 - L * η / 2) := by
      have : 0 ≤ η * (1 - L * η / 2) := by positivity
      nlinarith
    have h2 : 2 * L * η * (1 - L * η / 2) ≤ 1 := by
      nlinarith [sq_nonneg (1 - L * η)]
    linarith
  have hq_lt1 : q < 1 := by
    dsimp [q]
    have : 0 < 2 * μ * η * c := by have := hpl.pos; positivity
    linarith
  have hΔ_decay : ∀ k, Δ k ≤ q ^ k * Δ 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hd := gd_one_step_descent (η := η) hf (x k)
      have hplk := hpl.mul_sub_le (x k)
      have hstep : Δ (k + 1) ≤ q * Δ k := by
        have hxsucc : x (k + 1) = x k - η • g (x k) := gdIter_succ g η x₀ k
        have hmul : η * (1 - L * η / 2) * (2 * μ * (f (x k) - fStar)) ≤
            η * (1 - L * η / 2) * ‖g (x k)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hη_pos.le hc_pos.le)
        dsimp [Δ, q, c]
        rw [hxsucc]
        linarith
      calc
        Δ (k + 1) ≤ q * Δ k := hstep
        _ ≤ q * (q ^ k * Δ 0) := mul_le_mul_of_nonneg_left ih hq_nonneg
        _ = q ^ (k + 1) * Δ 0 := by ring
  have hΔ_tendsto : Tendsto Δ atTop (𝓝 0) := by
    refine squeeze_zero hΔ_nonneg hΔ_decay ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt1).mul_const (Δ 0)
  have hsqrt_tendsto : Tendsto (fun k ↦ Real.sqrt (Δ k) / α) atTop (𝓝 0) := by
    simpa [Real.sqrt_zero] using (hΔ_tendsto.sqrt).div_const α
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsqrt_tendsto) ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hbound : ∀ {i j}, N ≤ i → i ≤ j → dist (x i) (x j) < ε := by
      intro i j hi hij
      rw [dist_comm, dist_eq_norm]
      have h1 : α * ‖x j - x i‖ ≤ Real.sqrt (Δ i) := by
        linarith [hIco_bound i j hij, Real.sqrt_nonneg (Δ j)]
      have h2 : ‖x j - x i‖ ≤ Real.sqrt (Δ i) / α := (le_div_iff₀' hα_pos).mpr h1
      have h3 : Real.sqrt (Δ i) / α ≤ Real.sqrt (Δ N) / α :=
        div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hΔ_anti hi)) hα_pos.le
      have h4 : Real.sqrt (Δ N) / α < ε := by
        have hN0 := hN N le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN0
        exact hN0
      linarith
    rcases le_total m n with hmn | hnm
    · exact hbound hm hmn
    · rw [dist_comm]; exact hbound hn hnm
  obtain ⟨x_inf, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hfx_lim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f x_inf)) :=
    (hf.continuous.tendsto x_inf).comp hx_lim
  have hfx_lim' : Tendsto (fun k ↦ f (x k)) atTop (𝓝 fStar) := by
    simpa [Δ] using hΔ_tendsto.add_const fStar
  have hfx_eq : f x_inf = fStar := tendsto_nhds_unique hfx_lim hfx_lim'
  have hx_min : x_inf ∈ globalMinSet f := by
    intro y _
    rw [hfx_eq]
    exact hpl.le_apply y
  have hdist_lim : Tendsto (fun n ↦ α * ‖x n - x₀‖) atTop (𝓝 (α * ‖x_inf - x₀‖)) :=
    ((hx_lim.sub_const x₀).norm).const_mul α
  have hdist_le : α * ‖x_inf - x₀‖ ≤ Real.sqrt (Δ 0) :=
    le_of_tendsto hdist_lim (Eventually.of_forall fun n ↦ by
      have h0 := hIco_bound 0 n (Nat.zero_le n)
      have hx0 : x 0 = x₀ := gdIter_zero g η x₀
      rw [hx0] at h0
      linarith [Real.sqrt_nonneg (Δ n)])
  exact ⟨x_inf, hx_min, by simpa [Δ, x, α, c] using hdist_le⟩

/-- **Sharp `PL → QG ∧ EB` Theorem in Complete Hilbert Spaces** (Karimi–Nutini–Schmidt 2016):
Every `L`-smooth function satisfying `SatisfiesPolyakLojasiewicz μ fStar f g` attains its global
minimum `fStar`, satisfies quadratic growth with the **sharp** constant `μ`, and satisfies the
error bound with the **sharp** constant `μ`. Proved elementarily via discrete gradient descent
as the step size tends to `0⁺` (zero ODEs). -/
theorem pl_implies_quadraticGrowth_and_errorBound [CompleteSpace H]
    {L μ fStar : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hf : TauCeti.HasLipschitzGrad L f g)
    (hpl : SatisfiesPolyakLojasiewicz μ fStar f g) :
    (globalMinSet f).Nonempty ∧
      (∀ x ∈ globalMinSet f, f x = fStar) ∧
      SatisfiesQuadraticGrowth μ fStar f ∧
      SatisfiesErrorBound μ f g := by
  have hpoint : ∀ x₀ : H,
      (globalMinSet f).Nonempty ∧
        μ / 2 * Metric.infDist x₀ (globalMinSet f) ^ 2 ≤ f x₀ - fStar := by
    intro x₀
    rcases (hpl.le_apply x₀).eq_or_lt with heq | hlt
    · have hmem : x₀ ∈ globalMinSet f := fun y _ ↦ heq ▸ hpl.le_apply y
      refine ⟨⟨x₀, hmem⟩, ?_⟩
      rw [Metric.infDist_zero_of_mem hmem]
      simp [heq]
    · have hμL : μ ≤ L := pl_le_smooth_of_gt hL hf hpl hlt
      have hstep : ∀ n : ℕ,
          (globalMinSet f).Nonempty ∧
            (1 - 1 / (2 * ((n : ℝ) + 2))) * Real.sqrt (μ / 2) *
              Metric.infDist x₀ (globalMinSet f) ≤ Real.sqrt (f x₀ - fStar) := by
        intro n
        set η : ℝ := 1 / (L * ((n : ℝ) + 2))
        have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hη_pos : 0 < η := by dsimp [η]; positivity
        have hη_lt : η < 1 / L := by
          dsimp [η]
          rw [div_lt_div_iff₀ (by positivity) hL]
          nlinarith
        obtain ⟨x_inf, hx_inf, hbound⟩ :=
          pl_gd_exists_min_and_dist_bound hL hf hpl hμL hη_pos hη_lt x₀
        have hc_eq : 1 - L * η / 2 = 1 - 1 / (2 * ((n : ℝ) + 2)) := by
          dsimp [η]
          field_simp [hL.ne']
        have hinf_le : Metric.infDist x₀ (globalMinSet f) ≤ ‖x_inf - x₀‖ := by
          rw [← dist_eq_norm, dist_comm]
          exact Metric.infDist_le_dist_of_mem hx_inf
        have hcoeff_nonneg : 0 ≤ (1 - L * η / 2) * Real.sqrt (μ / 2) := by
          have : L * η < 1 := (lt_div_iff₀' hL).mp hη_lt
          exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
        refine ⟨⟨x_inf, hx_inf⟩, ?_⟩
        rw [← hc_eq]
        exact (mul_le_mul_of_nonneg_left hinf_le hcoeff_nonneg).trans hbound
      have hne : (globalMinSet f).Nonempty := (hstep 0).1
      have hlim_coeff :
          Tendsto (fun n : ℕ ↦ 1 - 1 / (2 * ((n : ℝ) + 2))) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ ↦ 1 / (2 * ((n : ℝ) + 2))) atTop (𝓝 0) := by
          have hgrow : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 2)) atTop atTop :=
            ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
              (by norm_num : (0 : ℝ) < 2))
          exact tendsto_const_nhds.div_atTop hgrow
        simpa using tendsto_const_nhds.sub hinv
      have hsqrt_le :
          Real.sqrt (μ / 2) * Metric.infDist x₀ (globalMinSet f) ≤ Real.sqrt (f x₀ - fStar) := by
        have hlim :
            Tendsto (fun n : ℕ ↦ (1 - 1 / (2 * ((n : ℝ) + 2))) *
              (Real.sqrt (μ / 2) * Metric.infDist x₀ (globalMinSet f))) atTop
              (𝓝 (1 * (Real.sqrt (μ / 2) * Metric.infDist x₀ (globalMinSet f)))) :=
          hlim_coeff.mul_const _
        rw [one_mul] at hlim
        exact le_of_tendsto hlim (Eventually.of_forall fun n ↦ by
          simpa only [mul_assoc] using (hstep n).2)
      refine ⟨hne, ?_⟩
      have hsq := mul_self_le_mul_self
        (mul_nonneg (Real.sqrt_nonneg _) Metric.infDist_nonneg) hsqrt_le
      have hμ2 : 0 ≤ μ / 2 := by linarith [hpl.pos]
      rw [Real.mul_self_sqrt (hpl.sub_nonneg x₀)] at hsq
      have hlhs :
          (Real.sqrt (μ / 2) * Metric.infDist x₀ (globalMinSet f)) *
            (Real.sqrt (μ / 2) * Metric.infDist x₀ (globalMinSet f)) =
          μ / 2 * Metric.infDist x₀ (globalMinSet f) ^ 2 := by
        calc
          (Real.sqrt (μ / 2) * Metric.infDist x₀ (globalMinSet f)) *
              (Real.sqrt (μ / 2) * Metric.infDist x₀ (globalMinSet f))
              = (Real.sqrt (μ / 2) * Real.sqrt (μ / 2)) *
                  Metric.infDist x₀ (globalMinSet f) ^ 2 := by ring
          _ = μ / 2 * Metric.infDist x₀ (globalMinSet f) ^ 2 := by rw [Real.mul_self_sqrt hμ2]
      linarith
  have hne : (globalMinSet f).Nonempty := (hpoint 0).1
  have hminVal : ∀ x ∈ globalMinSet f, f x = fStar := fun x hx ↦ by
    have hdesc := gd_one_step_descent (η := 1 / L) hf x
    have hge : f x ≤ f (x - (1 / L) • g x) := hx (Set.mem_univ _)
    have hcoeff : (1 / L) * (1 - L * (1 / L) / 2) = 1 / (2 * L) := by field_simp [hL.ne']; ring
    rw [hcoeff] at hdesc
    have hgn : ‖g x‖ ^ 2 = 0 :=
      le_antisymm (by nlinarith [show (0 : ℝ) < 1 / (2 * L) by positivity]) (sq_nonneg _)
    have hplx := hpl.mul_sub_le x
    rw [hgn, mul_zero] at hplx
    nlinarith [hpl.pos, hpl.le_apply x]
  have hqg : SatisfiesQuadraticGrowth μ fStar f :=
    ⟨hpl.pos, hne, fun x ↦ ⟨hpl.le_apply x, (hpoint x).2⟩⟩
  have heb : SatisfiesErrorBound μ f g := by
    refine ⟨hpl.pos, hne, fun x ↦ ?_⟩
    have hqg_x := (hqg.2.2 x).2
    have hpl_x := hpl.mul_sub_le x
    have hsq : (μ * Metric.infDist x (globalMinSet f)) ^ 2 ≤ ‖g x‖ ^ 2 := by
      have hμ0 : 0 ≤ μ := hpl.pos.le
      nlinarith
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  exact ⟨hne, hminVal, hqg, heb⟩

/-- **Bidirectional Equivalence `PL ↔ EB` up to constants**: for an `L`-smooth function attaining
a global minimum `xStar` on a complete Hilbert space, the Polyak–Łojasiewicz condition and the
error bound condition are equivalent up to constants depending on `L`. -/
theorem pl_iff_errorBound_up_to_constants [CompleteSpace H]
    {L : ℝ} {f : H → ℝ} {g : H → H} {xStar : H}
    (hL : 0 < L) (hf : TauCeti.HasLipschitzGrad L f g)
    (hmin : IsMinOn f Set.univ xStar) :
    (∃ μ : ℝ, SatisfiesPolyakLojasiewicz μ (f xStar) f g) ↔
      (∃ μ : ℝ, SatisfiesErrorBound μ f g) := by
  constructor
  · rintro ⟨μ, hpl⟩
    exact ⟨μ, (pl_implies_quadraticGrowth_and_errorBound hL hf hpl).2.2.2⟩
  · rintro ⟨μ, heb⟩
    refine ⟨μ ^ 2 / (2 * L), errorBound_implies_pl hL hf
      (fun x_p hxp ↦ eq_of_mem_globalMinSet hxp hmin) heb⟩

end InnerProductHierarchy

/-! ## Section 3: Linear GD under PL and Nonconvex / PL Stochastic Gradient Descent -/

section LinearGDAndSGD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Linear convergence `f (x_T) - fStar ≤ (1 - μ / L) ^ T * (f x₀ - fStar)` of constant-stepsize
gradient descent at `η = 1 / L` under `L`-smoothness and `μ`-PL. -/
theorem gd_pl_linear_rate {L μ fStar : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hf : TauCeti.HasLipschitzGrad L f g)
    (hpl : SatisfiesPolyakLojasiewicz μ fStar f g) (x₀ : H) (T : ℕ) :
    f (gdIter g (1 / L) x₀ T) - fStar ≤ (1 - μ / L) ^ T * (f x₀ - fStar) := by
  rw [gdIter_eq_iterate]
  exact (TauCeti.sub_le_one_sub_div_pow_mul_of_isPolyakLojasiewicz hL
    (fun x y ↦ smooth_descent_lemma hf x y)
    (satisfiesPolyakLojasiewicz_iff_tauCeti.mp hpl) x₀ T).2

end LinearGDAndSGD

section SGDRates

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- One-step expected descent inequality for filtration-adapted unbiased stochastic gradient
descent with bounded second-moment noise `σ ^ 2`. -/
private theorem sgd_one_step_expected_descent [IsProbabilityMeasure P]
    {L fStar η σ : ℝ} {f : H → ℝ} {gradf : H → H}
    {xNext xCur gCur : Ω → H} {k : ℕ}
    (hf : TauCeti.HasLipschitzGrad L f gradf)
    (hη_nonneg : 0 ≤ η) (hη_le : L * η ≤ 1)
    (hstep : ∀ ω, xNext ω = xCur ω - η • gCur ω)
    (hx_meas : StronglyMeasurable[ℱ k] xCur)
    (hgrad_L2 : MemLp (fun ω ↦ gradf (xCur ω)) 2 P)
    (hg_L2 : MemLp gCur 2 P)
    (hf_cur_int : Integrable (fun ω ↦ f (xCur ω) - fStar) P)
    (hf_next_int : Integrable (fun ω ↦ f (xNext ω) - fStar) P)
    (hunbiased : P[gCur | ℱ k] =ᵐ[P] fun ω ↦ gradf (xCur ω))
    (hvar : ∫ ω, ‖gCur ω - gradf (xCur ω)‖ ^ 2 ∂P ≤ σ ^ 2) :
    ∫ ω, (f (xNext ω) - fStar) ∂P ≤
      ∫ ω, (f (xCur ω) - fStar) ∂P -
        (η / 2) * ∫ ω, ‖gradf (xCur ω)‖ ^ 2 ∂P + (L * η ^ 2 / 2) * σ ^ 2 := by
  set X : Ω → H := fun ω ↦ gradf (xCur ω)
  set Y : Ω → H := fun ω ↦ gCur ω - X ω
  have hX_meas : StronglyMeasurable[ℱ k] X := hf.continuous_grad.comp_stronglyMeasurable hx_meas
  have hY_L2 : MemLp Y 2 P := hg_L2.sub hgrad_L2
  have hX_int : Integrable X P := hgrad_L2.integrable one_le_two
  have hg_int : Integrable gCur P := hg_L2.integrable one_le_two
  have hY_int : Integrable Y P := hY_L2.integrable one_le_two
  have hY_zero : P[Y | ℱ k] =ᵐ[P] 0 := by
    have hsub : P[Y | ℱ k] =ᵐ[P] P[gCur | ℱ k] - P[X | ℱ k] := condExp_sub hg_int hX_int (ℱ k)
    have hX_ce : P[X | ℱ k] = X := condExp_of_stronglyMeasurable (ℱ.le k) hX_meas hX_int
    filter_upwards [hsub, hunbiased] with ω hs hu
    simp only [Pi.sub_apply, Pi.zero_apply, hX_ce] at hs ⊢
    rw [hs, hu, sub_self]
  have hZ_eq : gCur =ᵐ[P] X + Y := Eventually.of_forall fun ω ↦ by
    simp [Y]
  have hcond_sq : P[(fun ω ↦ ‖gCur ω‖ ^ 2) | ℱ k] =ᵐ[P]
      (fun ω ↦ ‖X ω‖ ^ 2) + P[(fun ω ↦ ‖Y ω‖ ^ 2) | ℱ k] :=
    ProbabilityTheory.condExp_norm_add_sq_ae_eq_of_condExp_zero
      hX_meas hgrad_L2 hY_L2 hY_zero hZ_eq
  have hX_sq_int : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P := hgrad_L2.integrable_norm_pow (by norm_num)
  have hY_sq_int : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P := hY_L2.integrable_norm_pow (by norm_num)
  have hg_sq_int : Integrable (fun ω ↦ ‖gCur ω‖ ^ 2) P := hg_L2.integrable_norm_pow (by norm_num)
  have hnorm_sq_eq :
      ∫ ω, ‖gCur ω‖ ^ 2 ∂P = (∫ ω, ‖X ω‖ ^ 2 ∂P) + ∫ ω, ‖Y ω‖ ^ 2 ∂P := by
    have h1 := integral_congr_ae hcond_sq
    simp only [Pi.add_apply] at h1
    rw [integral_condExp (ℱ.le k), integral_add hX_sq_int integrable_condExp,
      integral_condExp (ℱ.le k)] at h1
    exact h1
  have hinner_XY_int : Integrable (fun ω ↦ ⟪X ω, Y ω⟫) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgrad_L2 hY_L2)
  have hinner_Xg_int : Integrable (fun ω ↦ ⟪X ω, gCur ω⟫) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgrad_L2 hg_L2)
  have hinner_XY_zero : ∫ ω, ⟪X ω, Y ω⟫ ∂P = 0 := by
    have hpull : P[(fun ω ↦ ⟪X ω, Y ω⟫) | ℱ k] =ᵐ[P] fun ω ↦ ⟪X ω, P[Y | ℱ k] ω⟫ :=
      condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hX_meas hinner_XY_int hY_int
    have hce0 : P[(fun ω ↦ ⟪X ω, Y ω⟫) | ℱ k] =ᵐ[P] 0 := by
      filter_upwards [hpull, hY_zero] with ω hp hz
      simp only [Pi.zero_apply] at hz ⊢
      rw [hp, hz, inner_zero_right]
    rw [← integral_condExp (ℱ.le k), integral_congr_ae hce0]
    simp
  have hinner_eq : ∫ ω, ⟪X ω, gCur ω⟫ ∂P = ∫ ω, ‖X ω‖ ^ 2 ∂P := by
    have hsplit : (fun ω ↦ ⟪X ω, gCur ω⟫) = fun ω ↦ ‖X ω‖ ^ 2 + ⟪X ω, Y ω⟫ := by
      ext ω
      simp only [Y, inner_sub_right, real_inner_self_eq_norm_sq]
      ring
    rw [hsplit, integral_add hX_sq_int hinner_XY_int, hinner_XY_zero, add_zero]
  have hpt : ∀ ω, f (xNext ω) - fStar ≤
      (f (xCur ω) - fStar) - η * ⟪X ω, gCur ω⟫ + (L * η ^ 2 / 2) * ‖gCur ω‖ ^ 2 := by
    intro ω
    rw [hstep ω]
    have hd := smooth_descent_lemma hf (xCur ω) (xCur ω - η • gCur ω)
    have hsub : (xCur ω - η • gCur ω) - xCur ω = -(η • gCur ω) := by abel
    rw [hsub, inner_neg_right, inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs] at hd
    dsimp [X]
    linarith
  have hf_sub_int : Integrable (fun ω ↦ (f (xCur ω) - fStar) - η * ⟪X ω, gCur ω⟫) P :=
    hf_cur_int.sub (hinner_Xg_int.const_mul η)
  have hrhs_int :
      Integrable (fun ω ↦ (f (xCur ω) - fStar) - η * ⟪X ω, gCur ω⟫ +
        (L * η ^ 2 / 2) * ‖gCur ω‖ ^ 2) P :=
    hf_sub_int.add (hg_sq_int.const_mul (L * η ^ 2 / 2))
  have hint_le : ∫ ω, (f (xNext ω) - fStar) ∂P ≤
      ∫ ω, ((f (xCur ω) - fStar) - η * ⟪X ω, gCur ω⟫ +
        (L * η ^ 2 / 2) * ‖gCur ω‖ ^ 2) ∂P :=
    integral_mono hf_next_int hrhs_int hpt
  have hrhs_eval :
      ∫ ω, ((f (xCur ω) - fStar) - η * ⟪X ω, gCur ω⟫ +
        (L * η ^ 2 / 2) * ‖gCur ω‖ ^ 2) ∂P =
      (∫ ω, (f (xCur ω) - fStar) ∂P) - η * (∫ ω, ‖X ω‖ ^ 2 ∂P) +
        (L * η ^ 2 / 2) * ((∫ ω, ‖X ω‖ ^ 2 ∂P) + ∫ ω, ‖Y ω‖ ^ 2 ∂P) := by
    rw [integral_add hf_sub_int (hg_sq_int.const_mul (L * η ^ 2 / 2)),
      integral_sub hf_cur_int (hinner_Xg_int.const_mul η),
      integral_const_mul, integral_const_mul, hinner_eq, hnorm_sq_eq]
  have hX_sq_nonneg : 0 ≤ ∫ ω, ‖X ω‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hLη2_nonneg : 0 ≤ L * η ^ 2 / 2 := by
    have hL0 : 0 ≤ L := hf.nonneg
    positivity
  have hstep1 :
      ∫ ω, (f (xNext ω) - fStar) ∂P ≤
        (∫ ω, (f (xCur ω) - fStar) ∂P) -
          η * (1 - L * η / 2) * (∫ ω, ‖X ω‖ ^ 2 ∂P) + (L * η ^ 2 / 2) * σ ^ 2 := by
    have hvar_mul : (L * η ^ 2 / 2) * (∫ ω, ‖Y ω‖ ^ 2 ∂P) ≤ (L * η ^ 2 / 2) * σ ^ 2 :=
      mul_le_mul_of_nonneg_left hvar hLη2_nonneg
    linarith
  have hcoeff_ge : η / 2 ≤ η * (1 - L * η / 2) := by nlinarith
  nlinarith

/-- **Smooth Nonconvex SGD Convergence Rate** (Ghadimi–Lan 2013): for an `L`-smooth function
bounded below by `fStar`, filtration-adapted unbiased SGD with variance `≤ σ ^ 2` and tuned
constant step size `η = (L + √(L T / (2 Δ)) σ)⁻¹` satisfies
`T⁻¹ ∑_{k < T} 𝔼[‖∇f(x_k)‖²] ≤ 2 L Δ / T + 2 √(2 L Δ σ² / T)`. -/
theorem sgd_smoothNonconvex_rate [IsProbabilityMeasure P]
    {L fStar Δ σ : ℝ} {f : H → ℝ} {gradf : H → H}
    {x g : ℕ → Ω → H} {T : ℕ}
    (hL : 0 < L) (hf : TauCeti.HasLipschitzGrad L f gradf)
    (hlow : ∀ u : H, fStar ≤ f u)
    (hΔ : 0 < Δ) (hσ : 0 ≤ σ) (hT : 0 < T)
    (hstep : ∀ k ω,
      x (k + 1) ω = x k ω - (L + Real.sqrt (L * (T : ℝ) / (2 * Δ)) * σ)⁻¹ • g k ω)
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hgrad_L2 : ∀ k, MemLp (fun ω ↦ gradf (x k ω)) 2 P)
    (hg_L2 : ∀ k, MemLp (g k) 2 P)
    (hf_int : ∀ k, Integrable (fun ω ↦ f (x k ω) - fStar) P)
    (hunbiased : ∀ k, P[g k | ℱ k] =ᵐ[P] fun ω ↦ gradf (x k ω))
    (hvar : ∀ k, ∫ ω, ‖g k ω - gradf (x k ω)‖ ^ 2 ∂P ≤ σ ^ 2)
    (hinit : ∫ ω, (f (x 0 ω) - fStar) ∂P ≤ Δ) :
    (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ∫ ω, ‖gradf (x k ω)‖ ^ 2 ∂P ≤
      2 * L * Δ / T + 2 * Real.sqrt (2 * L * Δ * σ ^ 2 / T) := by
  set a : ℝ := Real.sqrt (L * (T : ℝ) / (2 * Δ))
  set η : ℝ := (L + a * σ)⁻¹
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hdenom_pos : 0 < L + a * σ := by positivity
  have hη_pos : 0 < η := inv_pos.mpr hdenom_pos
  have hLη_le : L * η ≤ 1 := by
    dsimp [η]
    rw [mul_inv_le_iff₀ hdenom_pos, one_mul]
    nlinarith [mul_nonneg ha_pos.le hσ]
  set δ : ℕ → ℝ := fun k ↦ ∫ ω, (f (x k ω) - fStar) ∂P
  set r : ℕ → ℝ := fun k ↦ ∫ ω, ‖gradf (x k ω)‖ ^ 2 ∂P
  have hδT : 0 ≤ δ T := integral_nonneg fun ω ↦ sub_nonneg.mpr (hlow _)
  have hrec : ∀ k < T, δ (k + 1) ≤ δ k - η / 2 * r k + L * η ^ 2 * σ ^ 2 / 2 := by
    intro k _
    have hd := sgd_one_step_expected_descent (ℱ := ℱ) (P := P) hf hη_pos.le hLη_le
      (hstep k) (hx_meas k) (hgrad_L2 k) (hg_L2 k) (hf_int k) (hf_int (k + 1))
      (hunbiased k) (hvar k)
    dsimp [δ, r]
    linarith
  have havg :
      (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, r k ≤ 2 * δ 0 / (η * T) + L * η * σ ^ 2 :=
    Optimization.abc_scalar_avg_bound_of_A_zero (Nat.succ_le_of_lt hT) hη_pos hδT hrec
  have hfirst : 2 * δ 0 / (η * T) ≤
      2 * L * Δ / T + Real.sqrt (2 * L * Δ * σ ^ 2 / T) := by
    have h1 : 2 * δ 0 / (η * T) ≤ 2 * Δ / (η * T) :=
      div_le_div_of_nonneg_right (by linarith [hinit]) (by positivity)
    have h2 : 2 * Δ / (η * T) = 2 * L * Δ / T + (2 * Δ / T) * a * σ := by
      dsimp [η]; field_simp [hdenom_pos.ne', hTpos.ne']
    have h3 : (2 * Δ / T) * a * σ = Real.sqrt (2 * L * Δ * σ ^ 2 / T) := by
      have ha2 : a ^ 2 = L * (T : ℝ) / (2 * Δ) := Real.sq_sqrt (by positivity)
      have hsq : ((2 * Δ / T) * a * σ) ^ 2 = 2 * L * Δ * σ ^ 2 / T := by
        rw [show ((2 * Δ / T) * a * σ) ^ 2 = (2 * Δ / T) ^ 2 * a ^ 2 * σ ^ 2 by ring, ha2]
        field_simp [hTpos.ne', hΔ.ne']
      rw [← hsq, Real.sqrt_sq (by positivity)]
    linarith
  have hsecond : L * η * σ ^ 2 ≤ Real.sqrt (2 * L * Δ * σ ^ 2 / T) := by
    rcases hσ.eq_or_lt with hσ0 | hσ_pos
    · simp [← hσ0]
    · have hη_le_a : η ≤ (a * σ)⁻¹ := inv_anti₀ (mul_pos ha_pos hσ_pos) (by linarith)
      have h1 : L * η * σ ^ 2 ≤ L * (a * σ)⁻¹ * σ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le_a hL.le) (sq_nonneg σ)
      have h2 : L * (a * σ)⁻¹ * σ ^ 2 = Real.sqrt (2 * L * Δ * σ ^ 2 / T) := by
        have ha2 : a ^ 2 = L * (T : ℝ) / (2 * Δ) := Real.sq_sqrt (by positivity)
        have hne : a * σ ≠ 0 := (mul_pos ha_pos hσ_pos).ne'
        have hsq : (L * (a * σ)⁻¹ * σ ^ 2) ^ 2 = 2 * L * Δ * σ ^ 2 / T := by
          rw [show (L * (a * σ)⁻¹ * σ ^ 2) ^ 2 = L ^ 2 * σ ^ 4 / (a ^ 2 * σ ^ 2) by
            field_simp [hne], ha2]
          field_simp [hL.ne', hTpos.ne', hΔ.ne', hσ_pos.ne']
        rw [← hsq, Real.sqrt_sq (by positivity)]
      linarith
  linarith

/-- **Nonconvex PL SGD Last-Iterate `O(L σ² / (μ² T))` Rate** (Karimi–Nutini–Schmidt 2016):
under `L`-smoothness and `μ`-PL (with NO convexity assumption), diminishing-stepsize SGD with
`η k = 2 / (μ * (k + γ))` (`γ ≥ max 2 (2 * L / μ)`) achieves last-iterate suboptimality
`𝔼[f(x_T) - fStar] ≤ ((γ - 1)(γ - 2)) / ((T + γ - 1)(T + γ - 2)) 𝔼[f(x_0) - fStar]
  + 2 L σ² / (μ² T)`. -/
theorem sgd_pl_lastIterate_rate [IsProbabilityMeasure P]
    {L μ fStar γ σ : ℝ} {f : H → ℝ} {gradf : H → H}
    {x g : ℕ → Ω → H} {T : ℕ}
    (hL : 0 < L) (hf : TauCeti.HasLipschitzGrad L f gradf)
    (hpl : SatisfiesPolyakLojasiewicz μ fStar f gradf)
    (hγ : max 2 (2 * L / μ) ≤ γ) (hT : 0 < T)
    (hstep : ∀ k ω, x (k + 1) ω = x k ω - (2 / (μ * ((k : ℝ) + γ))) • g k ω)
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hgrad_L2 : ∀ k, MemLp (fun ω ↦ gradf (x k ω)) 2 P)
    (hg_L2 : ∀ k, MemLp (g k) 2 P)
    (hf_int : ∀ k, Integrable (fun ω ↦ f (x k ω) - fStar) P)
    (hunbiased : ∀ k, P[g k | ℱ k] =ᵐ[P] fun ω ↦ gradf (x k ω))
    (hvar : ∀ k, ∫ ω, ‖g k ω - gradf (x k ω)‖ ^ 2 ∂P ≤ σ ^ 2) :
    ∫ ω, (f (x T ω) - fStar) ∂P ≤
      ((γ - 1) * (γ - 2)) / (((T : ℝ) + γ - 1) * ((T : ℝ) + γ - 2)) *
        (∫ ω, (f (x 0 ω) - fStar) ∂P) +
      2 * L * σ ^ 2 / (μ ^ 2 * T) := by
  have hμ : 0 < μ := hpl.pos
  have hγ2 : 2 ≤ γ := le_trans (le_max_left _ _) hγ
  have hγL : 2 * L / μ ≤ γ := le_trans (le_max_right _ _) hγ
  set δ : ℕ → ℝ := fun k ↦ ∫ ω, (f (x k ω) - fStar) ∂P
  set w : ℕ → ℝ := fun k ↦ ((k : ℝ) + γ - 1) * ((k : ℝ) + γ - 2)
  have hweight_step : ∀ k : ℕ,
      w (k + 1) * δ (k + 1) ≤ w k * δ k + 2 * L * σ ^ 2 / μ ^ 2 := by
    intro k
    set η : ℝ := 2 / (μ * ((k : ℝ) + γ))
    have hkg_pos : 0 < (k : ℝ) + γ := by positivity
    have hη_pos : 0 < η := by dsimp [η]; positivity
    have hLη_le : L * η ≤ 1 := by
      have h1 : 2 * L ≤ μ * γ := (div_le_iff₀' hμ).mp hγL
      rw [show L * η = 2 * L / (μ * ((k : ℝ) + γ)) by dsimp [η]; ring,
        div_le_one (mul_pos hμ hkg_pos)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hd := sgd_one_step_expected_descent (ℱ := ℱ) (P := P) hf hη_pos.le hLη_le
      (hstep k) (hx_meas k) (hgrad_L2 k) (hg_L2 k) (hf_int k) (hf_int (k + 1))
      (hunbiased k) (hvar k)
    have hpl_int : 2 * μ * δ k ≤ ∫ ω, ‖gradf (x k ω)‖ ^ 2 ∂P := by
      simpa [δ, integral_const_mul] using integral_mono ((hf_int k).const_mul (2 * μ))
        ((hgrad_L2 k).integrable_norm_pow (by norm_num))
        (fun ω ↦ by linarith [hpl.mul_sub_le (x k ω)])
    have hrec : δ (k + 1) ≤ (1 - μ * η) * δ k + (L * η ^ 2 / 2) * σ ^ 2 := by dsimp [δ]; nlinarith
    have hw_next_nonneg : 0 ≤ w (k + 1) := by
      dsimp [w]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hmul := mul_le_mul_of_nonneg_left hrec hw_next_nonneg
    have hw_cancel : w (k + 1) * (1 - μ * η) = w k := by
      dsimp [w, η]; push_cast; field_simp [hμ.ne', hkg_pos.ne']; ring
    have hw_noise : w (k + 1) * ((L * η ^ 2 / 2) * σ ^ 2) ≤ 2 * L * σ ^ 2 / μ ^ 2 := by
      have heq : w (k + 1) * ((L * η ^ 2 / 2) * σ ^ 2) =
          (((k : ℝ) + γ - 1) / ((k : ℝ) + γ)) * (2 * L * σ ^ 2 / μ ^ 2) := by
        dsimp [w, η]; push_cast; field_simp [hμ.ne', hkg_pos.ne']; ring
      rw [heq]
      have hfrac : ((k : ℝ) + γ - 1) / ((k : ℝ) + γ) ≤ 1 := by rw [div_le_one hkg_pos]; linarith
      nlinarith [show (0 : ℝ) ≤ 2 * L * σ ^ 2 / μ ^ 2 by positivity]
    rw [mul_add, ← mul_assoc, hw_cancel] at hmul; linarith
  have hind : ∀ n : ℕ, w n * δ n ≤ w 0 * δ 0 + (n : ℝ) * (2 * L * σ ^ 2 / μ ^ 2) := fun n ↦ by
    induction n with | zero => simp | succ n ih => push_cast; linarith [hweight_step n]
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hwT_pos : 0 < w T := mul_pos (by linarith) (by linarith)
  have hdiv := (le_div_iff₀' hwT_pos).mpr (hind T)
  have hT_sq_le : (T : ℝ) ^ 2 ≤ w T := by dsimp [w]; nlinarith
  have hnoise_le :
      (T : ℝ) * (2 * L * σ ^ 2 / μ ^ 2) / w T ≤ 2 * L * σ ^ 2 / (μ ^ 2 * T) := by
    have hfrac : (T : ℝ) / w T ≤ 1 / (T : ℝ) := by
      rw [div_le_div_iff₀ hwT_pos hTpos]
      linarith
    have hC_nonneg : 0 ≤ 2 * L * σ ^ 2 / μ ^ 2 := by positivity
    calc
      (T : ℝ) * (2 * L * σ ^ 2 / μ ^ 2) / w T
          = ((T : ℝ) / w T) * (2 * L * σ ^ 2 / μ ^ 2) := by ring
      _ ≤ (1 / (T : ℝ)) * (2 * L * σ ^ 2 / μ ^ 2) :=
          mul_le_mul_of_nonneg_right hfrac hC_nonneg
      _ = 2 * L * σ ^ 2 / (μ ^ 2 * T) := by ring
  have hw0_eq : w 0 = (γ - 1) * (γ - 2) := by simp [w]
  calc
    δ T ≤ (w 0 * δ 0 + (T : ℝ) * (2 * L * σ ^ 2 / μ ^ 2)) / w T := hdiv
    _ = w 0 / w T * δ 0 + (T : ℝ) * (2 * L * σ ^ 2 / μ ^ 2) / w T := by ring
    _ ≤ ((γ - 1) * (γ - 2)) / (((T : ℝ) + γ - 1) * ((T : ℝ) + γ - 2)) * δ 0 +
          2 * L * σ ^ 2 / (μ ^ 2 * T) := by
      rw [hw0_eq]
      dsimp [w]
      linarith

/-- **Combined Smooth Nonconvex and PL SGD Rates**: packages both the
`O(L Δ / T + √(L Δ σ² / T))` smooth nonconvex stationarity rate (at tuned constant step size)
and the `O(L σ² / (μ² T))` nonconvex PL last-iterate rate (at diminishing step size
`η k = 2 / (μ * (k + γ))`) for a smooth PL objective on a complete real Hilbert space. -/
theorem sgd_smoothNonconvex_and_pl_rates [IsProbabilityMeasure P]
    {L μ fStar Δ γ σ : ℝ} {f : H → ℝ} {gradf : H → H}
    {xConst gConst xDim gDim : ℕ → Ω → H} {T : ℕ}
    (hL : 0 < L) (hf : TauCeti.HasLipschitzGrad L f gradf)
    (hpl : SatisfiesPolyakLojasiewicz μ fStar f gradf)
    (hΔ : 0 < Δ) (hγ : max 2 (2 * L / μ) ≤ γ) (hσ : 0 ≤ σ) (hT : 0 < T)
    (hstepConst : ∀ k ω,
      xConst (k + 1) ω =
        xConst k ω - (L + Real.sqrt (L * (T : ℝ) / (2 * Δ)) * σ)⁻¹ • gConst k ω)
    (hxConst_meas : ∀ k, StronglyMeasurable[ℱ k] (xConst k))
    (hgradConst_L2 : ∀ k, MemLp (fun ω ↦ gradf (xConst k ω)) 2 P)
    (hgConst_L2 : ∀ k, MemLp (gConst k) 2 P)
    (hfConst_int : ∀ k, Integrable (fun ω ↦ f (xConst k ω) - fStar) P)
    (hunbiasedConst : ∀ k, P[gConst k | ℱ k] =ᵐ[P] fun ω ↦ gradf (xConst k ω))
    (hvarConst : ∀ k, ∫ ω, ‖gConst k ω - gradf (xConst k ω)‖ ^ 2 ∂P ≤ σ ^ 2)
    (hinitConst : ∫ ω, (f (xConst 0 ω) - fStar) ∂P ≤ Δ)
    (hstepDim : ∀ k ω, xDim (k + 1) ω = xDim k ω - (2 / (μ * ((k : ℝ) + γ))) • gDim k ω)
    (hxDim_meas : ∀ k, StronglyMeasurable[ℱ k] (xDim k))
    (hgradDim_L2 : ∀ k, MemLp (fun ω ↦ gradf (xDim k ω)) 2 P)
    (hgDim_L2 : ∀ k, MemLp (gDim k) 2 P)
    (hfDim_int : ∀ k, Integrable (fun ω ↦ f (xDim k ω) - fStar) P)
    (hunbiasedDim : ∀ k, P[gDim k | ℱ k] =ᵐ[P] fun ω ↦ gradf (xDim k ω))
    (hvarDim : ∀ k, ∫ ω, ‖gDim k ω - gradf (xDim k ω)‖ ^ 2 ∂P ≤ σ ^ 2) :
    ((T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ∫ ω, ‖gradf (xConst k ω)‖ ^ 2 ∂P ≤
        2 * L * Δ / T + 2 * Real.sqrt (2 * L * Δ * σ ^ 2 / T)) ∧
      (∫ ω, (f (xDim T ω) - fStar) ∂P ≤
        ((γ - 1) * (γ - 2)) / (((T : ℝ) + γ - 1) * ((T : ℝ) + γ - 2)) *
          (∫ ω, (f (xDim 0 ω) - fStar) ∂P) +
        2 * L * σ ^ 2 / (μ ^ 2 * T)) :=
  ⟨sgd_smoothNonconvex_rate hL hf hpl.le_apply hΔ hσ hT hstepConst hxConst_meas hgradConst_L2
      hgConst_L2 hfConst_int hunbiasedConst hvarConst hinitConst,
    sgd_pl_lastIterate_rate hL hf hpl hγ hT hstepDim hxDim_meas hgradDim_L2 hgDim_L2 hfDim_int
      hunbiasedDim hvarDim⟩

end SGDRates

/-! ## Section 4: Non-Degenerate Positive and Negative Witnesses -/

section Witnesses

/-- `TauCeti.plNonconvexWitness` (`t ↦ t ^ 2 + 3 * sin t ^ 2`) is `8`-smooth with gradient
`t ↦ 2 * t + 3 * sin (2 * t)`. -/
theorem hasLipschitzGrad_plNonconvexWitness :
    TauCeti.HasLipschitzGrad 8 TauCeti.plNonconvexWitness
      (fun t ↦ 2 * t + 3 * Real.sin (2 * t)) := by
  refine ⟨by norm_num, fun t ↦ ?_, fun x y ↦ ?_⟩
  · have hd := (TauCeti.hasDerivAt_plNonconvexWitness t).hasFDerivAt
    have hclm :
        ContinuousLinearMap.toSpanSingleton ℝ (2 * t + 3 * Real.sin (2 * t)) =
          innerSL ℝ (2 * t + 3 * Real.sin (2 * t)) := by
      ext
      simp
    rwa [hclm] at hd
  · rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hsin : |Real.sin (2 * x) - Real.sin (2 * y)| ≤ |2 * x - 2 * y| :=
      Real.abs_sin_sub_sin_le (2 * x) (2 * y)
    have hdiff : (2 * x + 3 * Real.sin (2 * x)) - (2 * y + 3 * Real.sin (2 * y)) =
        2 * (x - y) + 3 * (Real.sin (2 * x) - Real.sin (2 * y)) := by ring
    have h2 : |2 * x - 2 * y| = 2 * |x - y| := by
      rw [show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |(2 * x + 3 * Real.sin (2 * x)) - (2 * y + 3 * Real.sin (2 * y))|
        = |2 * (x - y) + 3 * (Real.sin (2 * x) - Real.sin (2 * y))| := by rw [hdiff]
      _ ≤ |2 * (x - y)| + |3 * (Real.sin (2 * x) - Real.sin (2 * y))| := abs_add_le _ _
      _ = 2 * |x - y| + 3 * |Real.sin (2 * x) - Real.sin (2 * y)| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ 2 * |x - y| + 3 * (2 * |x - y|) := by linarith
      _ = 8 * |x - y| := by ring

/-- Positive nonconvex PL witness: `t ↦ t ^ 2 + 3 * sin t ^ 2` satisfies PL, QG, and EB with
constant `1 / 32` while failing global convexity. -/
theorem plNonconvexWitness_satisfies_pl_qg_eb_not_convex :
    SatisfiesPolyakLojasiewicz (1 / 32) 0 TauCeti.plNonconvexWitness
        (fun t ↦ 2 * t + 3 * Real.sin (2 * t)) ∧
      SatisfiesQuadraticGrowth (1 / 32) 0 TauCeti.plNonconvexWitness ∧
      SatisfiesErrorBound (1 / 32) TauCeti.plNonconvexWitness
        (fun t ↦ 2 * t + 3 * Real.sin (2 * t)) ∧
      ¬ ConvexOn ℝ Set.univ TauCeti.plNonconvexWitness := by
  have hpl : SatisfiesPolyakLojasiewicz (1 / 32) 0 TauCeti.plNonconvexWitness
      (fun t ↦ 2 * t + 3 * Real.sin (2 * t)) :=
    satisfiesPolyakLojasiewicz_iff_tauCeti.mpr TauCeti.isPolyakLojasiewicz_plNonconvexWitness
  obtain ⟨_, _, hqg, heb⟩ := pl_implies_quadraticGrowth_and_errorBound (by norm_num : (0 : ℝ) < 8)
    hasLipschitzGrad_plNonconvexWitness hpl
  exact ⟨hpl, hqg, heb, TauCeti.not_convexOn_plNonconvexWitness⟩

/-- Negative witness: `x ↦ x ^ 4` fails `SatisfiesPolyakLojasiewicz` for every `μ > 0`. -/
theorem quartic_not_satisfiesPolyakLojasiewicz (μ : ℝ) :
    ¬ SatisfiesPolyakLojasiewicz μ 0 (fun x : ℝ ↦ x ^ 4) (fun x : ℝ ↦ 4 * x ^ 3) := by
  rintro ⟨hμ, h⟩
  set x : ℝ := Real.sqrt (μ / 16)
  have hx2 : x ^ 2 = μ / 16 := Real.sq_sqrt (by positivity)
  have h1 := (h x).2; dsimp only at h1; rw [sub_zero, Real.norm_eq_abs, sq_abs] at h1
  have hx4 : x ^ 4 = (μ / 16) ^ 2 := by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2]
  have hx6 : (4 * x ^ 3) ^ 2 = 16 * (μ / 16) ^ 3 := by
    rw [show (4 * x ^ 3) ^ 2 = 16 * (x ^ 2) ^ 3 by ring, hx2]
  rw [hx4, hx6] at h1; nlinarith [show (0 : ℝ) < μ ^ 3 by positivity]

/-- Negative witness: `x ↦ x ^ 4` fails `SatisfiesQuadraticGrowth` for every `μ > 0`. -/
theorem quartic_not_satisfiesQuadraticGrowth (μ : ℝ) :
    ¬ SatisfiesQuadraticGrowth μ 0 (fun x : ℝ ↦ x ^ 4) := by
  rintro ⟨hμ, _, h⟩
  have hminSet : globalMinSet (fun x : ℝ ↦ x ^ 4) = {0} := by
    ext y; simp only [mem_globalMinSet_iff, Set.mem_singleton_iff]
    exact ⟨fun hy ↦ eq_zero_of_pow_eq_zero (le_antisymm (by simpa using hy (Set.mem_univ 0))
      (by positivity)), fun hy z _ ↦ by rw [hy]; change (0 : ℝ) ^ 4 ≤ z ^ 4; norm_num; positivity⟩
  set x : ℝ := Real.sqrt (μ / 4)
  have hx2 : x ^ 2 = μ / 4 := Real.sq_sqrt (by positivity)
  have h1 := (h x).2; dsimp only at h1
  rw [hminSet, Metric.infDist_singleton, Real.dist_eq, sub_zero, sq_abs, sub_zero] at h1
  have hx4 : x ^ 4 = (μ / 4) ^ 2 := by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2]
  rw [hx2, hx4] at h1; nlinarith [show (0 : ℝ) < μ ^ 2 by positivity]

/-- Negative witness: `Real.exp` has empty global minimizer set, hence fails both
`SatisfiesErrorBound` and `SatisfiesQuadraticGrowth` for every `μ : ℝ`. -/
theorem exp_not_satisfiesErrorBound_and_not_satisfiesQuadraticGrowth (μ : ℝ) :
    ¬ SatisfiesErrorBound μ Real.exp Real.exp ∧ ¬ SatisfiesQuadraticGrowth μ 0 Real.exp := by
  have hempty : ¬ (globalMinSet Real.exp).Nonempty := by
    rintro ⟨x, hx⟩; have hle := hx (Set.mem_univ (x - 1))
    exact not_lt_of_ge hle (Real.exp_lt_exp.mpr (by linarith))
  exact ⟨fun h ↦ hempty h.nonempty_globalMinSet, fun h ↦ hempty h.nonempty_globalMinSet⟩

/-- Positive witness for the ESC, WSC, and RSI hierarchy predicates on `x ↦ x ^ 2 / 2`. -/
theorem quadratic_satisfies_esc_wsc_rsi :
    SatisfiesEssentialStrongConvexity 1 (fun x : ℝ ↦ x ^ 2 / 2) id ∧
      SatisfiesWeakStrongConvexity 1 (fun x : ℝ ↦ x ^ 2 / 2) id ∧
      SatisfiesRestrictedSecant (1 / 2) (fun x : ℝ ↦ x ^ 2 / 2) id := by
  have hsc : StrongConvexOn Set.univ (1 : ℝ) (fun x : ℝ ↦ x ^ 2 / 2) :=
    ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
      simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
      nlinarith [show (a + b - 1) * (a * u ^ 2 + b * v ^ 2) = 0 by rw [hab]; ring]⟩
  have hlip : TauCeti.HasLipschitzGrad 1 (fun x : ℝ ↦ x ^ 2 / 2) id := by
    simpa using (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ))
  have hesc := strongConvex_implies_essentialStrongConvex (by norm_num) hsc hlip.hasFDerivAt
  have hwsc := essentialStrongConvex_implies_weakStrongConvex hesc
  exact ⟨hesc, hwsc, weakStrongConvex_implies_restrictedSecant hwsc⟩

/-- Non-degenerate joint witness satisfying all hypotheses of `sgd_smoothNonconvex_and_pl_rates`
with strictly random (`xConst 1 true ≠ xConst 1 false`, `xDim 1 true ≠ xDim 1 false`) iterates. -/
theorem exists_sgd_smoothNonconvex_and_pl_witness :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (f gradf : ℝ → ℝ) (xConst gConst xDim gDim : ℕ → Bool → ℝ),
      IsProbabilityMeasure P ∧ TauCeti.HasLipschitzGrad 1 f gradf ∧
      SatisfiesPolyakLojasiewicz 1 0 f gradf ∧
      (∀ k ω, xConst (k + 1) ω = xConst k ω - (1 + Real.sqrt (1 * (1 : ℕ) / (2 * 1)) * 1)⁻¹ •
        gConst k ω) ∧ (∀ k, StronglyMeasurable[ℱ k] (xConst k)) ∧
      (∀ k, MemLp (fun ω ↦ gradf (xConst k ω)) 2 P) ∧ (∀ k, MemLp (gConst k) 2 P) ∧
      (∀ k, Integrable (fun ω ↦ f (xConst k ω) - 0) P) ∧
      (∀ k, P[gConst k | ℱ k] =ᵐ[P] fun ω ↦ gradf (xConst k ω)) ∧
      (∀ k, ∫ ω, ‖gConst k ω - gradf (xConst k ω)‖ ^ 2 ∂P ≤ 1 ^ 2) ∧
      ∫ ω, (f (xConst 0 ω) - 0) ∂P ≤ 1 ∧
      (∀ k ω, xDim (k + 1) ω = xDim k ω - (2 / (1 * ((k : ℝ) + 2))) • gDim k ω) ∧
      (∀ k, StronglyMeasurable[ℱ k] (xDim k)) ∧
      (∀ k, MemLp (fun ω ↦ gradf (xDim k ω)) 2 P) ∧ (∀ k, MemLp (gDim k) 2 P) ∧
      (∀ k, Integrable (fun ω ↦ f (xDim k ω) - 0) P) ∧
      (∀ k, P[gDim k | ℱ k] =ᵐ[P] fun ω ↦ gradf (xDim k ω)) ∧
      (∀ k, ∫ ω, ‖gDim k ω - gradf (xDim k ω)‖ ^ 2 ∂P ≤ 1 ^ 2) ∧
      xConst 1 true ≠ xConst 1 false ∧ xDim 1 true ≠ xDim 1 false := by
  let P : Measure Bool :=
    ((1 / 2 : ENNReal) • Measure.dirac true) + ((1 / 2 : ENNReal) • Measure.dirac false)
  have : MeasurableSingletonClass Bool := ⟨fun _ ↦ trivial⟩
  have hP : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  have hInt : ∀ u : Bool → ℝ, ∫ b, u b ∂P = (u true + u false) / 2 := fun u ↦ by
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]; ring
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun k ↦ if k = 0 then ⊥ else inferInstance
      mono' := fun i j hij ↦ by
        by_cases hi : i = 0
        · simp [hi]
        · have hj : j ≠ 0 := by omega
          simp [hi, hj]
      le' := fun k ↦ by by_cases hk : k = 0 <;> simp [hk] }
  let ηC : ℝ := (1 + Real.sqrt (1 * (1 : ℕ) / (2 * 1)) * 1)⁻¹
  let ηD : ℕ → ℝ := fun k ↦ 2 / (1 * ((k : ℝ) + 2))
  let mkX (η : ℕ → ℝ) : ℕ → Bool → ℝ := fun k b ↦ Nat.rec (fun _ ↦ (1 : ℝ))
    (fun j prev b' ↦ if j = 0 then prev b' - η 0 * (prev b' + if b' then 1 else -1)
      else prev b' - η j * prev b') k b
  let mkG (x : ℕ → Bool → ℝ) : ℕ → Bool → ℝ := fun k b ↦
    if k = 0 then x 0 b + (if b then 1 else -1) else x k b
  have hL2 : ∀ u : Bool → ℝ, MemLp u 2 P := fun u ↦
    (memLp_const (|u true| + |u false|)).of_le
      (measurable_of_finite u).stronglyMeasurable.aestronglyMeasurable
      (Eventually.of_forall fun b ↦ by
        simp only [Real.norm_eq_abs]
        cases b <;> linarith [abs_nonneg (u true), abs_nonneg (u false),
          le_abs_self (|u true| + |u false|)])
  have hMeas : ∀ η k, StronglyMeasurable[ℱ k] (mkX η k) := fun η k ↦ by
    cases k with
    | zero => exact stronglyMeasurable_const
    | succ k =>
      change StronglyMeasurable (mkX η (k + 1))
      exact (measurable_of_finite _).stronglyMeasurable
  have hCond : ∀ η k, P[mkG (mkX η) k | ℱ k] =ᵐ[P] fun ω ↦ mkX η k ω := fun η k ↦ by
    cases k with
    | zero =>
      change P[mkG (mkX η) 0 | ⊥] =ᵐ[P] fun b ↦ mkX η 0 b
      rw [condExp_bot' (mkG (mkX η) 0)]; refine Eventually.of_forall fun b ↦ ?_
      rw [measureReal_def, hP.measure_univ, ENNReal.toReal_one, inv_one, one_smul, hInt]
      simp [mkG, mkX]
    | succ k =>
      have : SigmaFinite (P.trim bot_le) := sigmaFinite_trim_bot_iff.mpr inferInstance
      have : SigmaFinite (P.trim (ℱ.le (k + 1))) := sigmaFiniteTrim_mono (ℱ.le (k + 1)) bot_le
      have hsm : StronglyMeasurable[ℱ (k + 1)] (mkG (mkX η) (k + 1)) := by
        change StronglyMeasurable (mkG (mkX η) (k + 1))
        exact (measurable_of_finite _).stronglyMeasurable
      rw [condExp_of_stronglyMeasurable (ℱ.le (k + 1)) hsm Integrable.of_finite]
      exact Eventually.of_forall fun b ↦ by simp [mkG]
  have hVar : ∀ η k, ∫ ω, ‖mkG (mkX η) k ω - mkX η k ω‖ ^ 2 ∂P ≤ 1 ^ 2 := fun η k ↦ by
    cases k <;> rw [hInt] <;> simp [mkG, mkX]
  refine ⟨P, ℱ, fun u ↦ u ^ 2 / 2, id, mkX (fun _ ↦ ηC), mkG (mkX (fun _ ↦ ηC)), mkX ηD,
    mkG (mkX ηD), hP, by simpa using (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)),
    ⟨by norm_num, fun x ↦ ⟨by positivity, by simp; linarith⟩⟩,
    fun k b ↦ by cases k <;> simp [mkX, mkG, ηC, smul_eq_mul], hMeas _, fun _ ↦ hL2 _,
    fun _ ↦ hL2 _, fun _ ↦ Integrable.of_finite, hCond _, hVar _,
    by rw [hInt]; simp [mkX]; norm_num,
    fun k b ↦ by cases k <;> simp [mkX, mkG, ηD, smul_eq_mul], hMeas _, fun _ ↦ hL2 _,
    fun _ ↦ hL2 _, fun _ ↦ Integrable.of_finite, hCond _, hVar _, ?_,
    by simp [mkX, ηD]; norm_num⟩
  have hηC : 0 < ηC := by dsimp [ηC]; positivity
  change 1 - ηC * (1 + 1) ≠ 1 - ηC * (1 + -1); linarith

end Witnesses

end Optimization.Nonconvex.Core
