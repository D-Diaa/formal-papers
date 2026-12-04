/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Harmonic.Polyharmonic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.Analysis.PDE.PolyharmonicParabolic.MaximalContinuation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Well-Posedness for Semilinear Polyharmonic Parabolic Cauchy Problems

Develops the canonical solution framework, basic zero-axiom API and sharpness witnesses, and
unconditional classical maximal well-posedness theorem (under standard Lean axioms) for the
whole-space semilinear polyharmonic parabolic Cauchy problem on $\mathbb{R}^N$ ($N \ge 1$, $m \ge
1$):
$$
\partial_t u = -(-\Delta)^m u + f(u) \quad \text{in } \mathbb{R}^N \times (0, T),
\qquad u(\cdot, 0) = u_0 \quad \text{in } \mathbb{R}^N,
$$
where $(-\Delta)^m = (-1)^m \Delta^m$ is expressed directly via
`InnerProductSpace.iteratedLaplacian`, $f : \mathbb{R} \to \mathbb{R}$ is locally Lipschitz, and
$u_0$ belongs to the bounded uniformly $C^{2m}$ space $BUC^{2m}(\mathbb{R}^N)$.

All definitions, API lemmas, base-case solutions, explicit ODE blow-up solution, sharpness
counterexamples, and the maximal well-posedness and blow-up alternative theorem
`PaperLib.PolyharmonicParabolic.polyharmonicSemilinear_cauchy_wellPosedness` are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.PolyharmonicParabolic.iteratedNegLaplacian`: the non-negative `m`-fold polyharmonic
  operator `(-Δ)^m f(x) = (-1)^m Δ^m f(x)` on a finite-dimensional real inner product space.
* `PaperLib.PolyharmonicParabolic.IsLocallyLipschitzReal`: local Lipschitz regularity on
  $\mathbb{R}$.
* `PaperLib.PolyharmonicParabolic.IsBoundedUniformContDiff`: bounded uniformly $C^k$ spatial
  functions $BUC^k(\mathbb{R}^N)$.
* `PaperLib.PolyharmonicParabolic.IsClassicalBoundedPolyharmonicSol`: classical bounded maximal or
  local-in-time solution predicate on $\mathbb{R}^N \times [0, T)$.

## Main results

* `PaperLib.PolyharmonicParabolic.polyharmonicSemilinear_cauchy_wellPosedness`: unconditional
  classical maximal well-posedness and $L^\infty$ blow-up alternative theorem.
* `PaperLib.PolyharmonicParabolic.exists_maximal_classicalBoundedPolyharmonicSol`,
  `PaperLib.PolyharmonicParabolic.classicalBoundedPolyharmonicSol_unique`: projections of maximal
  existence and uniqueness on overlapping intervals.
* `PaperLib.PolyharmonicParabolic.isLocallyLipschitzReal_powerNonlinearity`,
  `PaperLib.PolyharmonicParabolic.isClassicalBoundedPolyharmonicSol_zero`,
  `PaperLib.PolyharmonicParabolic.isClassicalBoundedPolyharmonicSol_odeBlowup`,
  `PaperLib.PolyharmonicParabolic.tendsto_iSup_abs_odeBlowup`,
  `PaperLib.PolyharmonicParabolic.not_isClassicalBoundedPolyharmonicSol_bad_init`,
  `PaperLib.PolyharmonicParabolic.not_isBoundedUniformContDiff_norm_sq`,
  `PaperLib.PolyharmonicParabolic.not_isClassicalBoundedPolyharmonicSol_nonpos_horizon`:
  base, ODE blow-up, and sharpness witnesses.

## References

* S. D. Èĭdelʹman, *Parabolic Systems*, North-Holland, Amsterdam–London, 1969, Ch. IV.
* V. A. Galaktionov and S. I. Pohozaev, "Existence and blow-up for higher-order semilinear parabolic
  equations: majorizing order-preserving operators", *Indiana Univ. Math. J.* 51 (2002),
  no. 6, 1321–1338.
* [L. Hörmander, *The Analysis of Linear Partial Differential Operators. I: Distribution Theory
  and Fourier Analysis*][hormander2003], Classics in Mathematics, Springer, Berlin, 2003,
  Chapters 4 and 7.
* [A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*][lunardi1995],
  Progress in Nonlinear Differential Equations and their Applications, vol. 16, Birkhäuser,
  Basel, 1995, Ch. 7 (Theorem 7.1.2, Proposition 7.1.8, Theorem 7.1.10).
-/

public section

noncomputable section

namespace PaperLib.PolyharmonicParabolic

open Filter Set
open scoped Topology

/-! ### 1. Non-Negative Iterated Polyharmonic Operator -/

section NegLaplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The non-negative `m`-fold polyharmonic operator `(-Δ)^m f(x) = (-1)^m Δ^m f(x)` on a
finite-dimensional real inner product space `E`. -/
def iteratedNegLaplacian (m : ℕ) (f : E → ℝ) (x : E) : ℝ :=
  (-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m f x

/-- Definitional unfolding of `PaperLib.PolyharmonicParabolic.iteratedNegLaplacian`. -/
theorem iteratedNegLaplacian_def (m : ℕ) (f : E → ℝ) :
    iteratedNegLaplacian m f =
      fun x ↦ (-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m f x := by
  rfl

/-- Pointwise evaluation of `PaperLib.PolyharmonicParabolic.iteratedNegLaplacian`. -/
@[simp, grind =]
theorem iteratedNegLaplacian_apply (m : ℕ) (f : E → ℝ) (x : E) :
    iteratedNegLaplacian m f x = (-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m f x := by
  rfl

/-- Every iterate of `(-Δ)` annihilates the zero function. -/
theorem iteratedNegLaplacian_zero_fun (m : ℕ) (x : E) :
    iteratedNegLaplacian m (fun _ : E ↦ (0 : ℝ)) x = 0 := by
  change (-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (0 : E → ℝ) x = 0
  rw [InnerProductSpace.iteratedLaplacian_zero_fun, Pi.zero_apply, mul_zero]

/-- For `m ≥ 1`, `(-Δ)^m` annihilates every constant function. -/
theorem iteratedNegLaplacian_const {m : ℕ} (hm : 1 ≤ m) (c : ℝ) (x : E) :
    iteratedNegLaplacian m (fun _ : E ↦ c) x = 0 := by
  rw [iteratedNegLaplacian_apply, InnerProductSpace.iteratedLaplacian_const hm c,
    Pi.zero_apply, mul_zero]

end NegLaplacian

/-! ### 2. Locally Lipschitz Real Nonlinearities -/

/-- A real nonlinearity `f : ℝ → ℝ` is locally Lipschitz if it is Lipschitz on every closed ball
`[-R, R]` (`R ≥ 0`). -/
def IsLocallyLipschitzReal (f : ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
    ∀ a b : ℝ, |a| ≤ R → |b| ≤ R → |f a - f b| ≤ L * |a - b|

/-- Definitional unfolding of `PaperLib.PolyharmonicParabolic.IsLocallyLipschitzReal`. -/
theorem isLocallyLipschitzReal_def (f : ℝ → ℝ) :
    IsLocallyLipschitzReal f =
      (∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
        ∀ a b : ℝ, |a| ≤ R → |b| ≤ R → |f a - f b| ≤ L * |a - b|) := by
  rfl

/-- Characterization of `PaperLib.PolyharmonicParabolic.IsLocallyLipschitzReal`. -/
@[grind =]
theorem isLocallyLipschitzReal_iff (f : ℝ → ℝ) :
    IsLocallyLipschitzReal f ↔
      ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
        ∀ a b : ℝ, |a| ≤ R → |b| ≤ R → |f a - f b| ≤ L * |a - b| := by
  rfl

/-- Equivalence between `PaperLib.PolyharmonicParabolic.IsLocallyLipschitzReal` and Mathlib's
`LipschitzOnWith` on symmetric closed intervals `[-R, R]`. -/
theorem isLocallyLipschitzReal_iff_lipschitzOnWith (f : ℝ → ℝ) :
    IsLocallyLipschitzReal f ↔
      ∀ R : ℝ, 0 ≤ R → ∃ K : NNReal, LipschitzOnWith K f (Set.Icc (-R) R) := by
  constructor
  · intro hf R hR
    obtain ⟨L, hL0, hL⟩ := hf R hR
    refine ⟨⟨L, hL0⟩, lipschitzOnWith_iff_dist_le_mul.mpr fun a ha b hb ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    exact hL a b (abs_le.mpr ha) (abs_le.mpr hb)
  · intro hf R hR
    obtain ⟨K, hK⟩ := hf R hR
    refine ⟨K, K.coe_nonneg, fun a b ha hb ↦ ?_⟩
    simpa [Real.dist_eq] using
      lipschitzOnWith_iff_dist_le_mul.mp hK a (abs_le.mp ha) b (abs_le.mp hb)

/-- Every constant function on `ℝ` is locally Lipschitz. -/
theorem isLocallyLipschitzReal_const (c : ℝ) : IsLocallyLipschitzReal (fun _ ↦ c) := by
  intro R _
  refine ⟨0, le_rfl, fun a b _ _ ↦ ?_⟩
  simp

/-- The zero function on `ℝ` is locally Lipschitz. -/
theorem isLocallyLipschitzReal_zero : IsLocallyLipschitzReal (fun _ ↦ (0 : ℝ)) :=
  isLocallyLipschitzReal_const 0

/-- The identity function on `ℝ` is locally Lipschitz. -/
theorem isLocallyLipschitzReal_id : IsLocallyLipschitzReal id := by
  intro R _
  refine ⟨1, zero_le_one, fun a b _ _ ↦ ?_⟩
  simp

private lemma hasDerivAt_powerNonlinearity {p : ℝ} (hp : 1 < p) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x * |x| ^ (p - 1)) (p * |r| ^ (p - 1)) r := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hEq : (fun x : ℝ ↦ x * |x| ^ (p - 1)) =ᶠ[𝓝 r] fun x : ℝ ↦ -((-x) ^ p) := by
      filter_upwards [gt_mem_nhds hr] with x hx
      have hnx : 0 < -x := neg_pos.mpr hx
      rw [abs_of_neg hx]
      have hmul : (-x) ^ (1 : ℝ) * (-x) ^ (p - 1) = (-x) ^ p := by
        rw [← Real.rpow_add hnx]
        ring_nf
      rw [Real.rpow_one] at hmul
      linarith
    have hcomp : HasDerivAt (fun x : ℝ ↦ -((-x) ^ p)) (p * (-r) ^ (p - 1)) r := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) r := (hasDerivAt_id r).neg
      have h2 : HasDerivAt (fun y : ℝ ↦ y ^ p) (p * (-r) ^ (p - 1)) (-r) :=
        Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hr).ne')
      have h3 : HasDerivAt (fun x : ℝ ↦ -((-x) ^ p)) (-(p * (-r) ^ (p - 1) * -1)) r :=
        (h2.comp r h1).neg
      convert h3 using 1
      ring
    rw [abs_of_neg hr]
    exact hcomp.congr_of_eventuallyEq hEq
  · rw [abs_zero, Real.zero_rpow hp1.ne', mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hEq : (fun t : ℝ ↦ t⁻¹ • ((0 + t) * |0 + t| ^ (p - 1) - 0 * |0| ^ (p - 1))) =ᶠ[𝓝[≠] 0]
        fun t : ℝ ↦ |t| ^ (p - 1) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [zero_add, zero_mul, sub_zero, smul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul]
    refine Filter.Tendsto.congr' hEq.symm ?_
    have hcont : ContinuousAt (fun t : ℝ ↦ |t| ^ (p - 1)) 0 :=
      (Real.continuous_rpow_const hp1.le).continuousAt.comp continuous_abs.continuousAt
    simpa [abs_zero, Real.zero_rpow hp1.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · have hEq : (fun x : ℝ ↦ x * |x| ^ (p - 1)) =ᶠ[𝓝 r] fun x : ℝ ↦ x ^ p := by
      filter_upwards [lt_mem_nhds hr] with x hx
      rw [abs_of_pos hx]
      have hmul : x ^ (1 : ℝ) * x ^ (p - 1) = x ^ p := by
        rw [← Real.rpow_add hx]
        ring_nf
      rwa [Real.rpow_one] at hmul
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * r ^ (p - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    rw [abs_of_pos hr]
    exact hpow.congr_of_eventuallyEq hEq

/-- The signed power nonlinearity `r ↦ r * |r| ^ (p - 1)` is locally Lipschitz on `ℝ` whenever
`1 < p`. -/
theorem isLocallyLipschitzReal_powerNonlinearity {p : ℝ} (hp : 1 < p) :
    IsLocallyLipschitzReal (fun r ↦ r * |r| ^ (p - 1)) := by
  intro R hR
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  refine ⟨p * R ^ (p - 1), by positivity, fun a b ha hb ↦ ?_⟩
  have hconv : Convex ℝ (Set.Icc (-R) R) := convex_Icc (-R) R
  have ha' : a ∈ Set.Icc (-R) R := abs_le.mp ha
  have hb' : b ∈ Set.Icc (-R) R := abs_le.mp hb
  have hbound : ∀ x ∈ Set.Icc (-R) R, ‖p * |x| ^ (p - 1)‖ ≤ p * R ^ (p - 1) := by
    intro x hx
    rw [Real.norm_of_nonneg (by positivity)]
    have hxR : |x| ≤ R := abs_le.mpr hx
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg x) hxR hp1) hp0
  have hderiv : ∀ x ∈ Set.Icc (-R) R,
      HasDerivWithinAt (fun r : ℝ ↦ r * |r| ^ (p - 1)) (p * |x| ^ (p - 1)) (Set.Icc (-R) R) x :=
    fun x _ ↦ (hasDerivAt_powerNonlinearity hp x).hasDerivWithinAt
  have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hb' ha'
  simpa [Real.norm_eq_abs] using hmvt

/-! ### 2. Bounded Uniformly `C^k` Spatial Functions -/

/-- A function `g : EuclideanSpace ℝ (Fin N) → ℝ` belongs to `BUC^k(ℝ^N)` if it is `k`-times
continuously differentiable, every Fréchet derivative of order `j ≤ k` is uniformly bounded on
`ℝ^N`, and the top-order derivative `iteratedFDeriv ℝ k g` is uniformly continuous. -/
def IsBoundedUniformContDiff {N : ℕ} (k : ℕ) (g : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContDiff ℝ k g ∧
    (∀ j ≤ k, BddAbove (Set.range fun x ↦ ‖iteratedFDeriv ℝ j g x‖)) ∧
    UniformContinuous (iteratedFDeriv ℝ k g)

/-- Definitional unfolding of `PaperLib.PolyharmonicParabolic.IsBoundedUniformContDiff`. -/
theorem isBoundedUniformContDiff_def {N : ℕ} (k : ℕ) (g : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsBoundedUniformContDiff k g =
      (ContDiff ℝ k g ∧
        (∀ j ≤ k, BddAbove (Set.range fun x ↦ ‖iteratedFDeriv ℝ j g x‖)) ∧
        UniformContinuous (iteratedFDeriv ℝ k g)) := by
  rfl

/-- Characterization of `PaperLib.PolyharmonicParabolic.IsBoundedUniformContDiff`. -/
@[grind =]
theorem isBoundedUniformContDiff_iff {N : ℕ} (k : ℕ) (g : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsBoundedUniformContDiff k g ↔
      ContDiff ℝ k g ∧
        (∀ j ≤ k, BddAbove (Set.range fun x ↦ ‖iteratedFDeriv ℝ j g x‖)) ∧
        UniformContinuous (iteratedFDeriv ℝ k g) := by
  rfl

/-- Every constant function on `ℝ^N` belongs to `BUC^k(ℝ^N)`. -/
theorem isBoundedUniformContDiff_const {N : ℕ} (k : ℕ) (c : ℝ) :
    IsBoundedUniformContDiff k (fun _ : EuclideanSpace ℝ (Fin N) ↦ c) := by
  refine ⟨contDiff_const, fun j _ ↦ ?_, ?_⟩
  · rcases eq_or_ne j 0 with rfl | hj
    · refine ⟨|c|, ?_⟩
      rintro _ ⟨x, rfl⟩
      simp [norm_iteratedFDeriv_zero]
    · refine ⟨0, ?_⟩
      rintro _ ⟨x, rfl⟩
      rw [iteratedFDeriv_const_of_ne hj]
      simp
  · rcases eq_or_ne k 0 with rfl | hk
    · have hconst : iteratedFDeriv ℝ 0 (fun _ : EuclideanSpace ℝ (Fin N) ↦ c) =
          fun _ ↦ ContinuousMultilinearMap.constOfIsEmpty ℝ _ c := by
        funext x
        ext m
        simp [iteratedFDeriv_zero_apply]
      rw [hconst]
      exact uniformContinuous_const
    · rw [iteratedFDeriv_const_of_ne hk]
      exact uniformContinuous_const

/-- The zero function on `ℝ^N` belongs to `BUC^k(ℝ^N)`. -/
theorem isBoundedUniformContDiff_zero {N : ℕ} (k : ℕ) :
    IsBoundedUniformContDiff k (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ)) :=
  isBoundedUniformContDiff_const k 0

/-- Sharpness witness: for `1 ≤ N`, the smooth function `x ↦ ‖x‖ ^ 2` does not belong to
`BUC^k(ℝ^N)` because it is unbounded. -/
theorem not_isBoundedUniformContDiff_norm_sq {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    ¬ IsBoundedUniformContDiff k (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2) := by
  intro h
  obtain ⟨M, hM⟩ := h.2.1 0 (Nat.zero_le k)
  let e : EuclideanSpace ℝ (Fin N) :=
    EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by
    simp [e]
  let r : ℝ := max 1 (|M| + 1)
  have hr1 : 1 ≤ r := le_max_left _ _
  have hrM : |M| + 1 ≤ r := le_max_right _ _
  have hr0 : 0 ≤ r := by linarith
  have hmem : ‖iteratedFDeriv ℝ 0 (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2) (r • e)‖ ∈
      Set.range (fun x : EuclideanSpace ℝ (Fin N) ↦
        ‖iteratedFDeriv ℝ 0 (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2) x‖) :=
    ⟨r • e, rfl⟩
  have hle : ‖iteratedFDeriv ℝ 0 (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2) (r • e)‖ ≤ M :=
    hM hmem
  rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (sq_nonneg _), norm_smul, he, mul_one,
    Real.norm_of_nonneg hr0] at hle
  have hr_sq : r ≤ r ^ 2 := by nlinarith
  have hMle : M ≤ |M| := le_abs_self M
  linarith

/-! ### 4. Classical Bounded Polyharmonic Parabolic Solutions -/

/-- Classical bounded solution on `ℝ^N × [0, T)` (`T : WithTop ℝ`, `0 < T`) of the semilinear
polyharmonic parabolic Cauchy problem
`∂_t u = -(-Δ)^m u + f(u)`, `u(·, 0) = u₀`. -/
def IsClassicalBoundedPolyharmonicSol (m N : ℕ) (f : ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin N) → ℝ) (T : WithTop ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  (0 : WithTop ℝ) < T ∧
    (∀ x, u x 0 = u₀ x) ∧
    (∀ T₁ : ℝ, 0 ≤ T₁ → (T₁ : WithTop ℝ) < T →
      ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 T₁) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T₁, ∀ j ≤ 2 * m, ∀ x,
        ‖iteratedFDeriv ℝ j (fun z ↦ u z t) x‖ ≤ M) ∧
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
          iteratedNegLaplacian m (fun z ↦ u z p.2) p.1)
        (Set.univ ×ˢ Set.Icc 0 T₁)) ∧
    (∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T →
      IsBoundedUniformContDiff (2 * m) (fun z ↦ u z t)) ∧
    (∀ x, ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T →
      DifferentiableAt ℝ (u x) t ∧
      deriv (u x) t =
        -iteratedNegLaplacian m (fun z ↦ u z t) x + f (u x t))

/-- Definitional unfolding of `PaperLib.PolyharmonicParabolic.IsClassicalBoundedPolyharmonicSol`. -/
theorem isClassicalBoundedPolyharmonicSol_def (m N : ℕ) (f : ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin N) → ℝ) (T : WithTop ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) :
    IsClassicalBoundedPolyharmonicSol m N f u₀ T u =
      ((0 : WithTop ℝ) < T ∧
        (∀ x, u x 0 = u₀ x) ∧
        (∀ T₁ : ℝ, 0 ≤ T₁ → (T₁ : WithTop ℝ) < T →
          ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 T₁) ∧
          (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T₁, ∀ j ≤ 2 * m, ∀ x,
            ‖iteratedFDeriv ℝ j (fun z ↦ u z t) x‖ ≤ M) ∧
          ContinuousOn
            (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
              iteratedNegLaplacian m (fun z ↦ u z p.2) p.1)
            (Set.univ ×ˢ Set.Icc 0 T₁)) ∧
        (∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T →
          IsBoundedUniformContDiff (2 * m) (fun z ↦ u z t)) ∧
        (∀ x, ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T →
          DifferentiableAt ℝ (u x) t ∧
          deriv (u x) t =
            -iteratedNegLaplacian m (fun z ↦ u z t) x + f (u x t))) := by
  rfl

/-- Characterization of `PaperLib.PolyharmonicParabolic.IsClassicalBoundedPolyharmonicSol`. -/
@[grind =]
theorem isClassicalBoundedPolyharmonicSol_iff (m N : ℕ) (f : ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin N) → ℝ) (T : WithTop ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) :
    IsClassicalBoundedPolyharmonicSol m N f u₀ T u ↔
      (0 : WithTop ℝ) < T ∧
        (∀ x, u x 0 = u₀ x) ∧
        (∀ T₁ : ℝ, 0 ≤ T₁ → (T₁ : WithTop ℝ) < T →
          ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 T₁) ∧
          (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T₁, ∀ j ≤ 2 * m, ∀ x,
            ‖iteratedFDeriv ℝ j (fun z ↦ u z t) x‖ ≤ M) ∧
          ContinuousOn
            (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
              iteratedNegLaplacian m (fun z ↦ u z p.2) p.1)
            (Set.univ ×ˢ Set.Icc 0 T₁)) ∧
        (∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T →
          IsBoundedUniformContDiff (2 * m) (fun z ↦ u z t)) ∧
        (∀ x, ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T →
          DifferentiableAt ℝ (u x) t ∧
          deriv (u x) t =
            -iteratedNegLaplacian m (fun z ↦ u z t) x + f (u x t)) := by
  rfl

/-! ### 5. Zero-Axiom Base, Blow-Up, and Sharpness Witnesses -/

/-- Base-case witness: whenever `f 0 = 0`, the identically zero function is a global classical
bounded polyharmonic parabolic solution on `ℝ^N × [0, ∞)`. -/
theorem isClassicalBoundedPolyharmonicSol_zero {m N : ℕ} {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    IsClassicalBoundedPolyharmonicSol m N f (fun _ ↦ 0) ⊤ (fun _ _ ↦ 0) := by
  refine ⟨WithTop.coe_lt_top 0, fun _ ↦ rfl, fun T₁ _ _ ↦ ?_,
    fun _ _ _ ↦ isBoundedUniformContDiff_zero (2 * m), fun x t _ _ ↦ ?_⟩
  · refine ⟨continuousOn_const, ⟨0, le_rfl, fun t _ j _ x ↦ ?_⟩, ?_⟩
    · rcases eq_or_ne j 0 with rfl | hj
      · simp
      · rw [iteratedFDeriv_const_of_ne hj]
        simp
    · have hzero : (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
          iteratedNegLaplacian m (fun _ ↦ (0 : ℝ)) p.1) = fun _ ↦ 0 := by
        funext p
        exact iteratedNegLaplacian_zero_fun m p.1
      rw [hzero]
      exact continuousOn_const
  · refine ⟨differentiableAt_const (0 : ℝ), ?_⟩
    rw [deriv_const, iteratedNegLaplacian_zero_fun, neg_zero, zero_add, hf0]

/-- Explicit spatially homogeneous ODE blow-up solution on `ℝ^N × [0, T)` for the power
nonlinearity `f(r) = r * |r| ^ (p - 1)` (`p > 1`, `m ≥ 1`, `T > 0`):
`u(x, t) = (p - 1) ^ (-(1 / (p - 1))) * (T - t) ^ (-(1 / (p - 1)))`. -/
theorem isClassicalBoundedPolyharmonicSol_odeBlowup {m N : ℕ} (hm : 1 ≤ m)
    {p T : ℝ} (hp : 1 < p) (hT : 0 < T) :
    IsClassicalBoundedPolyharmonicSol m N (fun r ↦ r * |r| ^ (p - 1))
      (fun _ ↦ (p - 1) ^ (-(1 / (p - 1))) * T ^ (-(1 / (p - 1)))) (T : WithTop ℝ)
      (fun _ t ↦ (p - 1) ^ (-(1 / (p - 1))) * (T - t) ^ (-(1 / (p - 1)))) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let α : ℝ := -(1 / (p - 1))
  let c : ℝ := (p - 1) ^ α
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hp1 α
  have hα_neg : α < 0 := by
    dsimp only [α]
    linarith [one_div_pos.mpr hp1]
  refine ⟨WithTop.coe_lt_coe.mpr hT, fun _ ↦ by simp, fun T₁ _ hT₁T ↦ ?_,
    fun t _ _ ↦ isBoundedUniformContDiff_const (2 * m) _, fun x t _ htT ↦ ?_⟩
  · have hT₁_lt : T₁ < T := WithTop.coe_lt_coe.mp hT₁T
    have hTT₁ : 0 < T - T₁ := sub_pos.mpr hT₁_lt
    refine ⟨?_, ⟨c * (T - T₁) ^ α, by positivity, fun t ht j _ z ↦ ?_⟩, ?_⟩
    · have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ c * (T - p.2) ^ α)
          (Set.univ ×ˢ Set.Icc 0 T₁) := by
        refine continuousOn_const.mul ?_
        refine ContinuousOn.rpow_const (continuous_const.sub continuous_snd).continuousOn ?_
        intro p hp'
        left
        have : p.2 ≤ T₁ := hp'.2.2
        linarith
      exact hcont
    · rcases eq_or_ne j 0 with rfl | hj
      · have hTt : 0 < T - t := by linarith [ht.2]
        have hval_nonneg : 0 ≤ c * (T - t) ^ α := by positivity
        rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hval_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
        exact Real.rpow_le_rpow_of_nonpos hTT₁ (by linarith [ht.2]) hα_neg.le
      · rw [iteratedFDeriv_const_of_ne hj, Pi.zero_apply, norm_zero]
        positivity
    · have hzero : (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
          iteratedNegLaplacian m
            (fun _ : EuclideanSpace ℝ (Fin N) ↦ c * (T - p.2) ^ α) p.1) = fun _ ↦ 0 := by
        funext p
        exact iteratedNegLaplacian_const hm _ p.1
      rw [hzero]
      exact continuousOn_const
  · have ht_lt : t < T := WithTop.coe_lt_coe.mp htT
    have hTt : 0 < T - t := sub_pos.mpr ht_lt
    have hsub : HasDerivAt (fun τ : ℝ ↦ T - τ) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub T
    have hrpow : HasDerivAt (fun τ : ℝ ↦ (T - τ) ^ α) (α * (T - t) ^ (α - 1) * (-1)) t :=
      (Real.hasDerivAt_rpow_const (Or.inl hTt.ne')).comp t hsub
    have hderiv : HasDerivAt (fun τ : ℝ ↦ c * (T - τ) ^ α)
        (c * (α * (T - t) ^ (α - 1) * (-1))) t := hrpow.const_mul c
    refine ⟨hderiv.differentiableAt, ?_⟩
    rw [hderiv.deriv, iteratedNegLaplacian_const hm _ x, neg_zero, zero_add]
    change c * (α * (T - t) ^ (α - 1) * -1) =
      (c * (T - t) ^ α) * |c * (T - t) ^ α| ^ (p - 1)
    have hval_pos : 0 < c * (T - t) ^ α := by positivity
    rw [abs_of_pos hval_pos, Real.mul_rpow hc_pos.le (Real.rpow_nonneg hTt.le α)]
    have hc_pow : c ^ (p - 1) = (p - 1)⁻¹ := by
      dsimp only [c, α]
      rw [← Real.rpow_mul hp1.le]
      have hexp : -(1 / (p - 1)) * (p - 1) = -1 := by
        field_simp [hp1.ne']
      rw [hexp, Real.rpow_neg_one]
    have hTt_pow : ((T - t) ^ α) ^ (p - 1) = (T - t)⁻¹ := by
      dsimp only [α]
      rw [← Real.rpow_mul hTt.le]
      have hexp : -(1 / (p - 1)) * (p - 1) = -1 := by
        field_simp [hp1.ne']
      rw [hexp, Real.rpow_neg_one]
    have hTt_split : (T - t) ^ (α - 1) = (T - t) ^ α * (T - t)⁻¹ := by
      rw [Real.rpow_sub hTt, Real.rpow_one, div_eq_mul_inv]
    rw [hc_pow, hTt_pow, hTt_split]
    dsimp only [α]
    field_simp [hp1.ne']

/-- The explicit ODE blow-up solution satisfies the finite-time `L^∞` blow-up alternative as
`t → T⁻`. -/
theorem tendsto_iSup_abs_odeBlowup {N : ℕ} {p T : ℝ} (hp : 1 < p) :
    Filter.Tendsto
      (fun t ↦ ⨆ _ : EuclideanSpace ℝ (Fin N),
        |(p - 1) ^ (-(1 / (p - 1))) * (T - t) ^ (-(1 / (p - 1)))|)
      (𝓝[<] T) Filter.atTop := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let β : ℝ := 1 / (p - 1)
  have hβ : 0 < β := one_div_pos.mpr hp1
  let c : ℝ := (p - 1) ^ (-β)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hp1 (-β)
  have hEq : (fun t ↦ ⨆ _ : EuclideanSpace ℝ (Fin N), |c * (T - t) ^ (-β)|) =ᶠ[𝓝[<] T]
      fun t ↦ c * ((T - t) ^ β)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hTt : 0 < T - t := sub_pos.mpr ht
    rw [ciSup_const, abs_of_pos (by positivity : 0 < c * (T - t) ^ (-β)),
      Real.rpow_neg hTt.le]
  refine Filter.Tendsto.congr' hEq.symm ?_
  have hsub : Filter.Tendsto (fun t : ℝ ↦ T - t) (𝓝[<] T) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun t : ℝ ↦ T - t) T :=
        (continuous_const.sub continuous_id).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr ht
  have hrpow : Filter.Tendsto (fun s : ℝ ↦ s ^ β) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun s : ℝ ↦ s ^ β) 0 :=
        (Real.continuous_rpow_const hβ.le).continuousAt
      simpa [Real.zero_rpow hβ.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Real.rpow_pos_of_pos hs β
  have hinv : Filter.Tendsto (fun t : ℝ ↦ ((T - t) ^ β)⁻¹) (𝓝[<] T) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp (hrpow.comp hsub)
  exact Filter.Tendsto.const_mul_atTop hc_pos hinv

/-- Sharpness witness: mismatched initial data violates `IsClassicalBoundedPolyharmonicSol`. -/
theorem not_isClassicalBoundedPolyharmonicSol_bad_init (m N : ℕ) (f : ℝ → ℝ) (T : WithTop ℝ) :
    ¬ IsClassicalBoundedPolyharmonicSol m N f (fun _ ↦ 1) T (fun _ _ ↦ 0) := by
  intro h
  have h0 := h.2.1 0
  norm_num at h0

/-- Sharpness witness: a non-positive existence horizon `T ≤ 0` cannot admit a classical bounded
polyharmonic parabolic solution. -/
theorem not_isClassicalBoundedPolyharmonicSol_nonpos_horizon (m N : ℕ) (f : ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin N) → ℝ) {T : ℝ} (hT : T ≤ 0)
    (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) :
    ¬ IsClassicalBoundedPolyharmonicSol m N f u₀ (T : WithTop ℝ) u := by
  intro h
  have hpos : 0 < T := WithTop.coe_lt_coe.mp h.1
  linarith

/-! ### 6. Classical Maximal Well-Posedness Theorem and Corollaries -/

/-- **Classical maximal well-posedness and `L^∞` blow-up alternative** for the whole-space
semilinear polyharmonic parabolic Cauchy problem
$\partial_t u = -(-\Delta)^m u + f(u)$ on $\mathbb{R}^N$ ($N \ge 1$, $m \ge 1$) with locally
Lipschitz nonlinearity $f : \mathbb{R} \to \mathbb{R}$ and initial datum
$u_0 \in BUC^{2m}(\mathbb{R}^N)$:
(1) there exists a maximal existence horizon $T_{\max} \in (0, \infty]$ and a classical bounded
solution $u$ on $\mathbb{R}^N \times [0, T_{\max})$ such that if $T_{\max} = T < \infty$ then
$\sup_{x \in \mathbb{R}^N} |u(x, t)| \to +\infty$ as $t \to T^-$;
(2) any two classical bounded solutions sharing the same initial datum coincide on their common
existence interval $[0, T_1) \cap [0, T_2)$.

Proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
via `PaperLib.PolyharmonicParabolic.exists_maximal_classicalPolyharmonicSol` and
`PaperLib.PolyharmonicParabolic.classicalPolyharmonic_unique`. -/
theorem polyharmonicSemilinear_cauchy_wellPosedness
    {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {f : ℝ → ℝ} (hf : IsLocallyLipschitzReal f) :
    (∀ u₀ : EuclideanSpace ℝ (Fin N) → ℝ, IsBoundedUniformContDiff (2 * m) u₀ →
      ∃ Tmax : WithTop ℝ, ∃ u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ,
        IsClassicalBoundedPolyharmonicSol m N f u₀ Tmax u ∧
        (∀ T : ℝ, Tmax = (T : WithTop ℝ) →
          Filter.Tendsto (fun t ↦ ⨆ x : EuclideanSpace ℝ (Fin N), |u x t|)
            (nhdsWithin T (Set.Iio T)) Filter.atTop)) ∧
    (∀ (u₀ : EuclideanSpace ℝ (Fin N) → ℝ) (T₁ T₂ : WithTop ℝ)
        (u₁ u₂ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ),
      IsClassicalBoundedPolyharmonicSol m N f u₀ T₁ u₁ →
      IsClassicalBoundedPolyharmonicSol m N f u₀ T₂ u₂ →
      ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T₁ → (t : WithTop ℝ) < T₂ →
        ∀ x, u₁ x t = u₂ x t) := by
  have _ := hN
  refine ⟨fun u₀ hu₀ ↦ ?_, fun u₀ T₁ T₂ u₁ u₂ h₁ h₂ t ht₀ ht₁ ht₂ x ↦ ?_⟩
  · rcases (isBoundedUniformContDiff_iff (2 * m) u₀).mp hu₀ with ⟨hu₀_cd, hu₀_bdd, hu₀_uc⟩
    have hu₀_bd : ∀ j ≤ 2 * m, ∃ M : ℝ,
        ∀ x : EuclideanSpace ℝ (Fin N), ‖iteratedFDeriv ℝ j u₀ x‖ ≤ M := fun j hj ↦ by
      obtain ⟨M, hM⟩ := hu₀_bdd j hj
      exact ⟨M, fun x ↦ hM ⟨x, rfl⟩⟩
    obtain ⟨Tmax, u, hpos, hinit, hreg, hbuc, hpde, hblow⟩ :=
      exists_maximal_classicalPolyharmonicSol hm ((isLocallyLipschitzReal_iff f).mp hf)
        hu₀_cd hu₀_bd hu₀_uc
    refine ⟨Tmax, u, ?_, hblow⟩
    rw [isClassicalBoundedPolyharmonicSol_iff]
    refine ⟨hpos, hinit, fun T₁ hT₁_0 hT₁_T ↦ ?_, fun t ht0 htT ↦ ?_, fun x t ht0 htT ↦ ?_⟩
    · obtain ⟨hcont, hbdd, hlap⟩ := hreg T₁ hT₁_0 hT₁_T
      exact ⟨hcont, hbdd, hlap.congr fun _ _ ↦ iteratedNegLaplacian_apply m _ _⟩
    · rw [isBoundedUniformContDiff_iff]
      exact hbuc t ht0 htT
    · obtain ⟨hd, hpde_t⟩ := hpde x t ht0 htT
      exact ⟨hd, hpde_t.trans (by rw [iteratedNegLaplacian_apply])⟩
  · rcases (isClassicalBoundedPolyharmonicSol_iff m N f u₀ T₁ u₁).mp h₁ with
      ⟨h1_pos, h1_init, h1_reg, h1_buc, h1_pde⟩
    rcases (isClassicalBoundedPolyharmonicSol_iff m N f u₀ T₂ u₂).mp h₂ with
      ⟨h2_pos, h2_init, h2_reg, h2_buc, h2_pde⟩
    refine classicalPolyharmonic_unique hm ((isLocallyLipschitzReal_iff f).mp hf)
      ⟨h1_pos, h1_init, fun T' h0 hT' ↦ ⟨(h1_reg T' h0 hT').1, (h1_reg T' h0 hT').2.1⟩,
        fun s hs0 hsT ↦ (isBoundedUniformContDiff_iff _ _).mp (h1_buc s hs0 hsT),
        fun y s hs0 hsT ↦ ⟨(h1_pde y s hs0 hsT).1,
          (h1_pde y s hs0 hsT).2.trans (by rw [iteratedNegLaplacian_apply])⟩⟩
      ⟨h2_pos, h2_init, fun T' h0 hT' ↦ ⟨(h2_reg T' h0 hT').1, (h2_reg T' h0 hT').2.1⟩,
        fun s hs0 hsT ↦ (isBoundedUniformContDiff_iff _ _).mp (h2_buc s hs0 hsT),
        fun y s hs0 hsT ↦ ⟨(h2_pde y s hs0 hsT).1,
          (h2_pde y s hs0 hsT).2.trans (by rw [iteratedNegLaplacian_apply])⟩⟩
      t ht₀ ht₁ ht₂ x

/-- **Maximal classical existence and `L^∞` blow-up alternative** for the semilinear polyharmonic
parabolic Cauchy problem on `ℝ^N` (`N ≥ 1`, `m ≥ 1`). -/
theorem exists_maximal_classicalBoundedPolyharmonicSol
    {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {f : ℝ → ℝ} (hf : IsLocallyLipschitzReal f)
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} (hu₀ : IsBoundedUniformContDiff (2 * m) u₀) :
    ∃ Tmax : WithTop ℝ, ∃ u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ,
      IsClassicalBoundedPolyharmonicSol m N f u₀ Tmax u ∧
      (∀ T : ℝ, Tmax = (T : WithTop ℝ) →
        Filter.Tendsto (fun t ↦ ⨆ x : EuclideanSpace ℝ (Fin N), |u x t|)
          (nhdsWithin T (Set.Iio T)) Filter.atTop) :=
  (polyharmonicSemilinear_cauchy_wellPosedness hN hm hf).1 u₀ hu₀

/-- **Uniqueness on overlapping time intervals** for classical bounded solutions of the semilinear
polyharmonic parabolic Cauchy problem on `ℝ^N` (`N ≥ 1`, `m ≥ 1`). -/
theorem classicalBoundedPolyharmonicSol_unique
    {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {f : ℝ → ℝ} (hf : IsLocallyLipschitzReal f)
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} {T₁ T₂ : WithTop ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (h₁ : IsClassicalBoundedPolyharmonicSol m N f u₀ T₁ u₁)
    (h₂ : IsClassicalBoundedPolyharmonicSol m N f u₀ T₂ u₂)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : (t : WithTop ℝ) < T₁) (ht₂ : (t : WithTop ℝ) < T₂)
    (x : EuclideanSpace ℝ (Fin N)) :
    u₁ x t = u₂ x t :=
  (polyharmonicSemilinear_cauchy_wellPosedness hN hm hf).2 u₀ T₁ T₂ u₁ u₂ h₁ h₂ t ht₀ ht₁ ht₂ x

end PaperLib.PolyharmonicParabolic

end
