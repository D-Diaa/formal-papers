/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.LinearAlgebra.TensorAlgebra.InnerProduct
public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak-$L^p$ Compactness and Controlled Signature Differential Equations

This module develops two foundational pillars for optimal control and variational problems on
truncated signature spaces:

1. **Separability, Eberlein–Šmulian weak compactness, and weak-$L^2$ duality**: proves norm
   separability of $L^p([a, b], F)$ ($1 \le p < \infty$, finite-dimensional $F$), weak compactness,
   weak metrizability, and weak sequential compactness of closed balls in $L^p([a, b], F)$
   ($1 < p < \infty$, uniformly convex $F$), extraction of weakly convergent subsequences from
   norm-bounded sequences in $L^p$, norm boundedness and weak lower semicontinuity of the norm
   along weakly convergent sequences, and convergence of $L^2$ inner-product pairings against test
   functions under weak convergence in $L^2(\mu; H)$.
2. **Controlled signature Carathéodory ODEs and weak-$L^2$ to uniform $C^0$ stability**: defines
   the nonautonomous right-invariant signature vector field `RoughPath.sigControlDrift` on
   `TruncatedTensor ℝ ι N` and its global Carathéodory trajectory `RoughPath.sigControlSol`,
   proves its integral, differential, uniqueness, a.e.-congruence, left-multiplication equivariance,
   and interval-concatenation APIs, establishes quantitative $L^1$/$L^2$ exponential bounds,
   $(1/2)$-Hölder regularity, $H^1$ velocity bounds, and $L^2$-perturbation Lipschitz stability,
   and proves Arzelà–Ascoli weak-$L^2$ to uniform $C^0([s_0, t_0])$ continuity of controlled
   signature trajectories together with its terminal-time corollary.

## Main declarations

* `RoughPath.separableSpace_lp_Icc_real`, `RoughPath.separableSpace_lp_Icc`: separability of
  `Lp ℝ p (volume.restrict (Icc a b))` and `Lp F p (volume.restrict (Icc a b))`
  ($1 \le p < \infty$).
* `RoughPath.isCompact_toWeakSpace_closedBall_lp_Icc`,
  `RoughPath.metrizableSpace_toWeakSpace_closedBall_lp_Icc`,
  `RoughPath.isSeqCompact_toWeakSpace_closedBall_lp_Icc`,
  `RoughPath.exists_subseq_tendsto_toWeakSpace_of_bounded`: weak compactness, weak metrizability,
  and weak sequential compactness in $L^p$.
* `RoughPath.bddAbove_norm_of_tendsto_toWeakSpace`,
  `RoughPath.norm_le_liminf_of_tendsto_toWeakSpace`,
  `RoughPath.tendsto_integral_inner_of_tendsto_toWeakSpace_lp`: Banach–Steinhaus norm boundedness,
  weak lower semicontinuity of the norm, and $L^2(\mu; H)$ weak inner-product pairing convergence.
* `RoughPath.sigControlDrift`, `RoughPath.sigControlDrift_def`, `RoughPath.sigControlDrift_apply`,
  `RoughPath.norm_sigControlDrift_le`, `RoughPath.isCaratheodoryLipschitzOn_sigControlDrift`:
  nonautonomous controlled signature drift and its $L^1$-Carathéodory–Lipschitz structure.
* `RoughPath.sigControlSol`, `RoughPath.sigControlSol_def`, `RoughPath.sigControlSol_initial`,
  `RoughPath.continuousOn_sigControlSol`, `RoughPath.absolutelyContinuousOnInterval_sigControlSol`,
  `RoughPath.boundedVariationOn_sigControlSol`, `RoughPath.sigControlSol_eq_add_intervalIntegral`,
  `RoughPath.ae_hasDerivAt_sigControlSol`,
  `RoughPath.eqOn_sigControlSol_of_eq_add_intervalIntegral`, `RoughPath.sigControlSol_congr_ae`,
  `RoughPath.sigControlSol_left_mul`, `RoughPath.sigControlSol_concat`: global controlled signature
  trajectory and structural API.
* `RoughPath.norm_sigControlSol_le_exp_integral`, `RoughPath.norm_sigControlSol_le_exp_l2`,
  `RoughPath.norm_sigControlSol_sub_le_holder`, `RoughPath.norm_sigControlSol_sub_sigControlSol_le`,
  `RoughPath.l2_deriv_sigControlSol_le`: $C^0$, $(1/2)$-Hölder, $H^1$, and $L^2$-perturbation
  bounds.
* `RoughPath.tendstoUniformlyOn_sigControlSol_of_tendsto_toWeakSpace`,
  `RoughPath.tendsto_sigControlSol_of_tendsto_toWeakSpace`: weak-$L^2$ to uniform $C^0$ and
  terminal-time stability of controlled signature flows.
-/

@[expose] public section

open Bornology Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace RoughPath

/-! ### 1. Separability, Eberlein–Šmulian weak compactness, and weak-$L^2$ duality -/

section WeakLp

/-- For any real endpoints `a, b` and `1 ≤ p < ∞`, `Lp ℝ p (volume.restrict (Icc a b))` is
norm separable. -/
theorem separableSpace_lp_Icc_real {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    TopologicalSpace.SeparableSpace (Lp ℝ p (volume.restrict (Icc a b))) := by
  let _ : Fact (p ≠ ∞) := ⟨hp_top⟩
  infer_instance

/-- For any real endpoints `a, b`, finite-dimensional real normed space `F`, and `1 ≤ p < ∞`,
`Lp F p (volume.restrict (Icc a b))` is norm separable. -/
theorem separableSpace_lp_Icc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    TopologicalSpace.SeparableSpace (Lp F p (volume.restrict (Icc a b))) := by
  let _ : Fact (p ≠ ∞) := ⟨hp_top⟩
  have _ : ProperSpace F := FiniteDimensional.proper ℝ F
  infer_instance

/-- For `1 < p < ∞` and any complete uniformly convex real normed space `F`, every closed ball in
`Lp F p (volume.restrict (Icc a b))` is compact in the weak topology. -/
theorem isCompact_toWeakSpace_closedBall_lp_Icc {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] [UniformConvexSpace F] {a b : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (x₀ : Lp F p (volume.restrict (Icc a b))) (r : ℝ) :
    IsCompact
      (toWeakSpace ℝ (Lp F p (volume.restrict (Icc a b))) '' Metric.closedBall x₀ r) :=
  TauCeti.isCompact_toWeakSpace_closedBall
    (MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) hp hp_top) x₀ r

/-- For `1 < p < ∞` and any finite-dimensional uniformly convex real normed space `F`, every
closed ball in `Lp F p (volume.restrict (Icc a b))` is metrizable in the weak topology. -/
theorem metrizableSpace_toWeakSpace_closedBall_lp_Icc {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [UniformConvexSpace F] {a b : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (x₀ : Lp F p (volume.restrict (Icc a b))) (r : ℝ) :
    TopologicalSpace.MetrizableSpace
      (toWeakSpace ℝ (Lp F p (volume.restrict (Icc a b))) '' Metric.closedBall x₀ r) := by
  have _ : TopologicalSpace.SeparableSpace (Lp F p (volume.restrict (Icc a b))) :=
    separableSpace_lp_Icc hp_top
  exact TauCeti.metrizableSpace_toWeakSpace_of_isSeparable_of_isCompact
    (TopologicalSpace.IsSeparable.of_separableSpace (Metric.closedBall x₀ r))
    (isCompact_toWeakSpace_closedBall_lp_Icc hp hp_top x₀ r)

/-- For `1 < p < ∞` and any complete uniformly convex real normed space `F`, every closed ball in
`Lp F p (volume.restrict (Icc a b))` is sequentially compact in the weak topology. -/
theorem isSeqCompact_toWeakSpace_closedBall_lp_Icc {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] [UniformConvexSpace F] {a b : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (x₀ : Lp F p (volume.restrict (Icc a b))) (r : ℝ) :
    IsSeqCompact
      (toWeakSpace ℝ (Lp F p (volume.restrict (Icc a b))) '' Metric.closedBall x₀ r) :=
  TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (isCompact_toWeakSpace_closedBall_lp_Icc hp hp_top x₀ r)

/-- Every norm-bounded sequence in `Lp F p μ` (`1 < p < ∞`, complete uniformly convex `F`) admits
a subsequence converging weakly in `Lp F p μ`. -/
theorem exists_subseq_tendsto_toWeakSpace_of_bounded {α F : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [UniformConvexSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {u : ℕ → Lp F p μ} (hu : IsBounded (range u)) :
    ∃ u₀ : Lp F p μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (Lp F p μ) (u (φ n))) atTop
        (𝓝 (toWeakSpace ℝ (Lp F p μ) u₀)) := by
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.mp hu
  have hcomp : IsCompact (toWeakSpace ℝ (Lp F p μ) '' Metric.closedBall 0 r) :=
    TauCeti.isCompact_toWeakSpace_closedBall
      (MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) hp hp_top) 0 r
  have hmem : ∀ n, toWeakSpace ℝ (Lp F p μ) (u n) ∈
      toWeakSpace ℝ (Lp F p μ) '' Metric.closedBall 0 r := fun n ↦
    mem_image_of_mem _ (by simpa [mem_closedBall_zero_iff] using hr (u n) (mem_range_self n))
  obtain ⟨_, ⟨u₀, _, rfl⟩, φ, hφ, hlim⟩ :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hcomp hmem
  exact ⟨u₀, φ, hφ, hlim⟩

/-- Every weakly convergent sequence in a real seminormed space has norms bounded above. -/
theorem bddAbove_norm_of_tendsto_toWeakSpace {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {u : ℕ → X} {u₀ : X}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀))) :
    BddAbove (range fun n ↦ ‖u n‖) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded_range_of_toWeakSpace
  exact ⟨C, forall_mem_range.mpr fun n ↦ hC (u n) (mem_range_self n)⟩

/-- Weak lower semicontinuity of the norm: if `u` converges weakly to `u₀` in a real normed space,
then `‖u₀‖ ≤ liminf (fun n ↦ ‖u n‖) atTop`. -/
theorem norm_le_liminf_of_tendsto_toWeakSpace {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {u : ℕ → X} {u₀ : X}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀))) :
    ‖u₀‖ ≤ liminf (fun n ↦ ‖u n‖) atTop := by
  obtain ⟨φ, hφ_norm, hφ_eq⟩ := exists_dual_vector'' ℝ u₀
  have hφ_eq' : φ u₀ = ‖u₀‖ := by simpa using hφ_eq
  have hφ_tend : Tendsto (fun n ↦ φ (u n)) atTop (𝓝 (φ u₀)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu φ
  obtain ⟨C, hC⟩ := bddAbove_norm_of_tendsto_toWeakSpace hu
  have hpt : ∀ n, φ (u n) ≤ ‖u n‖ := fun n ↦
    (le_abs_self _).trans <| by
      rw [← Real.norm_eq_abs]
      exact (φ.le_opNorm (u n)).trans (mul_le_of_le_one_left (norm_nonneg _) hφ_norm)
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n‖) :=
    ⟨C, fun a ha ↦ by
      rw [eventually_map] at ha
      obtain ⟨n, hn⟩ := ha.exists
      exact hn.trans (hC (mem_range_self n))⟩
  rw [← hφ_eq', ← hφ_tend.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall hpt) hφ_tend.isBoundedUnder_ge hcobdd

/-- If `u` converges weakly to `u₀` in `Lp H 2 μ` for a real inner product space `H`, then for
every `w : Lp H 2 μ`, `∫ x, ⟪w x, u n x⟫_ℝ ∂μ` converges to `∫ x, ⟪w x, u₀ x⟫_ℝ ∂μ`. -/
theorem tendsto_integral_inner_of_tendsto_toWeakSpace_lp {α β H : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {l : Filter β}
    {u : β → Lp H 2 μ} {u₀ : Lp H 2 μ}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp H 2 μ) (u n)) l
      (𝓝 (toWeakSpace ℝ (Lp H 2 μ) u₀)))
    (w : Lp H 2 μ) :
    Tendsto (fun n ↦ ∫ x, ⟪w x, u n x⟫_ℝ ∂μ) l (𝓝 (∫ x, ⟪w x, u₀ x⟫_ℝ ∂μ)) := by
  simpa only [innerSL_apply_apply, MeasureTheory.L2.inner_def] using
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (innerSL ℝ w)

end WeakLp

/-! ### 2. Controlled signature drift and global Carathéodory flow -/

section ControlDrift

variable {ι : Type*} [Fintype ι]

/-- Nonautonomous right-invariant controlled signature vector field
`f_a(t, ξ) = ξ * inclEuclideanCLM ι N (a t)` on `TruncatedTensor ℝ ι N`. -/
noncomputable def sigControlDrift (N : ℕ) (a : ℝ → EuclideanSpace ℝ ι) (t : ℝ)
    (ξ : TruncatedTensor ℝ ι N) : TruncatedTensor ℝ ι N :=
  ξ * TruncatedTensor.inclEuclideanCLM ι N (a t)

/-- Definitional unfolding of `RoughPath.sigControlDrift`. -/
theorem sigControlDrift_def (N : ℕ) (a : ℝ → EuclideanSpace ℝ ι) :
    sigControlDrift N a =
      fun t (ξ : TruncatedTensor ℝ ι N) ↦ ξ * TruncatedTensor.inclEuclideanCLM ι N (a t) := rfl

/-- Pointwise evaluation of `RoughPath.sigControlDrift`. -/
@[simp, grind =]
theorem sigControlDrift_apply (N : ℕ) (a : ℝ → EuclideanSpace ℝ ι) (t : ℝ)
    (ξ : TruncatedTensor ℝ ι N) :
    sigControlDrift N a t ξ = ξ * TruncatedTensor.inclEuclideanCLM ι N (a t) := rfl

/-- Sharp Frobenius norm bound `‖sigControlDrift N a t ξ‖ ≤ ‖ξ‖ * ‖a t‖`. -/
theorem norm_sigControlDrift_le (N : ℕ) (a : ℝ → EuclideanSpace ℝ ι) (t : ℝ)
    (ξ : TruncatedTensor ℝ ι N) :
    ‖sigControlDrift N a t ξ‖ ≤ ‖ξ‖ * ‖a t‖ := by
  rw [sigControlDrift_apply, TruncatedTensor.inclEuclideanCLM_apply]
  exact TruncatedTensor.norm_mul_inclEuclideanCLM_le ξ (a t)

/-- When `a` is $L^1$-integrable on `[s₀, t₀]` (`s₀ ≤ t₀`), `sigControlDrift N a` is
$L^1$-Carathéodory-Lipschitz on `[s₀, t₀]` with weight `t ↦ ‖a t‖`. -/
theorem isCaratheodoryLipschitzOn_sigControlDrift (N : ℕ) {a : ℝ → EuclideanSpace ℝ ι}
    {s₀ t₀ : ℝ} (hs₀t₀ : s₀ ≤ t₀) (ha : IntegrableOn a (Icc s₀ t₀)) :
    ODE.IsCaratheodoryLipschitzOn (sigControlDrift N a) s₀ t₀ (fun t ↦ ‖a t‖) := by
  rw [ODE.isCaratheodoryLipschitzOn_iff]
  refine ⟨hs₀t₀, ha.norm, Eventually.of_forall fun _ ↦ norm_nonneg _, fun ξ ↦ ?_, ?_,
    Eventually.of_forall fun t x y ↦ ?_⟩
  · have hclm : Continuous (fun v : EuclideanSpace ℝ ι ↦
        ξ * TruncatedTensor.inclEuclideanCLM ι N v) :=
      ((TruncatedTensor.leftMulCLM ξ).comp (TruncatedTensor.inclEuclideanCLM ι N)).continuous
    exact hclm.comp_aestronglyMeasurable ha.aestronglyMeasurable
  · simp [IntegrableOn]
  · calc ‖sigControlDrift N a t x - sigControlDrift N a t y‖
      _ = ‖sigControlDrift N a t (x - y)‖ := by simp [sub_mul]
      _ ≤ ‖x - y‖ * ‖a t‖ := norm_sigControlDrift_le N a t (x - y)
      _ = ‖a t‖ * ‖x - y‖ := mul_comm _ _

end ControlDrift

section ControlSol

variable {ι : Type*} [Fintype ι]

/-- Global Carathéodory forward trajectory on `[s₀, t₀]` solving
`ξ(t) = g₀ + ∫ r in s₀..t, ξ(r) * inclEuclideanCLM ι N (a r)`, clamped to `[s₀, t₀]` outside the
interval and defaulting to `g₀` when `¬(s₀ ≤ t₀ ∧ IntegrableOn a (Icc s₀ t₀))`. -/
noncomputable def sigControlSol (N : ℕ) (a : ℝ → EuclideanSpace ℝ ι) (s₀ t₀ : ℝ)
    (g₀ : TruncatedTensor ℝ ι N) (t : ℝ) : TruncatedTensor ℝ ι N :=
  @dite _ (s₀ ≤ t₀ ∧ IntegrableOn a (Icc s₀ t₀)) (Classical.propDecidable _)
    (fun h ↦ (isCaratheodoryLipschitzOn_sigControlDrift N h.1 h.2).forwardSol g₀
      (max s₀ (min t₀ t)))
    (fun _ ↦ g₀)

/-- Definitional unfolding of `RoughPath.sigControlSol`. -/
theorem sigControlSol_def (N : ℕ) (a : ℝ → EuclideanSpace ℝ ι) (s₀ t₀ : ℝ)
    (g₀ : TruncatedTensor ℝ ι N) (t : ℝ) :
    sigControlSol N a s₀ t₀ g₀ t =
      @dite _ (s₀ ≤ t₀ ∧ IntegrableOn a (Icc s₀ t₀)) (Classical.propDecidable _)
        (fun h ↦ (isCaratheodoryLipschitzOn_sigControlDrift N h.1 h.2).forwardSol g₀
          (max s₀ (min t₀ t)))
        (fun _ ↦ g₀) := rfl

private lemma max_min_mem_Icc {s₀ t₀ : ℝ} (h : s₀ ≤ t₀) (t : ℝ) :
    max s₀ (min t₀ t) ∈ Icc s₀ t₀ :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

private lemma max_min_eq_self {s₀ t₀ t : ℝ} (ht : t ∈ Icc s₀ t₀) :
    max s₀ (min t₀ t) = t := by
  rw [min_eq_right ht.2, max_eq_right ht.1]

private lemma intervalIntegrable_of_integrableOn_Icc {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b c d : ℝ} (hg : IntegrableOn g (Icc a b))
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≤ d) :
    IntervalIntegrable g volume c d :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
    (IntegrableOn.mono_set hg (Icc_subset_Icc hc.1 hd.2))

private lemma sigControlSol_eq_forwardSol_on {N : ℕ} {a : ℝ → EuclideanSpace ℝ ι} {s₀ t₀ : ℝ}
    (hs₀t₀ : s₀ ≤ t₀) (ha : IntegrableOn a (Icc s₀ t₀)) (g₀ : TruncatedTensor ℝ ι N)
    {t : ℝ} (ht : t ∈ Icc s₀ t₀) :
    sigControlSol N a s₀ t₀ g₀ t =
      (isCaratheodoryLipschitzOn_sigControlDrift N hs₀t₀ ha).forwardSol g₀ t := by
  have hcond : s₀ ≤ t₀ ∧ IntegrableOn a (Icc s₀ t₀) := ⟨hs₀t₀, ha⟩
  rw [sigControlSol_def, dite_eq_left hcond, max_min_eq_self ht]

private lemma sigControlSol_clamp {N : ℕ} (a : ℝ → EuclideanSpace ℝ ι) (s₀ t₀ : ℝ)
    (g₀ : TruncatedTensor ℝ ι N) (t : ℝ) :
    sigControlSol N a s₀ t₀ g₀ (max s₀ (min t₀ t)) = sigControlSol N a s₀ t₀ g₀ t := by
  rw [sigControlSol_def, sigControlSol_def]
  split_ifs with h
  · rw [max_min_eq_self (max_min_mem_Icc h.1 t)]
  · rfl

/-- Initial-value identity `sigControlSol N a s₀ t₀ g₀ s₀ = g₀`. -/
@[simp, grind =]
theorem sigControlSol_initial (N : ℕ) (a : ℝ → EuclideanSpace ℝ ι) (s₀ t₀ : ℝ)
    (g₀ : TruncatedTensor ℝ ι N) :
    sigControlSol N a s₀ t₀ g₀ s₀ = g₀ := by
  rw [sigControlSol_def]
  split_ifs with h
  · rw [max_min_eq_self (left_mem_Icc.mpr h.1)]
    exact (isCaratheodoryLipschitzOn_sigControlDrift N h.1 h.2).forwardSol_initial g₀
  · rfl

/-- Continuity of `sigControlSol N a s₀ t₀ g₀` on `[s₀, t₀]`. -/
theorem continuousOn_sigControlSol (N : ℕ) (a : ℝ → EuclideanSpace ℝ ι) (s₀ t₀ : ℝ)
    (g₀ : TruncatedTensor ℝ ι N) :
    ContinuousOn (sigControlSol N a s₀ t₀ g₀) (Icc s₀ t₀) := by
  by_cases h : s₀ ≤ t₀ ∧ IntegrableOn a (Icc s₀ t₀)
  · have hfn : sigControlSol N a s₀ t₀ g₀ = fun t ↦
        (isCaratheodoryLipschitzOn_sigControlDrift N h.1 h.2).forwardSol g₀
          (max s₀ (min t₀ t)) := funext fun t ↦ by rw [sigControlSol_def, dite_eq_left h]
    rw [hfn]
    exact ((isCaratheodoryLipschitzOn_sigControlDrift N h.1 h.2).continuousOn_forwardSol g₀).comp
      (continuous_const.max (continuous_const.min continuous_id)).continuousOn
      fun t _ ↦ max_min_mem_Icc h.1 t
  · have hfn : sigControlSol N a s₀ t₀ g₀ = fun _ ↦ g₀ :=
      funext fun t ↦ by rw [sigControlSol_def, dite_eq_right h]
    rw [hfn]
    exact continuousOn_const

/-- Absolute continuity of `sigControlSol N a s₀ t₀ g₀` on the interval `[s₀, t₀]`. -/
theorem absolutelyContinuousOnInterval_sigControlSol (N : ℕ) (a : ℝ → EuclideanSpace ℝ ι)
    (s₀ t₀ : ℝ) (g₀ : TruncatedTensor ℝ ι N) :
    AbsolutelyContinuousOnInterval (sigControlSol N a s₀ t₀ g₀) s₀ t₀ := by
  by_cases h : s₀ ≤ t₀ ∧ IntegrableOn a (Icc s₀ t₀)
  · refine ((isCaratheodoryLipschitzOn_sigControlDrift N h.1 h.2
        ).absolutelyContinuousOnInterval_forwardSol g₀).congr fun t ht ↦ ?_
    rw [uIcc_of_le h.1] at ht
    exact (sigControlSol_eq_forwardSol_on h.1 h.2 g₀ ht).symm
  · have hfn : sigControlSol N a s₀ t₀ g₀ = fun _ ↦ g₀ :=
      funext fun t ↦ by rw [sigControlSol_def, dite_eq_right h]
    rw [hfn]
    exact (LipschitzWith.const g₀).lipschitzOnWith.absolutelyContinuousOnInterval

/-- Bounded variation of `sigControlSol N a s₀ t₀ g₀` on `[s₀, t₀]`. -/
theorem boundedVariationOn_sigControlSol (N : ℕ) (a : ℝ → EuclideanSpace ℝ ι)
    (s₀ t₀ : ℝ) (g₀ : TruncatedTensor ℝ ι N) :
    BoundedVariationOn (sigControlSol N a s₀ t₀ g₀) (Icc s₀ t₀) := by
  rcases le_or_gt s₀ t₀ with hs₀t₀ | hgt
  · simpa only [uIcc_of_le hs₀t₀] using
      (absolutelyContinuousOnInterval_sigControlSol N a s₀ t₀ g₀).boundedVariationOn
  · simp [Icc_eq_empty_of_lt hgt, BoundedVariationOn]

/-- Integral equation satisfied by `sigControlSol N a s₀ t₀ g₀` on `[s₀, t₀]`. -/
theorem sigControlSol_eq_add_intervalIntegral (N : ℕ) {a : ℝ → EuclideanSpace ℝ ι}
    {s₀ t₀ : ℝ} (hs₀t₀ : s₀ ≤ t₀) (ha : IntegrableOn a (Icc s₀ t₀))
    (g₀ : TruncatedTensor ℝ ι N) :
    ∀ t ∈ Icc s₀ t₀, sigControlSol N a s₀ t₀ g₀ t =
      g₀ + ∫ r in s₀..t, sigControlDrift N a r (sigControlSol N a s₀ t₀ g₀ r) := by
  intro t ht
  let hf := isCaratheodoryLipschitzOn_sigControlDrift N hs₀t₀ ha
  rw [sigControlSol_eq_forwardSol_on hs₀t₀ ha g₀ ht, hf.forwardSol_eq_add_intervalIntegral g₀ t ht]
  congr 1
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le ht.1] at hr
  rw [sigControlSol_eq_forwardSol_on hs₀t₀ ha g₀ ⟨hr.1, hr.2.trans ht.2⟩]

/-- Almost-everywhere differential equation satisfied by `sigControlSol N a s₀ t₀ g₀` on
`[s₀, t₀]`. -/
theorem ae_hasDerivAt_sigControlSol (N : ℕ) {a : ℝ → EuclideanSpace ℝ ι}
    {s₀ t₀ : ℝ} (hs₀t₀ : s₀ ≤ t₀) (ha : IntegrableOn a (Icc s₀ t₀))
    (g₀ : TruncatedTensor ℝ ι N) :
    ∀ᵐ t ∂volume.restrict (Icc s₀ t₀),
      HasDerivAt (sigControlSol N a s₀ t₀ g₀)
        (sigControlDrift N a t (sigControlSol N a s₀ t₀ g₀ t)) t := by
  have hf := isCaratheodoryLipschitzOn_sigControlDrift N hs₀t₀ ha
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hs₀t₀
    (hf.integrableOn_comp (continuousOn_sigControlSol N a s₀ t₀ g₀))).mpr fun t ht ↦ by
      rw [sigControlSol_initial]
      exact sigControlSol_eq_add_intervalIntegral N hs₀t₀ ha g₀ t ht).2

/-- Uniqueness of continuous integral solutions to the controlled signature ODE on `[s₀, t₀]`. -/
theorem eqOn_sigControlSol_of_eq_add_intervalIntegral {N : ℕ} {a : ℝ → EuclideanSpace ℝ ι}
    {x : ℝ → TruncatedTensor ℝ ι N} {s₀ t₀ : ℝ} {g₀ : TruncatedTensor ℝ ι N}
    (hs₀t₀ : s₀ ≤ t₀) (ha : IntegrableOn a (Icc s₀ t₀)) (hx : ContinuousOn x (Icc s₀ t₀))
    (hsol : ∀ t ∈ Icc s₀ t₀, x t = g₀ + ∫ r in s₀..t, sigControlDrift N a r (x r)) :
    EqOn x (sigControlSol N a s₀ t₀ g₀) (Icc s₀ t₀) := by
  have hf := isCaratheodoryLipschitzOn_sigControlDrift N hs₀t₀ ha
  have heq := hf.eqOn_forwardSol_of_eq_add_intervalIntegral hx hsol
  intro t ht
  rw [sigControlSol_eq_forwardSol_on hs₀t₀ ha g₀ ht]
  exact heq ht

/-- Almost-everywhere congruence of `sigControlSol` with respect to the driving control on
`[s₀, t₀]`. -/
theorem sigControlSol_congr_ae (N : ℕ) {a₁ a₂ : ℝ → EuclideanSpace ℝ ι} {s₀ t₀ : ℝ}
    (hae : a₁ =ᵐ[volume.restrict (Icc s₀ t₀)] a₂) (g₀ : TruncatedTensor ℝ ι N) :
    sigControlSol N a₁ s₀ t₀ g₀ = sigControlSol N a₂ s₀ t₀ g₀ := by
  have hint_iff : IntegrableOn a₁ (Icc s₀ t₀) ↔ IntegrableOn a₂ (Icc s₀ t₀) :=
    integrable_congr hae
  by_cases h₁ : s₀ ≤ t₀ ∧ IntegrableOn a₁ (Icc s₀ t₀)
  · have h₂ : s₀ ≤ t₀ ∧ IntegrableOn a₂ (Icc s₀ t₀) := ⟨h₁.1, hint_iff.mp h₁.2⟩
    have heq_on :
        EqOn (sigControlSol N a₁ s₀ t₀ g₀) (sigControlSol N a₂ s₀ t₀ g₀) (Icc s₀ t₀) := by
      refine eqOn_sigControlSol_of_eq_add_intervalIntegral h₂.1 h₂.2
        (continuousOn_sigControlSol N a₁ s₀ t₀ g₀) fun t ht ↦ ?_
      rw [sigControlSol_eq_add_intervalIntegral N h₁.1 h₁.2 g₀ t ht]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      have hsub : uIoc s₀ t ⊆ Icc s₀ t₀ := by
        rw [uIoc_of_le ht.1]
        exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with r hr hru
      rw [sigControlDrift_apply, sigControlDrift_apply, hr (hsub hru)]
    refine funext fun t ↦ ?_
    rw [← sigControlSol_clamp a₁ s₀ t₀ g₀ t, ← sigControlSol_clamp a₂ s₀ t₀ g₀ t]
    exact heq_on (max_min_mem_Icc h₁.1 t)
  · have h₂ : ¬(s₀ ≤ t₀ ∧ IntegrableOn a₂ (Icc s₀ t₀)) := fun hc ↦
      h₁ ⟨hc.1, hint_iff.mpr hc.2⟩
    refine funext fun t ↦ ?_
    rw [sigControlSol_def, dite_eq_right h₁, sigControlSol_def, dite_eq_right h₂]

/-- Left-multiplication equivariance of the controlled signature flow:
`sigControlSol N a s₀ t₀ (h * g₀) t = h * sigControlSol N a s₀ t₀ g₀ t`. -/
theorem sigControlSol_left_mul (N : ℕ) (a : ℝ → EuclideanSpace ℝ ι) (s₀ t₀ : ℝ)
    (h g₀ : TruncatedTensor ℝ ι N) (t : ℝ) :
    sigControlSol N a s₀ t₀ (h * g₀) t = h * sigControlSol N a s₀ t₀ g₀ t := by
  by_cases hc : s₀ ≤ t₀ ∧ IntegrableOn a (Icc s₀ t₀)
  · have heq_on : EqOn (fun r ↦ h * sigControlSol N a s₀ t₀ g₀ r)
        (sigControlSol N a s₀ t₀ (h * g₀)) (Icc s₀ t₀) := by
      refine eqOn_sigControlSol_of_eq_add_intervalIntegral hc.1 hc.2
        ((TruncatedTensor.leftMulCLM h).continuous.comp_continuousOn
          (continuousOn_sigControlSol N a s₀ t₀ g₀)) fun r hr ↦ ?_
      have hf := isCaratheodoryLipschitzOn_sigControlDrift N hc.1 hc.2
      have hint := intervalIntegrable_of_integrableOn_Icc
        (hf.integrableOn_comp (continuousOn_sigControlSol N a s₀ t₀ g₀))
        (left_mem_Icc.mpr hc.1) hr hr.1
      have hcomm := (TruncatedTensor.leftMulCLM h).intervalIntegral_comp_comm hint
      simp only [TruncatedTensor.leftMulCLM_apply] at hcomm
      rw [sigControlSol_eq_add_intervalIntegral N hc.1 hc.2 g₀ r hr, mul_add, ← hcomm]
      exact congrArg (h * g₀ + ·) (intervalIntegral.integral_congr fun _ _ ↦ by
        simp [sigControlDrift_apply, mul_assoc])
    rw [← sigControlSol_clamp a s₀ t₀ (h * g₀) t, ← sigControlSol_clamp a s₀ t₀ g₀ t]
    exact (heq_on (max_min_mem_Icc hc.1 t)).symm
  · rw [sigControlSol_def, dite_eq_right hc, sigControlSol_def, dite_eq_right hc]

/-- Semigroup / concatenation flow property of `sigControlSol`: for `s₀ ≤ u ≤ t₀` and
`t ∈ [u, t₀]`, evolving from `g₀` over `[s₀, t₀]` agrees at `t` with evolving from
`sigControlSol N a s₀ u g₀ u` over `[u, t₀]`. -/
theorem sigControlSol_concat (N : ℕ) {a : ℝ → EuclideanSpace ℝ ι} {s₀ u t₀ : ℝ}
    (hs₀u : s₀ ≤ u) (hut₀ : u ≤ t₀) (ha : IntegrableOn a (Icc s₀ t₀))
    (g₀ : TruncatedTensor ℝ ι N) :
    ∀ t ∈ Icc u t₀,
      sigControlSol N a s₀ t₀ g₀ t =
        sigControlSol N a u t₀ (sigControlSol N a s₀ u g₀ u) t := by
  have hs₀t₀ : s₀ ≤ t₀ := hs₀u.trans hut₀
  have ha_left : IntegrableOn a (Icc s₀ u) := ha.mono_set (Icc_subset_Icc_right hut₀)
  have ha_right : IntegrableOn a (Icc u t₀) := ha.mono_set (Icc_subset_Icc_left hs₀u)
  let ξ := sigControlSol N a s₀ t₀ g₀
  have hξ_int : IntegrableOn (fun r ↦ sigControlDrift N a r (ξ r)) (Icc s₀ t₀) :=
    (isCaratheodoryLipschitzOn_sigControlDrift N hs₀t₀ ha).integrableOn_comp
      (continuousOn_sigControlSol N a s₀ t₀ g₀)
  have hleft_eq : ξ u = sigControlSol N a s₀ u g₀ u :=
    eqOn_sigControlSol_of_eq_add_intervalIntegral hs₀u ha_left
      ((continuousOn_sigControlSol N a s₀ t₀ g₀).mono (Icc_subset_Icc_right hut₀))
      (fun r hr ↦ sigControlSol_eq_add_intervalIntegral N hs₀t₀ ha g₀ r ⟨hr.1, hr.2.trans hut₀⟩)
      ⟨hs₀u, le_rfl⟩
  refine eqOn_sigControlSol_of_eq_add_intervalIntegral hut₀ ha_right
    ((continuousOn_sigControlSol N a s₀ t₀ g₀).mono (Icc_subset_Icc_left hs₀u)) fun t ht ↦ ?_
  have hi₁ := intervalIntegrable_of_integrableOn_Icc hξ_int
    (left_mem_Icc.mpr hs₀t₀) ⟨hs₀u, hut₀⟩ hs₀u
  have hi₂ := intervalIntegrable_of_integrableOn_Icc hξ_int
    ⟨hs₀u, hut₀⟩ ⟨hs₀u.trans ht.1, ht.2⟩ ht.1
  have hfull := sigControlSol_eq_add_intervalIntegral N hs₀t₀ ha g₀ t ⟨hs₀u.trans ht.1, ht.2⟩
  have hu_eq := sigControlSol_eq_add_intervalIntegral N hs₀t₀ ha g₀ u ⟨hs₀u, hut₀⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, ← add_assoc, ← hu_eq] at hfull
  rwa [← hleft_eq]

end ControlSol

/-! ### 3. A priori $C^0$, $(1/2)$-Hölder, $H^1$, and $L^2$-perturbation bounds -/

section Bounds

variable {ι : Type*} [Fintype ι]

private lemma intervalIntegral_norm_le_sqrt_mul_lpNorm {F : Type*} [NormedAddCommGroup F]
    {a : ℝ → F} {s₀ t₀ s t : ℝ} (hs : s ∈ Icc s₀ t₀) (ht : t ∈ Icc s₀ t₀) (hst : s ≤ t)
    (ha : MemLp a 2 (volume.restrict (Icc s₀ t₀))) :
    (∫ r in s..t, ‖a r‖) ≤ Real.sqrt (t - s) * lpNorm a 2 (volume.restrict (Icc s₀ t₀)) := by
  have hsub : Icc s t ⊆ Icc s₀ t₀ := Icc_subset_Icc hs.1 ht.2
  have ha_st : MemLp a 2 (volume.restrict (Icc s t)) := by
    simpa only [Measure.restrict_restrict_of_subset hsub] using ha.restrict (Icc s t)
  have _ : IsFiniteMeasure (volume.restrict (Icc s t)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hcs := ha_st.integral_norm_le_mul_eLpNorm one_le_two
  have hvol : ((volume.restrict (Icc s t) univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal) =
      Real.sqrt (t - s) := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofNat,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.mpr hst), Real.sqrt_eq_rpow]
  have hmono : (eLpNorm a 2 (volume.restrict (Icc s t))).toReal ≤
      lpNorm a 2 (volume.restrict (Icc s₀ t₀)) := by
    rw [← toReal_eLpNorm]
    exact ENNReal.toReal_mono ha.eLpNorm_ne_top
      (eLpNorm_mono_measure a (Measure.restrict_mono hsub le_rfl))
  rw [intervalIntegral.integral_of_le hst, ← integral_Icc_eq_integral_Ioc]
  exact hcs.trans (by rw [hvol]; exact mul_le_mul_of_nonneg_left hmono (Real.sqrt_nonneg _))

/-- $L^1$-exponential a priori Frobenius norm bound on `sigControlSol`:
`‖sigControlSol N a s₀ t₀ g₀ t‖ ≤ ‖g₀‖ * exp (∫ r in s₀..t, ‖a r‖)` for `t ∈ [s₀, t₀]`. -/
theorem norm_sigControlSol_le_exp_integral (N : ℕ) {a : ℝ → EuclideanSpace ℝ ι}
    {s₀ t₀ : ℝ} (hs₀t₀ : s₀ ≤ t₀) (ha : IntegrableOn a (Icc s₀ t₀))
    (g₀ : TruncatedTensor ℝ ι N) {t : ℝ} (ht : t ∈ Icc s₀ t₀) :
    ‖sigControlSol N a s₀ t₀ g₀ t‖ ≤ ‖g₀‖ * Real.exp (∫ r in s₀..t, ‖a r‖) := by
  have hf := isCaratheodoryLipschitzOn_sigControlDrift N hs₀t₀ ha
  have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral (f₂ := sigControlDrift N a) hf
    (continuousOn_sigControlSol N a s₀ t₀ g₀)
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : TruncatedTensor ℝ ι N)) (Icc s₀ t₀))
    (by simp [IntegrableOn])
    (fun r hr ↦ by
      rw [sigControlSol_initial]; exact sigControlSol_eq_add_intervalIntegral N hs₀t₀ ha g₀ r hr)
    (fun _ _ ↦ by simp) t ht
  simpa using hbound

/-- $L^2$-exponential a priori Frobenius norm bound on `sigControlSol`:
`‖sigControlSol N a s₀ t₀ g₀ t‖ ≤ ‖g₀‖ * exp (√(t₀ - s₀) * ‖a‖_{L²([s₀, t₀])})` on `[s₀, t₀]`. -/
theorem norm_sigControlSol_le_exp_l2 (N : ℕ) {a : ℝ → EuclideanSpace ℝ ι}
    {s₀ t₀ : ℝ} (hs₀t₀ : s₀ ≤ t₀) (ha : MemLp a 2 (volume.restrict (Icc s₀ t₀)))
    (g₀ : TruncatedTensor ℝ ι N) {t : ℝ} (ht : t ∈ Icc s₀ t₀) :
    ‖sigControlSol N a s₀ t₀ g₀ t‖ ≤
      ‖g₀‖ * Real.exp (Real.sqrt (t₀ - s₀) * lpNorm a 2 (volume.restrict (Icc s₀ t₀))) := by
  have ha₁ : IntegrableOn a (Icc s₀ t₀) :=
    ha.integrableOn_of_subset one_le_two Subset.rfl measure_Icc_lt_top.ne
  have hint_le : (∫ r in s₀..t, ‖a r‖) ≤
      Real.sqrt (t₀ - s₀) * lpNorm a 2 (volume.restrict (Icc s₀ t₀)) :=
    (intervalIntegral_norm_le_sqrt_mul_lpNorm (left_mem_Icc.mpr hs₀t₀) ht ht.1 ha).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [ht.2])) lpNorm_nonneg)
  exact (norm_sigControlSol_le_exp_integral N hs₀t₀ ha₁ g₀ ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le) (norm_nonneg g₀))

/-- Quantitative $(1/2)$-Hölder increment bound for `sigControlSol` on `[s₀, t₀]` under an $L^2$
driving control. -/
theorem norm_sigControlSol_sub_le_holder (N : ℕ) {a : ℝ → EuclideanSpace ℝ ι}
    {s₀ t₀ : ℝ} (hs₀t₀ : s₀ ≤ t₀) (ha : MemLp a 2 (volume.restrict (Icc s₀ t₀)))
    (g₀ : TruncatedTensor ℝ ι N) {s t : ℝ} (hs : s ∈ Icc s₀ t₀) (ht : t ∈ Icc s₀ t₀) :
    ‖sigControlSol N a s₀ t₀ g₀ t - sigControlSol N a s₀ t₀ g₀ s‖ ≤
      ‖g₀‖ * Real.exp (Real.sqrt (t₀ - s₀) * lpNorm a 2 (volume.restrict (Icc s₀ t₀))) *
        lpNorm a 2 (volume.restrict (Icc s₀ t₀)) * Real.sqrt |t - s| := by
  have ha₁ : IntegrableOn a (Icc s₀ t₀) :=
    ha.integrableOn_of_subset one_le_two Subset.rfl measure_Icc_lt_top.ne
  let M : ℝ := ‖g₀‖ * Real.exp (Real.sqrt (t₀ - s₀) * lpNorm a 2 (volume.restrict (Icc s₀ t₀)))
  have hM : 0 ≤ M := by positivity
  have hξ_int : IntegrableOn
      (fun r ↦ sigControlDrift N a r (sigControlSol N a s₀ t₀ g₀ r)) (Icc s₀ t₀) :=
    (isCaratheodoryLipschitzOn_sigControlDrift N hs₀t₀ ha₁).integrableOn_comp
      (continuousOn_sigControlSol N a s₀ t₀ g₀)
  have hord : ∀ {u v : ℝ}, u ∈ Icc s₀ t₀ → v ∈ Icc s₀ t₀ → u ≤ v →
      ‖sigControlSol N a s₀ t₀ g₀ v - sigControlSol N a s₀ t₀ g₀ u‖ ≤
        M * lpNorm a 2 (volume.restrict (Icc s₀ t₀)) * Real.sqrt (v - u) := by
    intro u v hu hv huv
    have hi₁ := intervalIntegrable_of_integrableOn_Icc hξ_int (left_mem_Icc.mpr hs₀t₀) hu hu.1
    have hi₂ := intervalIntegrable_of_integrableOn_Icc hξ_int hu hv huv
    have hdiff : sigControlSol N a s₀ t₀ g₀ v - sigControlSol N a s₀ t₀ g₀ u =
        ∫ r in u..v, sigControlDrift N a r (sigControlSol N a s₀ t₀ g₀ r) := by
      rw [sigControlSol_eq_add_intervalIntegral N hs₀t₀ ha₁ g₀ v hv,
        sigControlSol_eq_add_intervalIntegral N hs₀t₀ ha₁ g₀ u hu,
        ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
      abel
    have hdom := intervalIntegrable_of_integrableOn_Icc (ha₁.norm.const_mul M) hu hv huv
    have hpt : ∀ᵐ r, r ∈ Ioc u v →
        ‖sigControlDrift N a r (sigControlSol N a s₀ t₀ g₀ r)‖ ≤ M * ‖a r‖ :=
      Eventually.of_forall fun r hr ↦ (norm_sigControlDrift_le N a r _).trans
        (mul_le_mul_of_nonneg_right
          (norm_sigControlSol_le_exp_l2 N hs₀t₀ ha g₀ ⟨hu.1.trans hr.1.le, hr.2.trans hv.2⟩)
          (norm_nonneg _))
    calc ‖sigControlSol N a s₀ t₀ g₀ v - sigControlSol N a s₀ t₀ g₀ u‖
      _ = ‖∫ r in u..v, sigControlDrift N a r (sigControlSol N a s₀ t₀ g₀ r)‖ := by rw [hdiff]
      _ ≤ ∫ r in u..v, M * ‖a r‖ := intervalIntegral.norm_integral_le_of_norm_le huv hpt hdom
      _ = M * ∫ r in u..v, ‖a r‖ := intervalIntegral.integral_const_mul M _
      _ ≤ M * (Real.sqrt (v - u) * lpNorm a 2 (volume.restrict (Icc s₀ t₀))) :=
          mul_le_mul_of_nonneg_left (intervalIntegral_norm_le_sqrt_mul_lpNorm hu hv huv ha) hM
      _ = M * lpNorm a 2 (volume.restrict (Icc s₀ t₀)) * Real.sqrt (v - u) := by ring
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hord hs ht hst
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]; exact hord ht hs hts

/-- Quantitative $L^2$-to-$C^0$ Lipschitz perturbation estimate between two controlled signature
trajectories on `[s₀, t₀]`. -/
theorem norm_sigControlSol_sub_sigControlSol_le (N : ℕ) {a₁ a₂ : ℝ → EuclideanSpace ℝ ι}
    {s₀ t₀ : ℝ} (hs₀t₀ : s₀ ≤ t₀) (ha₁ : MemLp a₁ 2 (volume.restrict (Icc s₀ t₀)))
    (ha₂ : MemLp a₂ 2 (volume.restrict (Icc s₀ t₀)))
    (g₁ g₂ : TruncatedTensor ℝ ι N) {t : ℝ} (ht : t ∈ Icc s₀ t₀) :
    ‖sigControlSol N a₁ s₀ t₀ g₁ t - sigControlSol N a₂ s₀ t₀ g₂ t‖ ≤
      (‖g₁ - g₂‖ +
        sSup ((fun r ↦ ‖sigControlSol N a₂ s₀ t₀ g₂ r‖) '' Icc s₀ t₀) *
          Real.sqrt (t₀ - s₀) * lpNorm (a₁ - a₂) 2 (volume.restrict (Icc s₀ t₀))) *
        Real.exp (Real.sqrt (t₀ - s₀) * lpNorm a₁ 2 (volume.restrict (Icc s₀ t₀))) := by
  have ha₁_int : IntegrableOn a₁ (Icc s₀ t₀) :=
    ha₁.integrableOn_of_subset one_le_two Subset.rfl measure_Icc_lt_top.ne
  have ha₂_int : IntegrableOn a₂ (Icc s₀ t₀) :=
    ha₂.integrableOn_of_subset one_le_two Subset.rfl measure_Icc_lt_top.ne
  let ξ₂ := sigControlSol N a₂ s₀ t₀ g₂
  let M₂ : ℝ := sSup ((fun r ↦ ‖ξ₂ r‖) '' Icc s₀ t₀)
  have hbdd : BddAbove ((fun r ↦ ‖ξ₂ r‖) '' Icc s₀ t₀) :=
    (isCompact_Icc.image_of_continuousOn
      (continuousOn_sigControlSol N a₂ s₀ t₀ g₂).norm).bddAbove
  have hle_M₂ : ∀ r ∈ Icc s₀ t₀, ‖ξ₂ r‖ ≤ M₂ := fun r hr ↦ le_csSup hbdd (mem_image_of_mem _ hr)
  have hM₂_nonneg : 0 ≤ M₂ := (norm_nonneg (ξ₂ s₀)).trans (hle_M₂ s₀ (left_mem_Icc.mpr hs₀t₀))
  have hf₁ := isCaratheodoryLipschitzOn_sigControlDrift N hs₀t₀ ha₁_int
  have hf₂ := isCaratheodoryLipschitzOn_sigControlDrift N hs₀t₀ ha₂_int
  have hgron := ODE.norm_sub_le_of_eq_add_intervalIntegral hf₁
    (continuousOn_sigControlSol N a₁ s₀ t₀ g₁) (continuousOn_sigControlSol N a₂ s₀ t₀ g₂)
    (hf₂.integrableOn_comp (continuousOn_sigControlSol N a₂ s₀ t₀ g₂))
    (fun r hr ↦ by
      rw [sigControlSol_initial]
      exact sigControlSol_eq_add_intervalIntegral N hs₀t₀ ha₁_int g₁ r hr)
    (fun r hr ↦ by
      rw [sigControlSol_initial]
      exact sigControlSol_eq_add_intervalIntegral N hs₀t₀ ha₂_int g₂ r hr)
    t ht
  rw [sigControlSol_initial, sigControlSol_initial] at hgron
  have hrem_int := intervalIntegrable_of_integrableOn_Icc
    (((hf₁.integrableOn_comp (continuousOn_sigControlSol N a₂ s₀ t₀ g₂)).sub
      (hf₂.integrableOn_comp (continuousOn_sigControlSol N a₂ s₀ t₀ g₂))).norm)
    (left_mem_Icc.mpr hs₀t₀) ht ht.1
  have hdom_int := intervalIntegrable_of_integrableOn_Icc
    ((ha₁_int.sub ha₂_int).norm.const_mul M₂) (left_mem_Icc.mpr hs₀t₀) ht ht.1
  have hrem_le : (∫ r in s₀..t, ‖sigControlDrift N a₁ r (ξ₂ r) - sigControlDrift N a₂ r (ξ₂ r)‖) ≤
      M₂ * Real.sqrt (t₀ - s₀) * lpNorm (a₁ - a₂) 2 (volume.restrict (Icc s₀ t₀)) := by
    calc ∫ r in s₀..t, ‖sigControlDrift N a₁ r (ξ₂ r) - sigControlDrift N a₂ r (ξ₂ r)‖
      _ ≤ ∫ r in s₀..t, M₂ * ‖(a₁ - a₂) r‖ := by
          refine intervalIntegral.integral_mono_ae_restrict ht.1 hrem_int hdom_int ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
          have hdrift : sigControlDrift N a₁ r (ξ₂ r) - sigControlDrift N a₂ r (ξ₂ r) =
              sigControlDrift N (a₁ - a₂) r (ξ₂ r) := by
            simp [sigControlDrift_apply, mul_sub]
          rw [hdrift]
          exact (norm_sigControlDrift_le N (a₁ - a₂) r (ξ₂ r)).trans
            (mul_le_mul_of_nonneg_right (hle_M₂ r ⟨hr.1, hr.2.trans ht.2⟩) (norm_nonneg _))
      _ = M₂ * ∫ r in s₀..t, ‖(a₁ - a₂) r‖ := intervalIntegral.integral_const_mul M₂ _
      _ ≤ M₂ * (Real.sqrt (t₀ - s₀) * lpNorm (a₁ - a₂) 2 (volume.restrict (Icc s₀ t₀))) := by
          refine mul_le_mul_of_nonneg_left ?_ hM₂_nonneg
          exact (intervalIntegral_norm_le_sqrt_mul_lpNorm (left_mem_Icc.mpr hs₀t₀) ht ht.1
            (ha₁.sub ha₂)).trans (mul_le_mul_of_nonneg_right
              (Real.sqrt_le_sqrt (by linarith [ht.2])) lpNorm_nonneg)
      _ = M₂ * Real.sqrt (t₀ - s₀) * lpNorm (a₁ - a₂) 2 (volume.restrict (Icc s₀ t₀)) := by ring
  have hexp_le : Real.exp (∫ r in s₀..t, ‖a₁ r‖) ≤
      Real.exp (Real.sqrt (t₀ - s₀) * lpNorm a₁ 2 (volume.restrict (Icc s₀ t₀))) :=
    Real.exp_le_exp.mpr <|
      (intervalIntegral_norm_le_sqrt_mul_lpNorm (left_mem_Icc.mpr hs₀t₀) ht ht.1 ha₁).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [ht.2])) lpNorm_nonneg)
  refine hgron.trans (mul_le_mul (by linarith) hexp_le (Real.exp_nonneg _) ?_)
  exact add_nonneg (norm_nonneg _)
    (mul_nonneg (mul_nonneg hM₂_nonneg (Real.sqrt_nonneg _)) lpNorm_nonneg)

/-- $H^1$ ($L^2$-velocity) regularity and norm bound for `deriv (sigControlSol N a s₀ t₀ g₀)` on
`[s₀, t₀]` when `a ∈ L²([s₀, t₀])`. -/
theorem l2_deriv_sigControlSol_le (N : ℕ) {a : ℝ → EuclideanSpace ℝ ι}
    {s₀ t₀ : ℝ} (hs₀t₀ : s₀ ≤ t₀) (ha : MemLp a 2 (volume.restrict (Icc s₀ t₀)))
    (g₀ : TruncatedTensor ℝ ι N) :
    MemLp (deriv (sigControlSol N a s₀ t₀ g₀)) 2 (volume.restrict (Icc s₀ t₀)) ∧
      lpNorm (deriv (sigControlSol N a s₀ t₀ g₀)) 2 (volume.restrict (Icc s₀ t₀)) ≤
        ‖g₀‖ * Real.exp (Real.sqrt (t₀ - s₀) * lpNorm a 2 (volume.restrict (Icc s₀ t₀))) *
          lpNorm a 2 (volume.restrict (Icc s₀ t₀)) := by
  let μ := volume.restrict (Icc s₀ t₀)
  have ha₁ : IntegrableOn a (Icc s₀ t₀) :=
    ha.integrableOn_of_subset one_le_two Subset.rfl measure_Icc_lt_top.ne
  let ξ := sigControlSol N a s₀ t₀ g₀
  let v : ℝ → TruncatedTensor ℝ ι N := fun t ↦ sigControlDrift N a t (ξ t)
  let M : ℝ := ‖g₀‖ * Real.exp (Real.sqrt (t₀ - s₀) * lpNorm a 2 μ)
  have hv_meas : AEStronglyMeasurable v μ :=
    ((isCaratheodoryLipschitzOn_sigControlDrift N hs₀t₀ ha₁).integrableOn_comp
      (continuousOn_sigControlSol N a s₀ t₀ g₀)).aestronglyMeasurable
  have hv_le : ∀ᵐ t ∂μ, ‖v t‖ ≤ M * ‖a t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (norm_sigControlDrift_le N a t (ξ t)).trans
      (mul_le_mul_of_nonneg_right (norm_sigControlSol_le_exp_l2 N hs₀t₀ ha g₀ ht) (norm_nonneg _))
  have hv_lp : MemLp v 2 μ := ha.of_le_mul hv_meas hv_le
  have hderiv_ae : deriv ξ =ᵐ[μ] v :=
    (ae_hasDerivAt_sigControlSol N hs₀t₀ ha₁ g₀).mono fun _ ht ↦ ht.deriv
  refine ⟨hv_lp.ae_eq hderiv_ae.symm, ?_⟩
  have hnorm_le : ‖hv_lp.toLp v‖ ≤ M * ‖ha.toLp a‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hv_lp.coeFn_toLp, ha.coeFn_toLp, hv_le] with t hvt hat hle
    rwa [hvt, hat]
  have hv_eq : lpNorm (deriv ξ) 2 μ = ‖hv_lp.toLp v‖ := by
    rw [lpNorm_congr_ae hderiv_ae, ← toReal_eLpNorm, Lp.norm_toLp]
  have ha_eq : ‖ha.toLp a‖ = lpNorm a 2 μ := by
    rw [Lp.norm_toLp, toReal_eLpNorm]
  rw [hv_eq]
  simpa only [M, ha_eq] using hnorm_le

end Bounds

/-! ### 4. Weak-$L^2$ to uniform $C^0$ stability of controlled signature flows -/

section WeakStability

variable {ι : Type*} [Fintype ι]

private noncomputable def sigDriftAdjoint (N : ℕ) (η : TruncatedTensor ℝ ι N)
    (Z : TruncatedTensor ℝ ι N) : EuclideanSpace ℝ ι :=
  ContinuousLinearMap.adjoint
    ((TruncatedTensor.leftMulCLM η).comp (TruncatedTensor.inclEuclideanCLM ι N)) Z

private lemma inner_sigControlDrift_eq_adjoint (N : ℕ) (η Z : TruncatedTensor ℝ ι N)
    (v : EuclideanSpace ℝ ι) :
    ⟪Z, η * TruncatedTensor.inclEuclideanCLM ι N v⟫_ℝ = ⟪sigDriftAdjoint N η Z, v⟫_ℝ := by
  let L : EuclideanSpace ℝ ι →L[ℝ] TruncatedTensor ℝ ι N :=
    (TruncatedTensor.leftMulCLM η).comp (TruncatedTensor.inclEuclideanCLM ι N)
  simpa only [sigDriftAdjoint, L, ContinuousLinearMap.comp_apply,
    TruncatedTensor.leftMulCLM_apply] using
    (ContinuousLinearMap.adjoint_inner_left L v Z).symm

private lemma continuous_sigDriftAdjoint (N : ℕ) (Z : TruncatedTensor ℝ ι N) :
    Continuous (fun η : TruncatedTensor ℝ ι N ↦ sigDriftAdjoint N η Z) := by
  let L : TruncatedTensor ℝ ι N →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun η ↦ sigDriftAdjoint N η Z
      map_add' := fun η₁ η₂ ↦ by
        have hcomp : ((TruncatedTensor.leftMulCLM (η₁ + η₂)).comp
            (TruncatedTensor.inclEuclideanCLM ι N)) =
            (TruncatedTensor.leftMulCLM η₁).comp (TruncatedTensor.inclEuclideanCLM ι N) +
              (TruncatedTensor.leftMulCLM η₂).comp (TruncatedTensor.inclEuclideanCLM ι N) := by
          ext v; simp [add_mul]
        simp [sigDriftAdjoint, hcomp]
      map_smul' := fun c η ↦ by
        have hcomp : ((TruncatedTensor.leftMulCLM (c • η)).comp
            (TruncatedTensor.inclEuclideanCLM ι N)) =
            c • ((TruncatedTensor.leftMulCLM η).comp
              (TruncatedTensor.inclEuclideanCLM ι N)) := by
          ext v; simp
        simp [sigDriftAdjoint, hcomp] }
  exact L.continuous_of_finiteDimensional

private lemma tendsto_intervalIntegral_sigControlDrift_sub_zero {N : ℕ}
    {s₀ t₀ B_u : ℝ} (hs₀t₀ : s₀ ≤ t₀)
    {u : ℕ → Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Icc s₀ t₀))}
    (hu_norm : ∀ k, lpNorm (u k) 2 (volume.restrict (Icc s₀ t₀)) ≤ B_u)
    {ξ : ℕ → ℝ → TruncatedTensor ℝ ι N} {η : ℝ → TruncatedTensor ℝ ι N}
    (hξ_cont : ∀ k, ContinuousOn (ξ k) (Icc s₀ t₀)) (hη_cont : ContinuousOn η (Icc s₀ t₀))
    (hunif : TendstoUniformlyOn ξ η atTop (Icc s₀ t₀)) {t : ℝ} (ht : t ∈ Icc s₀ t₀) :
    Tendsto
      (fun k ↦ (∫ r in s₀..t, sigControlDrift N (u k) r (ξ k r)) -
        ∫ r in s₀..t, sigControlDrift N (u k) r (η r)) atTop (𝓝 0) := by
  let err (k : ℕ) : ℝ := sSup ((fun r ↦ ‖ξ k r - η r‖) '' Icc s₀ t₀)
  have hbdd_k : ∀ k, BddAbove ((fun r ↦ ‖ξ k r - η r‖) '' Icc s₀ t₀) := fun k ↦
    (isCompact_Icc.image_of_continuousOn ((hξ_cont k).sub hη_cont).norm).bddAbove
  have herr_nonneg : ∀ k, 0 ≤ err k := fun k ↦
    (norm_nonneg (ξ k s₀ - η s₀)).trans
      (le_csSup (hbdd_k k) (mem_image_of_mem _ (left_mem_Icc.mpr hs₀t₀)))
  have herr_tend : Tendsto err atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε)] with k hk
    have herr_le : err k ≤ ε / 2 := csSup_le ((nonempty_Icc.mpr hs₀t₀).image _) <| by
      rintro _ ⟨r, hr, rfl⟩
      simpa [dist_eq_norm, norm_sub_rev] using (hk r hr).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (herr_nonneg k)]
    linarith
  have hbound_k : ∀ k,
      ‖(∫ r in s₀..t, sigControlDrift N (u k) r (ξ k r)) -
        ∫ r in s₀..t, sigControlDrift N (u k) r (η r)‖ ≤
        err k * (Real.sqrt (t₀ - s₀) * B_u) := fun k ↦ by
    have hu_k : IntegrableOn (u k) (Icc s₀ t₀) :=
      (Lp.memLp (u k)).integrableOn_of_subset one_le_two Subset.rfl measure_Icc_lt_top.ne
    have hf_k := isCaratheodoryLipschitzOn_sigControlDrift N hs₀t₀ hu_k
    have hi₁ := intervalIntegrable_of_integrableOn_Icc (hf_k.integrableOn_comp (hξ_cont k))
      (left_mem_Icc.mpr hs₀t₀) ht ht.1
    have hi₂ := intervalIntegrable_of_integrableOn_Icc (hf_k.integrableOn_comp hη_cont)
      (left_mem_Icc.mpr hs₀t₀) ht ht.1
    have hdom := intervalIntegrable_of_integrableOn_Icc (hu_k.norm.const_mul (err k))
      (left_mem_Icc.mpr hs₀t₀) ht ht.1
    have hpt : ∀ᵐ r, r ∈ Ioc s₀ t →
        ‖sigControlDrift N (u k) r (ξ k r) - sigControlDrift N (u k) r (η r)‖ ≤ err k * ‖u k r‖ :=
      Eventually.of_forall fun r hr ↦ by
        rw [show sigControlDrift N (u k) r (ξ k r) - sigControlDrift N (u k) r (η r) =
          sigControlDrift N (u k) r (ξ k r - η r) by simp [sub_mul]]
        exact (norm_sigControlDrift_le N (u k) r _).trans
          (mul_le_mul_of_nonneg_right
            (le_csSup (hbdd_k k) (mem_image_of_mem _ ⟨hr.1.le, hr.2.trans ht.2⟩)) (norm_nonneg _))
    rw [← intervalIntegral.integral_sub hi₁ hi₂]
    calc ‖∫ r in s₀..t, (sigControlDrift N (u k) r (ξ k r) - sigControlDrift N (u k) r (η r))‖
      _ ≤ ∫ r in s₀..t, err k * ‖u k r‖ :=
          intervalIntegral.norm_integral_le_of_norm_le ht.1 hpt hdom
      _ = err k * ∫ r in s₀..t, ‖u k r‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ err k * (Real.sqrt (t₀ - s₀) * B_u) :=
          mul_le_mul_of_nonneg_left
            ((intervalIntegral_norm_le_sqrt_mul_lpNorm (left_mem_Icc.mpr hs₀t₀) ht ht.1
              (Lp.memLp (u k))).trans
              (mul_le_mul (Real.sqrt_le_sqrt (by linarith [ht.2])) (hu_norm k)
                lpNorm_nonneg (Real.sqrt_nonneg _)))
            (herr_nonneg k)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <| by
    simpa only [sub_zero] using squeeze_zero (fun _ ↦ norm_nonneg _) hbound_k
      (by simpa using herr_tend.mul_const (Real.sqrt (t₀ - s₀) * B_u))

private lemma tendsto_intervalIntegral_sigControlDrift_fixed {N : ℕ}
    {s₀ t₀ : ℝ} (hs₀t₀ : s₀ ≤ t₀)
    {u : ℕ → Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Icc s₀ t₀))}
    {u₀ : Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Icc s₀ t₀))}
    (hu : Tendsto (fun k ↦ toWeakSpace ℝ _ (u k)) atTop (𝓝 (toWeakSpace ℝ _ u₀)))
    {η : ℝ → TruncatedTensor ℝ ι N} (hη_cont : ContinuousOn η (Icc s₀ t₀))
    {t : ℝ} (ht : t ∈ Icc s₀ t₀) :
    Tendsto (fun k ↦ ∫ r in s₀..t, sigControlDrift N (u k) r (η r)) atTop
      (𝓝 (∫ r in s₀..t, sigControlDrift N u₀ r (η r))) := by
  classical
  let μ := volume.restrict (Icc s₀ t₀)
  have hu_int : ∀ k, IntegrableOn (u k) (Icc s₀ t₀) := fun k ↦
    (Lp.memLp (u k)).integrableOn_of_subset one_le_two Subset.rfl measure_Icc_lt_top.ne
  have hu₀_int : IntegrableOn u₀ (Icc s₀ t₀) :=
    (Lp.memLp u₀).integrableOn_of_subset one_le_two Subset.rfl measure_Icc_lt_top.ne
  let e := TruncatedTensor.coeffLinearIsometryEquiv ι N
  suffices hcoord : ∀ w : TruncatedTensor.WordIndex ι N,
      Tendsto (fun k ↦ e (∫ r in s₀..t, sigControlDrift N (u k) r (η r)) w) atTop
        (𝓝 (e (∫ r in s₀..t, sigControlDrift N u₀ r (η r)) w)) by
    have heuc : Tendsto (fun k ↦ e (∫ r in s₀..t, sigControlDrift N (u k) r (η r))) atTop
        (𝓝 (e (∫ r in s₀..t, sigControlDrift N u₀ r (η r)))) :=
      ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr hcoord)
    simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
      (e.symm.continuous.tendsto _).comp heuc
  intro w
  let Z : TruncatedTensor ℝ ι N := e.symm (EuclideanSpace.single w 1)
  have hZ_eval : ∀ X : TruncatedTensor ℝ ι N, e X w = ⟪Z, X⟫_ℝ := fun X ↦ by
    rw [← e.inner_map_map Z X, LinearIsometryEquiv.apply_symm_apply, PiLp.inner_apply,
      Fintype.sum_eq_single w (fun _ hw' ↦ by simp [hw'])]
    simp
  simp_rw [hZ_eval]
  let wfun : ℝ → EuclideanSpace ℝ ι := (Ioc s₀ t).indicator fun r ↦ sigDriftAdjoint N (η r) Z
  have hw_cont : ContinuousOn (fun r ↦ sigDriftAdjoint N (η r) Z) (Icc s₀ t₀) :=
    (continuous_sigDriftAdjoint N Z).comp_continuousOn hη_cont
  obtain ⟨M_w, hM_w⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  have _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hw_lp : MemLp wfun 2 μ :=
    MemLp.of_bound ((hw_cont.aestronglyMeasurable measurableSet_Icc).indicator measurableSet_Ioc)
      (max M_w 0) <| by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      dsimp only [wfun]
      by_cases hrt : r ∈ Ioc s₀ t
      · rw [indicator_of_mem hrt]; exact (hM_w r hr).trans (le_max_left _ _)
      · rw [indicator_of_notMem hrt, norm_zero]; exact le_max_right _ _
  have hpair_eq : ∀ {a : ℝ → EuclideanSpace ℝ ι} (ha : IntegrableOn a (Icc s₀ t₀)),
      ⟪Z, ∫ r in s₀..t, sigControlDrift N a r (η r)⟫_ℝ = ∫ r, ⟪hw_lp.toLp wfun r, a r⟫_ℝ ∂μ := by
    intro a ha
    have hsub : Ioc s₀ t ⊆ Icc s₀ t₀ := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hi_a : IntegrableOn (fun r ↦ sigControlDrift N a r (η r)) (Ioc s₀ t) :=
      IntegrableOn.mono_set
        ((isCaratheodoryLipschitzOn_sigControlDrift N hs₀t₀ ha).integrableOn_comp hη_cont) hsub
    rw [intervalIntegral.integral_of_le ht.1, ← integral_inner hi_a Z,
      ← Measure.restrict_restrict_of_subset hsub,
      ← integral_indicator (μ := μ) measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [hw_lp.coeFn_toLp] with r hwr
    rw [hwr]
    by_cases hrt : r ∈ Ioc s₀ t
    · simp only [wfun, indicator_of_mem hrt, sigControlDrift_apply,
        inner_sigControlDrift_eq_adjoint]
    · simp [wfun, hrt]
  simpa only [hpair_eq (hu_int _), hpair_eq hu₀_int] using
    tendsto_integral_inner_of_tendsto_toWeakSpace_lp hu (hw_lp.toLp wfun)

private lemma tendsto_intervalIntegral_sigControlDrift_of_uniform_and_weak {N : ℕ}
    {s₀ t₀ : ℝ} (hs₀t₀ : s₀ ≤ t₀)
    {u : ℕ → Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Icc s₀ t₀))}
    {u₀ : Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Icc s₀ t₀))}
    (hu : Tendsto (fun k ↦ toWeakSpace ℝ _ (u k)) atTop (𝓝 (toWeakSpace ℝ _ u₀)))
    {ξ : ℕ → ℝ → TruncatedTensor ℝ ι N} {η : ℝ → TruncatedTensor ℝ ι N}
    (hξ_cont : ∀ k, ContinuousOn (ξ k) (Icc s₀ t₀)) (hη_cont : ContinuousOn η (Icc s₀ t₀))
    (hunif : TendstoUniformlyOn ξ η atTop (Icc s₀ t₀)) {t : ℝ} (ht : t ∈ Icc s₀ t₀) :
    Tendsto (fun k ↦ ∫ r in s₀..t, sigControlDrift N (u k) r (ξ k r)) atTop
      (𝓝 (∫ r in s₀..t, sigControlDrift N u₀ r (η r))) := by
  obtain ⟨C_u, hC_u⟩ := bddAbove_norm_of_tendsto_toWeakSpace hu
  have hu_norm : ∀ k, lpNorm (u k) 2 (volume.restrict (Icc s₀ t₀)) ≤ max C_u 0 := fun k ↦ by
    rw [← toReal_eLpNorm, ← Lp.norm_def]
    exact (hC_u (mem_range_self k)).trans (le_max_left _ _)
  simpa only [sub_add_cancel, zero_add] using
    (tendsto_intervalIntegral_sigControlDrift_sub_zero hs₀t₀ hu_norm hξ_cont hη_cont hunif ht).add
      (tendsto_intervalIntegral_sigControlDrift_fixed hs₀t₀ hu hη_cont ht)

/-- **Weak-$L^2$ to uniform $C^0$ continuity of controlled signature flows.**
If `u : ℕ → Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Icc s₀ t₀))` converges weakly to `u₀`,
then `sigControlSol N (u n) s₀ t₀ g₀` converges uniformly on `Icc s₀ t₀` to
`sigControlSol N u₀ s₀ t₀ g₀`. -/
theorem tendstoUniformlyOn_sigControlSol_of_tendsto_toWeakSpace (N : ℕ) {s₀ t₀ : ℝ}
    {u : ℕ → Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Icc s₀ t₀))}
    {u₀ : Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Icc s₀ t₀))}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ u₀)))
    (g₀ : TruncatedTensor ℝ ι N) :
    TendstoUniformlyOn (fun n ↦ sigControlSol N (u n) s₀ t₀ g₀)
      (sigControlSol N u₀ s₀ t₀ g₀) atTop (Icc s₀ t₀) := by
  rcases le_or_gt s₀ t₀ with hs₀t₀ | hgt
  · let K := Icc s₀ t₀
    let μ := volume.restrict K
    let V := TruncatedTensor ℝ ι N
    let ξ (n : ℕ) : ℝ → V := sigControlSol N (u n) s₀ t₀ g₀
    let ξ₀ : ℝ → V := sigControlSol N u₀ s₀ t₀ g₀
    obtain ⟨C_u, hC_u⟩ := bddAbove_norm_of_tendsto_toWeakSpace hu
    let B_u : ℝ := max C_u 0
    have hB_u_nonneg : 0 ≤ B_u := le_max_right _ _
    have hu_lpNorm : ∀ n, lpNorm (u n) 2 μ ≤ B_u := fun n ↦ by
      rw [← toReal_eLpNorm, ← Lp.norm_def]
      exact (hC_u (mem_range_self n)).trans (le_max_left _ _)
    let M : ℝ := ‖g₀‖ * Real.exp (Real.sqrt (t₀ - s₀) * B_u)
    have hM_nonneg : 0 ≤ M := by positivity
    have hξ_bound : ∀ n, ∀ t ∈ K, ‖ξ n t‖ ≤ M := fun n t ht ↦
      (norm_sigControlSol_le_exp_l2 N hs₀t₀ (Lp.memLp (u n)) g₀ ht).trans
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (hu_lpNorm n) (Real.sqrt_nonneg _)))
          (norm_nonneg g₀))
    have hξ_holder : ∀ n, ∀ s ∈ K, ∀ t ∈ K,
        ‖ξ n t - ξ n s‖ ≤ M * B_u * Real.sqrt |t - s| := fun n s hs t ht ↦ by
      refine (norm_sigControlSol_sub_le_holder N hs₀t₀ (Lp.memLp (u n)) g₀ hs ht).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (hu_lpNorm n) (Real.sqrt_nonneg _)))
          (norm_nonneg g₀))
        (hu_lpNorm n) lpNorm_nonneg hM_nonneg
    -- Lift trajectories to `BoundedContinuousFunction K V` and apply Arzelà–Ascoli.
    let F (n : ℕ) : BoundedContinuousFunction K V :=
      BoundedContinuousFunction.mkOfCompact
        ⟨fun t : K ↦ ξ n t,
          (continuousOn_sigControlSol N (u n) s₀ t₀ g₀).comp_continuous
            continuous_subtype_val Subtype.prop⟩
    let F₀ : BoundedContinuousFunction K V :=
      BoundedContinuousFunction.mkOfCompact
        ⟨fun t : K ↦ ξ₀ t,
          (continuousOn_sigControlSol N u₀ s₀ t₀ g₀).comp_continuous
            continuous_subtype_val Subtype.prop⟩
    have hF_in_ball : ∀ (f : BoundedContinuousFunction K V) (x : K),
        f ∈ range F → f x ∈ Metric.closedBall (0 : V) M := by
      rintro _ x ⟨n, rfl⟩
      simpa [F, mem_closedBall_zero_iff] using hξ_bound n x.1 x.2
    have hF_equi : Equicontinuous ((↑) : range F → K → V) := by
      refine Metric.equicontinuous_of_continuity_modulus
        (fun d ↦ M * B_u * Real.sqrt |d|) ?_ _ ?_
      · have hcont : Continuous (fun d : ℝ ↦ M * B_u * Real.sqrt |d|) := by fun_prop
        simpa using hcont.tendsto 0
      · rintro x y ⟨_, n, rfl⟩
        simpa only [F, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
          dist_eq_norm, Subtype.dist_eq, Real.norm_eq_abs, abs_abs, abs_sub_comm] using
          hξ_holder n y.1 y.2 x.1 x.2
    have hK_compact : IsCompact (closure (range F)) :=
      BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : V) M)
        (isCompact_closedBall (0 : V) M) (range F) hF_in_ball hF_equi
    have hF_tendsto : Tendsto F atTop (𝓝 F₀) := by
      refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
      obtain ⟨η_bcf, -, ms, hms, hconv⟩ :=
        hK_compact.isSeqCompact (fun k ↦ subset_closure (mem_range_self (ns k)))
      refine ⟨ms, ?_⟩
      let φ : ℕ → ℕ := ns ∘ ms
      have hφ : Tendsto φ atTop atTop := hns.comp hms.tendsto_atTop
      let η : ℝ → V := IccExtend hs₀t₀ η_bcf.toContinuousMap
      have hη_cont : ContinuousOn η K := η_bcf.continuous.Icc_extend'.continuousOn
      have hunif_sub : TendstoUniformlyOn (fun k ↦ ξ (φ k)) η atTop K := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        filter_upwards [Metric.tendsto_nhds.mp hconv ε hε] with k hk t ht
        have hle := (BoundedContinuousFunction.dist_coe_le_dist (⟨t, ht⟩ : K)).trans_lt hk
        simpa only [F, φ, η, Function.comp_apply, BoundedContinuousFunction.mkOfCompact_apply,
          BoundedContinuousFunction.coe_toContinuousMap, ContinuousMap.coe_mk,
          IccExtend_of_mem hs₀t₀ _ ht, dist_comm] using hle
      have hη_sol : ∀ t ∈ K, η t = g₀ + ∫ r in s₀..t, sigControlDrift N u₀ r (η r) := by
        intro t ht
        have hpt_t : Tendsto (fun k ↦ ξ (φ k) t) atTop (𝓝 (η t)) := hunif_sub.tendsto_at ht
        have hu_sub : Tendsto (fun k ↦ toWeakSpace ℝ _ (u (φ k))) atTop
            (𝓝 (toWeakSpace ℝ _ u₀)) := hu.comp hφ
        have hint_tend := tendsto_intervalIntegral_sigControlDrift_of_uniform_and_weak hs₀t₀
          hu_sub (fun k ↦ continuousOn_sigControlSol N (u (φ k)) s₀ t₀ g₀) hη_cont hunif_sub ht
        have hrhs_tend : Tendsto
            (fun k ↦ g₀ + ∫ r in s₀..t, sigControlDrift N (u (φ k)) r (ξ (φ k) r)) atTop
            (𝓝 (g₀ + ∫ r in s₀..t, sigControlDrift N u₀ r (η r))) :=
          hint_tend.const_add g₀
        have heq_k : ∀ k, ξ (φ k) t =
            g₀ + ∫ r in s₀..t, sigControlDrift N (u (φ k)) r (ξ (φ k) r) := fun k ↦
          sigControlSol_eq_add_intervalIntegral N hs₀t₀
            ((Lp.memLp (u (φ k))).integrableOn_of_subset one_le_two Subset.rfl
              measure_Icc_lt_top.ne) g₀ t ht
        simp_rw [← heq_k] at hrhs_tend
        exact tendsto_nhds_unique hpt_t hrhs_tend
      have hη_eq : EqOn η ξ₀ K :=
        eqOn_sigControlSol_of_eq_add_intervalIntegral hs₀t₀
          ((Lp.memLp u₀).integrableOn_of_subset one_le_two Subset.rfl measure_Icc_lt_top.ne)
          hη_cont hη_sol
      have hbcf_eq : η_bcf = F₀ := BoundedContinuousFunction.ext fun ⟨t, ht⟩ ↦ by
        simpa only [F₀, η, BoundedContinuousFunction.mkOfCompact_apply,
          BoundedContinuousFunction.coe_toContinuousMap, ContinuousMap.coe_mk,
          IccExtend_of_mem hs₀t₀ _ ht] using hη_eq ht
      rwa [← hbcf_eq]
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hF_tendsto ε hε] with n hn t ht
    have hle := (BoundedContinuousFunction.dist_coe_le_dist (⟨t, ht⟩ : K)).trans_lt hn
    simpa only [F, F₀, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
      dist_comm] using hle
  · exact Metric.tendstoUniformlyOn_iff.mpr fun _ _ ↦
      Eventually.of_forall fun _ _ ht ↦ absurd (ht.1.trans ht.2) (not_le_of_gt hgt)

/-- Terminal-time continuity under weak-$L^2$ convergence: if `u n` converges weakly to `u₀` in
`Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Icc s₀ t₀))`, then the terminal signatures
`sigControlSol N (u n) s₀ t₀ g₀ t₀` converge to `sigControlSol N u₀ s₀ t₀ g₀ t₀`. -/
theorem tendsto_sigControlSol_of_tendsto_toWeakSpace (N : ℕ) {s₀ t₀ : ℝ}
    {u : ℕ → Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Icc s₀ t₀))}
    {u₀ : Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Icc s₀ t₀))}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ u₀)))
    (g₀ : TruncatedTensor ℝ ι N) :
    Tendsto (fun n ↦ sigControlSol N (u n) s₀ t₀ g₀ t₀) atTop
      (𝓝 (sigControlSol N u₀ s₀ t₀ g₀ t₀)) := by
  rcases le_or_gt s₀ t₀ with hs₀t₀ | hgt
  · exact (tendstoUniformlyOn_sigControlSol_of_tendsto_toWeakSpace N hu g₀).tendsto_at
      (right_mem_Icc.mpr hs₀t₀)
  · have hneg : ∀ a : ℝ → EuclideanSpace ℝ ι, ¬(s₀ ≤ t₀ ∧ IntegrableOn a (Icc s₀ t₀)) :=
      fun _ hc ↦ not_le_of_gt hgt hc.1
    simp only [sigControlSol_def, dite_eq_right (hneg _)]
    exact tendsto_const_nhds

end WeakStability

end RoughPath
