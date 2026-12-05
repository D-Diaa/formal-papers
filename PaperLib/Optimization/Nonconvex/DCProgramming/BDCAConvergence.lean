/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Nonconvex.DCProgramming.BDCA

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Convergence and Self-Adaptive Step Sizes for the Boosted DC Algorithm (BDCA)

Global subsequential convergence to DC critical points, square-summability of step increments,
self-adaptive trial step-size updates, and a non-degenerate 2D witness for the Boosted
Difference-of-Convex Algorithm (BDCA) on complete real Hilbert spaces.

In `namespace PaperLib.Optimization`:

## Main definitions

- `PaperLib.Optimization.selfAdaptiveTrialStep`: self-adaptive trial step-size update rule.
- `PaperLib.Optimization.IsSelfAdaptiveBDCA`: infinite self-adaptive BDCA run predicate.

## Main results

- **Descent & convergence**: `PaperLib.Optimization.IsBDCASequence.step_descent`,
  `PaperLib.Optimization.IsBDCASequence.antitone_obj`,
  `PaperLib.Optimization.IsBDCASequence.tendsto_obj`,
  `PaperLib.Optimization.IsBDCASequence.tendsto_obj_eq_of_mapClusterPt`,
  `PaperLib.Optimization.IsBDCASequence.tendsto_obj_eq_of_mapClusterPt_finDim`,
  `PaperLib.Optimization.IsBDCASequence.summable_norm_sub_sq`,
  `PaperLib.Optimization.IsBDCASequence.summable_lam_sq_mul_norm_sub_sq`,
  `PaperLib.Optimization.IsBDCASequence.summable_norm_succ_sub_sq`,
  `PaperLib.Optimization.IsBDCASequence.summable_norm_succ_sub_sq_of_le`,
  `PaperLib.Optimization.IsBDCASequence.isDCCritical_of_mapClusterPt`,
  `PaperLib.Optimization.IsBDCASequence.exists_subseq_tendsto_isDCCritical_of_isBounded_isClosed`,
  `PaperLib.Optimization.IsBDCASequence.exists_subseq_tendsto_isDCCritical_of_isCoercive`,
  `PaperLib.Optimization.IsBDCASequence.exists_subseq_tendsto_isDCCritical_of_univ`.
- **Self-adaptive trial step sizes**: `PaperLib.Optimization.selfAdaptiveTrialStep_pos`,
  `PaperLib.Optimization.IsSelfAdaptiveBDCA.lamBar_pos_and_lam_pos`,
  `PaperLib.Optimization.BDCAProgram.exists_selfAdaptiveBDCA`.

## References

- F. J. Aragón Artacho, R. M. T. Fleming, and P. T. Vuong, *Accelerating the DC algorithm for
  smooth functions*, Mathematical Programming, 2018 (online 2017),
  DOI `10.1007/s10107-017-1180-1`.
- H. A. Le Thi and T. Pham Dinh, *DC programming and DCA: thirty years of developments*,
  Mathematical Programming, 2018, DOI `10.1007/s10107-018-1235-y`.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer-Verlag, Berlin, 1998,
  DOI `10.1007/978-3-642-02431-3`.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, Springer, New York, 2006,
  DOI `10.1007/978-0-387-40065-5`.
-/

public section

open Filter Metric Set Topology
open PaperLib.Optimization.FirstOrder
open TauCeti (subdifferential)
open scoped InnerProductSpace

namespace PaperLib.Optimization

section Convergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {P : BDCAProgram H} {α β : ℝ} {lamBar : ℕ → ℝ} {x u y : ℕ → H} {lam : ℕ → ℝ}
  (hseq : IsBDCASequence P α β lamBar x u y lam)
include hseq
/-- Fundamental per-iteration descent inequality:
$\rho \|y_k - x_k\|^2 + \alpha \lambda_k^2 \|y_k - x_k\|^2 \le \varphi(x_k) - \varphi(x_{k+1})$. -/
theorem IsBDCASequence.step_descent (k : ℕ) :
    P.ρ * ‖y k - x k‖ ^ 2 + α * (lam k) ^ 2 * ‖y k - x k‖ ^ 2 ≤
      (P.obj (x k)).toReal - (P.obj (x (k + 1))).toReal := by
  have h1 := P.toReal_obj_subproblemMin_le (hseq.mem_U k) (hseq.mem_subdiff k)
  rw [← hseq.y_eq k] at h1
  have h2 := (hseq k).armijo
  linarith

/-- Monotonicity of objective values (Aragón Artacho–Fleming–Vuong 2018, Theorem 3):
the objective sequence $k \mapsto \varphi(x_k)$ is antitone. -/
theorem IsBDCASequence.antitone_obj : Antitone (fun k ↦ (P.obj (x k)).toReal) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hstep := hseq.step_descent k
  have hnn : 0 ≤ P.ρ * ‖y k - x k‖ ^ 2 + α * (lam k) ^ 2 * ‖y k - x k‖ ^ 2 := by
    positivity [P.ρ_pos.le, hseq.α_pos.le]
  linarith

/-- Convergence of objective values (Aragón Artacho–Fleming–Vuong 2018, Theorem 3):
the objective sequence $k \mapsto \varphi(x_k)$ converges to a finite limit
$L \in \mathbb{R}$. -/
theorem IsBDCASequence.tendsto_obj :
    ∃ L : ℝ, Tendsto (fun k ↦ (P.obj (x k)).toReal) atTop (𝓝 L) := by
  have hbdd : BddBelow (Set.range (fun k ↦ (P.obj (x k)).toReal)) :=
    ⟨(⨅ z : H, P.obj z).toReal, fun _ ⟨k, hk⟩ ↦ hk ▸ P.iInf_toReal_le (hseq.mem_U k)⟩
  exact ⟨_, tendsto_atTop_ciInf hseq.antitone_obj hbdd⟩

/-- Objective limit at a cluster point with continuous $h$ (Aragón Artacho–Fleming–Vuong 2018,
Theorem 3): at any cluster point $x^\star \in P.U$ where $z \mapsto (P.h(z)).\mathrm{toReal}$ is
continuous, the objective sequence converges to $\varphi(x^\star)$. -/
theorem IsBDCASequence.tendsto_obj_eq_of_mapClusterPt {xstar : H} (hxstar : xstar ∈ P.U)
    (hclust : MapClusterPt xstar atTop x)
    (hcont : ContinuousAt (fun z ↦ (P.h z).toReal) xstar) :
    Tendsto (fun k ↦ (P.obj (x k)).toReal) atTop (𝓝 (P.obj xstar).toReal) := by
  obtain ⟨L, hL⟩ := hseq.tendsto_obj
  have hcont_obj : ContinuousAt (fun z ↦ (P.obj z).toReal) xstar := by
    have hfun : (fun z ↦ (P.obj z).toReal) = (fun z ↦ (P.g z).toReal) - fun z ↦ (P.h z).toReal :=
      funext P.toReal_obj_eq_sub
    rw [hfun]
    exact (P.continuousAt_g_toReal hxstar).sub hcont
  have hcl : ClusterPt (P.obj xstar).toReal (𝓝 L) :=
    (hclust.continuousAt_comp hcont_obj).clusterPt.mono hL
  have heq : (P.obj xstar).toReal = L := eq_of_nhds_neBot hcl.neBot
  rwa [heq]

/-- Objective limit at a finite-dimensional cluster point (Aragón Artacho–Fleming–Vuong 2018,
Theorem 3): in finite dimensions, at any cluster point $x^\star \in P.U$, the objective sequence
converges to $\varphi(x^\star)$. -/
theorem IsBDCASequence.tendsto_obj_eq_of_mapClusterPt_finDim [FiniteDimensional ℝ H]
    {xstar : H} (hxstar : xstar ∈ P.U) (hclust : MapClusterPt xstar atTop x) :
    Tendsto (fun k ↦ (P.obj (x k)).toReal) atTop (𝓝 (P.obj xstar).toReal) :=
  hseq.tendsto_obj_eq_of_mapClusterPt hxstar hclust (P.continuousAt_h_toReal hxstar)

/-- Square-summability of DCA direction increments (Aragón Artacho–Fleming–Vuong 2018,
Theorem 3): $\sum_{k=0}^{\infty} \|y_k - x_k\|^2 < +\infty$. -/
theorem IsBDCASequence.summable_norm_sub_sq : Summable (fun k ↦ ‖y k - x k‖ ^ 2) := by
  have hsum : Summable (fun k ↦ P.ρ * ‖y k - x k‖ ^ 2) := by
    refine summable_of_sum_range_le (fun k ↦ mul_nonneg P.ρ_pos.le (sq_nonneg _))
      (c := (P.obj (x 0)).toReal - (⨅ z : H, P.obj z).toReal) fun N ↦ ?_
    have hterm : ∀ k : ℕ, P.ρ * ‖y k - x k‖ ^ 2 ≤
        (P.obj (x k)).toReal - (P.obj (x (k + 1))).toReal := fun k ↦ by
      have h := hseq.step_descent k
      have hnn : 0 ≤ α * (lam k) ^ 2 * ‖y k - x k‖ ^ 2 := by positivity [hseq.α_pos.le]
      linarith
    calc ∑ k ∈ Finset.range N, P.ρ * ‖y k - x k‖ ^ 2
        ≤ ∑ k ∈ Finset.range N, ((P.obj (x k)).toReal - (P.obj (x (k + 1))).toReal) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (P.obj (x 0)).toReal - (P.obj (x N)).toReal := Finset.sum_range_sub' _ N
      _ ≤ (P.obj (x 0)).toReal - (⨅ z : H, P.obj z).toReal :=
          sub_le_sub_left (P.iInf_toReal_le (hseq.mem_U N)) _
  exact (hsum.mul_left P.ρ⁻¹).congr fun k ↦ by field_simp [P.ρ_pos.ne']

/-- Square-summability of scaled step increments (Aragón Artacho–Fleming–Vuong 2018, Theorem 3):
$\sum_{k=0}^{\infty} \lambda_k^2 \|y_k - x_k\|^2 < +\infty$. -/
theorem IsBDCASequence.summable_lam_sq_mul_norm_sub_sq :
    Summable (fun k ↦ (lam k) ^ 2 * ‖y k - x k‖ ^ 2) := by
  have hsum : Summable (fun k ↦ α * ((lam k) ^ 2 * ‖y k - x k‖ ^ 2)) := by
    refine summable_of_sum_range_le (fun k ↦ by positivity [hseq.α_pos.le])
      (c := (P.obj (x 0)).toReal - (⨅ z : H, P.obj z).toReal) fun N ↦ ?_
    have hterm : ∀ k : ℕ, α * ((lam k) ^ 2 * ‖y k - x k‖ ^ 2) ≤
        (P.obj (x k)).toReal - (P.obj (x (k + 1))).toReal := fun k ↦ by
      have h := hseq.step_descent k
      have hnn : 0 ≤ P.ρ * ‖y k - x k‖ ^ 2 := mul_nonneg P.ρ_pos.le (sq_nonneg _)
      linarith
    calc ∑ k ∈ Finset.range N, α * ((lam k) ^ 2 * ‖y k - x k‖ ^ 2)
        ≤ ∑ k ∈ Finset.range N, ((P.obj (x k)).toReal - (P.obj (x (k + 1))).toReal) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (P.obj (x 0)).toReal - (P.obj (x N)).toReal := Finset.sum_range_sub' _ N
      _ ≤ (P.obj (x 0)).toReal - (⨅ z : H, P.obj z).toReal :=
          sub_le_sub_left (P.iInf_toReal_le (hseq.mem_U N)) _
  exact (hsum.mul_left α⁻¹).congr fun k ↦ by field_simp [hseq.α_pos.ne']

/-- Unconditional square-summability of iterate increments:
$\sum_{k=0}^{\infty} \|x_{k+1} - x_k\|^2 < +\infty$ without requiring an upper bound on
$\lambda_k$. -/
theorem IsBDCASequence.summable_norm_succ_sub_sq :
    Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    ((hseq.summable_norm_sub_sq.mul_left 2).add
      (hseq.summable_lam_sq_mul_norm_sub_sq.mul_left 2))
  have hdiff : x (k + 1) - x k = (1 + lam k) • (y k - x k) := by
    rw [hseq.x_succ_eq k]; module
  rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  nlinarith [sq_nonneg (1 - lam k), sq_nonneg ‖y k - x k‖]

/-- Bounded step-size increment bound (Aragón Artacho–Fleming–Vuong 2018, Theorem 3):
when $\lambda_k \le \lambda_{\max}$ for all $k$,
$\sum_{k=0}^{\infty} \|x_{k+1} - x_k\|^2 \le (1 + \lambda_{\max})^2 \sum_{k=0}^{\infty}
\|y_k - x_k\|^2$. -/
theorem IsBDCASequence.summable_norm_succ_sub_sq_of_le {lamMax : ℝ} (hlam : ∀ k, lam k ≤ lamMax) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) ∧
      ∑' k : ℕ, ‖x (k + 1) - x k‖ ^ 2 ≤ (1 + lamMax) ^ 2 * ∑' k : ℕ, ‖y k - x k‖ ^ 2 := by
  have hle : ∀ k : ℕ, ‖x (k + 1) - x k‖ ^ 2 ≤ (1 + lamMax) ^ 2 * ‖y k - x k‖ ^ 2 := fun k ↦ by
    have hdiff : x (k + 1) - x k = (1 + lam k) • (y k - x k) := by
      rw [hseq.x_succ_eq k]; module
    have hlam0 := hseq.lam_nonneg k
    have hlamk := hlam k
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) (by linarith) 2) (sq_nonneg _)
  have hsum := hseq.summable_norm_succ_sub_sq
  have hrhs := hseq.summable_norm_sub_sq.mul_left ((1 + lamMax) ^ 2)
  exact ⟨hsum, (hsum.tsum_le_tsum hle hrhs).trans_eq tsum_mul_left⟩

/-- Along any BDCA sequence, $\|y_k - x_k\| \to 0$. -/
theorem IsBDCASequence.tendsto_subproblem_diff_zero :
    Tendsto (fun k ↦ ‖y k - x k‖) atTop (𝓝 0) := by
  have hsq : Tendsto (fun k ↦ ‖y k - x k‖ ^ 2) atTop (𝓝 0) :=
    hseq.summable_norm_sub_sq.tendsto_atTop_zero
  have hcomp := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hcomp
  exact hcomp.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

/-- Cluster-point criticality (Aragón Artacho–Fleming–Vuong 2018, Theorem 3):
every cluster point $x^\star \in P.U$ of a BDCA sequence is a DC critical point of $(P.g, P.h)$. -/
theorem IsBDCASequence.isDCCritical_of_mapClusterPt {xstar : H} (hxstar : xstar ∈ P.U)
    (hclust : MapClusterPt xstar atTop x) : IsDCCritical P.g P.h xstar := by
  obtain ⟨φ, hφ_mono, hφ_tend⟩ := hclust.tendsto_subseq
  have hφ' : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 xstar) := hφ_tend
  have hdiff0 : Tendsto (fun k ↦ y (φ k) - x (φ k)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (hseq.tendsto_subproblem_diff_zero.comp hφ_mono.tendsto_atTop)
  have hy_tend : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 xstar) := by
    have heq : (fun k ↦ y (φ k)) = fun k ↦ x (φ k) + (y (φ k) - x (φ k)) := funext fun k ↦ by abel
    rw [heq]
    simpa only [add_zero] using hφ'.add hdiff0
  have hgrad_cont : ContinuousAt P.gradG xstar :=
    P.continuousOn_gradG.continuousAt (P.U_open.mem_nhds hxstar)
  have hu_tend : Tendsto (fun k ↦ u (φ k)) atTop (𝓝 (P.gradG xstar)) := by
    have heq : (fun k ↦ u (φ k)) = fun k ↦ P.gradG (y (φ k)) := funext fun k ↦ by
      rw [hseq.y_eq (φ k), P.gradG_subproblemMin]
    rw [heq]
    exact hgrad_cont.tendsto.comp hy_tend
  obtain ⟨vstar, hvstar⟩ := P.subdiff_h_nonempty xstar (P.h_ne_top_iff.mpr hxstar)
  refine P.isDCCritical_iff.mpr ⟨hxstar, ?_⟩
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) P.h_ne_bot
    (P.h_ne_top_iff.mpr hxstar)).mpr fun z hz ↦ ?_
  have hlim : Tendsto
      (fun k ↦ (P.h xstar).toReal + ⟪x (φ k) - xstar, vstar⟫_ℝ + ⟪z - x (φ k), u (φ k)⟫_ℝ)
      atTop (𝓝 ((P.h xstar).toReal + ⟪z - xstar, P.gradG xstar⟫_ℝ)) := by
    have h1 : Tendsto (fun k ↦ ⟪x (φ k) - xstar, vstar⟫_ℝ) atTop (𝓝 0) := by
      have hc : Tendsto (fun k ↦ ⟪x (φ k) - xstar, vstar⟫_ℝ) atTop
          (𝓝 ⟪xstar - xstar, vstar⟫_ℝ) :=
        (hφ'.sub tendsto_const_nhds).inner tendsto_const_nhds
      simpa only [sub_self, inner_zero_left (𝕜 := ℝ)] using hc
    have h2 : Tendsto (fun k ↦ ⟪z - x (φ k), u (φ k)⟫_ℝ) atTop
        (𝓝 ⟪z - xstar, P.gradG xstar⟫_ℝ) :=
      (tendsto_const_nhds.sub hφ').inner hu_tend
    simpa only [add_zero] using ((tendsto_const_nhds.add h1).add h2)
  refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
  have hk1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hvstar
    (P.h_ne_top_iff.mpr (hseq.mem_U (φ k)))
  have hk2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
    (hseq.mem_subdiff (φ k)) hz
  simp only [innerₗ_apply_apply] at hk1 hk2 ⊢
  linarith

/-- Finite-dimensional bounded closed sublevel convergence: on a finite-dimensional real Hilbert
space, if $\{z \in P.U \mid P.\mathrm{obj}(z) \le P.\mathrm{obj}(x_0)\}$ is bounded and closed,
then $\{x_k\}$ admits a subsequence converging to a DC critical point $x^\star \in P.U$. -/
theorem IsBDCASequence.exists_subseq_tendsto_isDCCritical_of_isBounded_isClosed
    [FiniteDimensional ℝ H]
    (hbdd : Bornology.IsBounded {z ∈ P.U | P.obj z ≤ P.obj (x 0)})
    (hclosed : IsClosed {z ∈ P.U | P.obj z ≤ P.obj (x 0)}) :
    ∃ xstar ∈ P.U, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (x ∘ φ) atTop (𝓝 xstar) ∧ IsDCCritical P.g P.h xstar ∧
      Tendsto (fun k ↦ (P.obj (x k)).toReal) atTop (𝓝 (P.obj xstar).toReal) := by
  let K : Set H := {z ∈ P.U | P.obj z ≤ P.obj (x 0)}
  have hK : IsCompact K := isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbdd⟩
  have hxK : ∀ k : ℕ, x k ∈ K := fun k ↦ by
    refine ⟨hseq.mem_U k, ?_⟩
    rw [P.obj_eq_coe_of_mem (hseq.mem_U k), P.obj_eq_coe_of_mem (hseq.mem_U 0),
      EReal.coe_le_coe_iff, ← P.toReal_obj_of_mem (hseq.mem_U k),
      ← P.toReal_obj_of_mem (hseq.mem_U 0)]
    exact hseq.antitone_obj (Nat.zero_le k)
  obtain ⟨xstar, hxstar_K, φ, hφ_mono, hφ_tend⟩ := hK.tendsto_subseq hxK
  have hxstar_U : xstar ∈ P.U := hxstar_K.1
  have hclust : MapClusterPt xstar atTop x :=
    hφ_tend.mapClusterPt.of_comp hφ_mono.tendsto_atTop
  exact ⟨xstar, hxstar_U, φ, hφ_mono, hφ_tend,
    hseq.isDCCritical_of_mapClusterPt hxstar_U hclust,
    hseq.tendsto_obj_eq_of_mapClusterPt_finDim hxstar_U hclust⟩

/-- Finite-dimensional coercive sublevel convergence: on a finite-dimensional space, if `P.obj` is
coercive and $\{z \in P.U \mid P.\mathrm{obj}(z) \le P.\mathrm{obj}(x_0)\}$ is closed, then
$\{x_k\}$ admits a subsequence converging to a DC critical point $x^\star \in P.U$. -/
theorem IsBDCASequence.exists_subseq_tendsto_isDCCritical_of_isCoercive [FiniteDimensional ℝ H]
    (hcoer : VariationalAnalysis.IsCoercive P.obj)
    (hclosed : IsClosed {z ∈ P.U | P.obj z ≤ P.obj (x 0)}) :
    ∃ xstar ∈ P.U, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (x ∘ φ) atTop (𝓝 xstar) ∧ IsDCCritical P.g P.h xstar ∧
      Tendsto (fun k ↦ (P.obj (x k)).toReal) atTop (𝓝 (P.obj xstar).toReal) := by
  obtain ⟨R, hR⟩ := VariationalAnalysis.isCoercive_iff_forall_exists.mp hcoer
    ((P.obj (x 0)).toReal + 1)
  have hsub : {z ∈ P.U | P.obj z ≤ P.obj (x 0)} ⊆ Metric.closedBall (0 : H) (max R 0) :=
    fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra! hgt
      have h1 := hR z ((le_max_left R 0).trans hgt.le)
      have h2 := hz.2
      rw [P.obj_eq_coe_of_mem (hseq.mem_U 0), ← P.toReal_obj_of_mem (hseq.mem_U 0)] at h2
      have h3 := h1.trans h2
      rw [EReal.coe_le_coe_iff] at h3
      linarith
  exact hseq.exists_subseq_tendsto_isDCCritical_of_isBounded_isClosed
    (isBounded_closedBall.subset hsub) hclosed

/-- Global finite-dimensional coercive convergence (Aragón Artacho–Fleming–Vuong 2018, Theorem 3):
when `P.U = Set.univ` in finite dimension and $z \mapsto (P.\mathrm{obj}(z)).\mathrm{toReal}$ is
coercive along `cocompact H`, closedness and boundedness of the sublevel hold automatically. -/
theorem IsBDCASequence.exists_subseq_tendsto_isDCCritical_of_univ [FiniteDimensional ℝ H]
    (hU : P.U = Set.univ) (hcoer : Tendsto (fun z ↦ (P.obj z).toReal) (cocompact H) atTop) :
    ∃ xstar ∈ P.U, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (x ∘ φ) atTop (𝓝 xstar) ∧ IsDCCritical P.g P.h xstar ∧
      Tendsto (fun k ↦ (P.obj (x k)).toReal) atTop (𝓝 (P.obj xstar).toReal) := by
  have hcont : Continuous (fun z ↦ (P.obj z).toReal) := by
    have hfun : (fun z ↦ (P.obj z).toReal) = (fun z ↦ (P.g z).toReal) - fun z ↦ (P.h z).toReal :=
      funext P.toReal_obj_eq_sub
    rw [continuous_iff_continuousAt]
    intro z
    have hzU : z ∈ P.U := hU ▸ Set.mem_univ z
    rw [hfun]
    exact (P.continuousAt_g_toReal hzU).sub (P.continuousAt_h_toReal hzU)
  have hsub_eq : {z ∈ P.U | P.obj z ≤ P.obj (x 0)} =
      {z : H | (P.obj z).toReal ≤ (P.obj (x 0)).toReal} := by
    ext z
    have hzU : z ∈ P.U := hU ▸ Set.mem_univ z
    simp only [Set.mem_ofPred_eq, hzU, true_and]
    rw [P.obj_eq_coe_of_mem hzU, P.obj_eq_coe_of_mem (hseq.mem_U 0), EReal.coe_le_coe_iff]
    simp only [EReal.toReal_coe]
  have hclosed : IsClosed {z ∈ P.U | P.obj z ≤ P.obj (x 0)} := by
    rw [hsub_eq]
    exact isClosed_le hcont continuous_const
  obtain ⟨K, hK, hK_gt⟩ :=
    mem_cocompact.mp (hcoer.eventually (Filter.eventually_gt_atTop (P.obj (x 0)).toReal))
  have hbdd : Bornology.IsBounded {z ∈ P.U | P.obj z ≤ P.obj (x 0)} := by
    rw [hsub_eq]
    exact hK.isBounded.subset fun z hz ↦ by
      by_contra hzK
      exact not_le_of_gt (hK_gt hzK) hz
  exact hseq.exists_subseq_tendsto_isDCCritical_of_isBounded_isClosed hbdd hclosed

end Convergence

/-! ### 7. Self-Adaptive Trial Step Size -/

section SelfAdaptive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Self-adaptive trial step-size update rule returning $\gamma \lambda_1$ after two consecutive
non-backtracking acceptances and $\lambda_1$ otherwise. -/
@[expose] noncomputable def selfAdaptiveTrialStep (γ lamBar₀ lam₀ lamBar₁ lam₁ : ℝ) : ℝ :=
  by classical exact if lam₀ = lamBar₀ ∧ lam₁ = lamBar₁ then γ * lam₁ else lam₁

/-- Definitional unfolding of `selfAdaptiveTrialStep`. -/
theorem selfAdaptiveTrialStep_def (γ lamBar₀ lam₀ lamBar₁ lam₁ : ℝ) :
    selfAdaptiveTrialStep γ lamBar₀ lam₀ lamBar₁ lam₁ =
      (by classical exact if lam₀ = lamBar₀ ∧ lam₁ = lamBar₁ then γ * lam₁ else lam₁) := rfl

/-- Evaluation rule for `selfAdaptiveTrialStep`. -/
@[grind =] theorem selfAdaptiveTrialStep_apply (γ lamBar₀ lam₀ lamBar₁ lam₁ : ℝ) :
    selfAdaptiveTrialStep γ lamBar₀ lam₀ lamBar₁ lam₁ =
      (by classical exact if lam₀ = lamBar₀ ∧ lam₁ = lamBar₁ then γ * lam₁ else lam₁) := rfl

/-- Positivity preservation for `selfAdaptiveTrialStep` when $\gamma > 1$ and $\lambda_1 > 0$. -/
theorem selfAdaptiveTrialStep_pos {γ lamBar₀ lam₀ lamBar₁ lam₁ : ℝ} (hγ : 1 < γ)
    (hlam₁ : 0 < lam₁) : 0 < selfAdaptiveTrialStep γ lamBar₀ lam₀ lamBar₁ lam₁ := by
  rw [selfAdaptiveTrialStep_def]
  classical
  split_ifs
  · exact mul_pos (zero_lt_one.trans hγ) hlam₁
  · exact hlam₁

/-- Predicate characterizing an infinite self-adaptive BDCA run `(lamBar, x, u, y, lam)` with
$\bar{\lambda}_0 = 0$ and $\bar{\lambda}_1 > 0$. -/
@[expose] def IsSelfAdaptiveBDCA (P : BDCAProgram H) (α β γ : ℝ) (lamBar : ℕ → ℝ)
    (x u y : ℕ → H) (lam : ℕ → ℝ) : Prop :=
  0 < α ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 < γ ∧ lamBar 0 = 0 ∧ 0 < lamBar 1 ∧
    (∀ k : ℕ, lamBar (k + 2) =
      selfAdaptiveTrialStep γ (lamBar k) (lam k) (lamBar (k + 1)) (lam (k + 1))) ∧
    (∀ k : ℕ, x k ∈ P.U) ∧
    (∀ k : ℕ, u k ∈ subdifferential (innerₗ H) P.h (x k)) ∧
    (∀ k : ℕ, y k = P.subproblemMin (u k)) ∧
    (∀ k : ℕ, IsArmijoBacktrack P α β (lamBar k) (y k) (y k - x k) (lam k)) ∧
    (∀ k : ℕ, x (k + 1) = y k + lam k • (y k - x k))

section SelfAdaptiveAPI
variable {P : BDCAProgram H} {α β γ : ℝ} {lamBar : ℕ → ℝ} {x u y : ℕ → H} {lam : ℕ → ℝ}
  (h : IsSelfAdaptiveBDCA P α β γ lamBar x u y lam)
include h

/-- Positivity of both $\bar{\lambda}_k$ and $\lambda_k$ for all $k \ge 1$. -/
theorem IsSelfAdaptiveBDCA.lamBar_pos_and_lam_pos :
    ∀ ⦃k : ℕ⦄, 1 ≤ k → 0 < lamBar k ∧ 0 < lam k := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · exact absurd hk (by omega)
    · have hbar1 : 0 < lamBar 1 := h.2.2.2.2.1
      exact ⟨hbar1, (h.2.2.2.2.2.2.2.2.2.1 1).pos h.2.1.1 hbar1⟩
    · have hprev := ih (m + 1) (by omega) (by omega)
      have hbar : 0 < lamBar (m + 2) := by
        rw [h.2.2.2.2.2.1 m]
        exact selfAdaptiveTrialStep_pos h.2.2.1 hprev.2
      exact ⟨hbar, (h.2.2.2.2.2.2.2.2.2.1 (m + 2)).pos h.2.1.1 hbar⟩

/-- Nonnegativity of `lamBar k` for all $k \in \mathbb{N}$ along `IsSelfAdaptiveBDCA`. -/
theorem IsSelfAdaptiveBDCA.lamBar_nonneg (k : ℕ) : 0 ≤ lamBar k := by
  rcases k with _ | n
  · rw [h.2.2.2.1]
  · exact (h.lamBar_pos_and_lam_pos (Nat.succ_le_succ (Nat.zero_le n))).1.le

/-- Every `IsSelfAdaptiveBDCA` trajectory is an `IsBDCASequence`. -/
theorem IsSelfAdaptiveBDCA.isBDCASequence : IsBDCASequence P α β lamBar x u y lam := fun k ↦
  ⟨h.1, h.2.1, h.lamBar_nonneg k, h.2.2.2.2.2.2.1 k, h.2.2.2.2.2.2.2.1 k,
    h.2.2.2.2.2.2.2.2.1 k, h.2.2.2.2.2.2.2.2.2.2 k,
    h.2.2.2.2.2.2.1 (k + 1), Or.inr (h.2.2.2.2.2.2.2.2.2.1 k)⟩

end SelfAdaptiveAPI

private noncomputable def nextBDCAOneStep (P : BDCAProgram H) {α β : ℝ} (hα : 0 < α)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (x : {z : H // z ∈ P.U}) (b : {r : ℝ // 0 ≤ r}) :
    Σ' (u y : H) (lam : ℝ) (x' : {z : H // z ∈ P.U}),
      u ∈ subdifferential (innerₗ H) P.h x.1 ∧ y = P.subproblemMin u ∧
        IsArmijoBacktrack P α β b.1 y (y - x.1) lam ∧ x'.1 = y + lam • (y - x.1) := by
  classical
  have hu_ex := P.subdiff_h_nonempty x.1 (P.h_ne_top_iff.mpr x.2)
  let u : H := hu_ex.choose
  have hu : u ∈ subdifferential (innerₗ H) P.h x.1 := hu_ex.choose_spec
  let y : H := P.subproblemMin u
  have hlam_ex := P.exists_armijoBacktrack x.2 hu hα hβ b.2
  let lam : ℝ := hlam_ex.choose
  have hback : IsArmijoBacktrack P α β b.1 y (y - x.1) lam := hlam_ex.choose_spec
  exact ⟨u, y, lam, ⟨y + lam • (y - x.1), hback.mem_U⟩, hu, rfl, hback, rfl⟩

private structure SelfAdaptiveFrame (P : BDCAProgram H) (α β : ℝ) where
  x : {z : H // z ∈ P.U}
  b : {r : ℝ // 0 ≤ r}
  u : H
  y : H
  lam : ℝ
  x_next : {z : H // z ∈ P.U}
  hu : u ∈ subdifferential (innerₗ H) P.h x.1
  hy : y = P.subproblemMin u
  hback : IsArmijoBacktrack P α β b.1 y (y - x.1) lam
  hx_next : x_next.1 = y + lam • (y - x.1)

private noncomputable def mkFrame (P : BDCAProgram H) {α β : ℝ} (hα : 0 < α)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (x : {z : H // z ∈ P.U}) (b : {r : ℝ // 0 ≤ r}) :
    SelfAdaptiveFrame P α β :=
  let s := nextBDCAOneStep P hα hβ x b
  ⟨x, b, s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1,
    s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2⟩

/-- Existence of an infinite self-adaptive BDCA run starting from any $x_0 \in P.U$. -/
theorem BDCAProgram.exists_selfAdaptiveBDCA (P : BDCAProgram H) {x₀ : H} (hx₀ : x₀ ∈ P.U)
    {α β γ lamBar₁ : ℝ} (hα : 0 < α) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hγ : 1 < γ)
    (hlam₁ : 0 < lamBar₁) :
    ∃ (lamBar : ℕ → ℝ) (x u y : ℕ → H) (lam : ℕ → ℝ),
      x 0 = x₀ ∧ lamBar 1 = lamBar₁ ∧ IsSelfAdaptiveBDCA P α β γ lamBar x u y lam := by
  let f₀ : SelfAdaptiveFrame P α β := mkFrame P hα hβ ⟨x₀, hx₀⟩ ⟨0, le_rfl⟩
  let f₁ : SelfAdaptiveFrame P α β := mkFrame P hα hβ f₀.x_next ⟨lamBar₁, hlam₁.le⟩
  let stepPair : SelfAdaptiveFrame P α β × SelfAdaptiveFrame P α β →
      SelfAdaptiveFrame P α β × SelfAdaptiveFrame P α β := fun ⟨p, q⟩ ↦
    let b' : ℝ := selfAdaptiveTrialStep γ p.b.1 p.lam q.b.1 q.lam
    have hb' : 0 ≤ b' := by
      dsimp only [b']
      rw [selfAdaptiveTrialStep_def]
      classical
      split_ifs
      · exact mul_nonneg (zero_lt_one.trans hγ).le (q.hback.nonneg hβ.1 q.b.2)
      · exact q.hback.nonneg hβ.1 q.b.2
    ⟨q, mkFrame P hα hβ q.x_next ⟨b', hb'⟩⟩
  let pairSeq : ℕ → SelfAdaptiveFrame P α β × SelfAdaptiveFrame P α β :=
    Nat.rec ⟨f₀, f₁⟩ (fun _ pq ↦ stepPair pq)
  have hshift : ∀ k : ℕ, (pairSeq (k + 1)).1 = (pairSeq k).2 := fun _ ↦ rfl
  let lamBar : ℕ → ℝ := fun k ↦ (pairSeq k).1.b.1
  let x : ℕ → H := fun k ↦ (pairSeq k).1.x.1
  let u : ℕ → H := fun k ↦ (pairSeq k).1.u
  let y : ℕ → H := fun k ↦ (pairSeq k).1.y
  let lam : ℕ → ℝ := fun k ↦ (pairSeq k).1.lam
  refine ⟨lamBar, x, u, y, lam, rfl, rfl, hα, hβ, hγ, rfl, hlam₁, ?_,
    fun k ↦ (pairSeq k).1.x.2, fun k ↦ (pairSeq k).1.hu, fun k ↦ (pairSeq k).1.hy,
    fun k ↦ (pairSeq k).1.hback, ?_⟩
  · intro k
    change (pairSeq (k + 2)).1.b.1 = _
    rw [hshift (k + 1)]
    rfl
  · intro k
    have hx_link : (pairSeq (k + 1)).1.x = (pairSeq k).1.x_next := by
      rw [hshift k]
      induction k with
      | zero => rfl
      | succ m _ => rfl
    change (pairSeq (k + 1)).1.x.1 = _
    rw [hx_link]
    exact (pairSeq k).1.hx_next

end SelfAdaptive

/-! ### 8. Non-Degenerate 2D Witness -/

section Witness

private lemma convexOn_abs_coord0_bdca :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
    _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

private lemma strongConvexOn_norm_sq_one :
    StrongConvexOn Set.univ (1 : ℝ) (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h1 : ‖a • x + b • y‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
    ring
  have h2 : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [h1, norm_sub_sq_real]
    linear_combination (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * hab.symm
  have hnn : 0 ≤ a * b * ‖x - y‖ ^ 2 := by positivity
  linarith

private lemma strongConvexOn_half_norm_sq_add_abs_one :
    StrongConvexOn Set.univ (1 : ℝ)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + |x 0|) := by
  rw [strongConvexOn_iff_convex]
  convert convexOn_abs_coord0_bdca using 1
  ext x
  ring

private lemma eucl2_inner_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [Real.inner_apply]

private lemma eucl2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private def witnessE0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)

private lemma witnessE0_coord : witnessE0 0 = 1 ∧ witnessE0 1 = 0 := by simp [witnessE0]

private lemma hasGradientAt_norm_sq_bdca (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) ((2 : ℝ) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt using 1
  ext v; simp [two_smul]

/-- Concrete 2D nonsmooth BDCA program on `EuclideanSpace ℝ (Fin 2)` with
$g(x) = \|x\|^2$, $h(x) = \frac{1}{2}\|x\|^2 + |x_0|$, $U = \mathbb{R}^2$, and $\rho = 1$. -/
private noncomputable def bdcaWitnessProgram : BDCAProgram (EuclideanSpace ℝ (Fin 2)) :=
  BDCAProgram.ofRealFinDim
    (fun x ↦ ‖x‖ ^ 2)
    (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + |x 0|)
    zero_lt_one
    (by exact strongConvexOn_norm_sq_one)
    (by exact strongConvexOn_half_norm_sq_add_abs_one)
    (by exact contDiff_norm_sq ℝ)
    ⟨-(1 / 2 : ℝ), by
      rintro _ ⟨x, rfl⟩
      dsimp only [Pi.sub_apply]
      rw [eucl2_norm_sq]
      have hsq : |x 0| ^ 2 = x 0 ^ 2 := sq_abs (x 0)
      nlinarith [sq_nonneg (|x 0| - 1), sq_nonneg (x 1)]⟩

private lemma bdcaWitnessProgram_g :
    bdcaWitnessProgram.g = fun x : EuclideanSpace ℝ (Fin 2) ↦ ((‖x‖ ^ 2 : ℝ) : EReal) := rfl

private lemma bdcaWitnessProgram_h :
    bdcaWitnessProgram.h =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 + |x 0| : ℝ) : EReal) := rfl

private lemma bdcaWitnessProgram_U : bdcaWitnessProgram.U = Set.univ := rfl

private lemma bdcaWitnessProgram_ρ : bdcaWitnessProgram.ρ = 1 := rfl

/-- Exact gradient of `bdcaWitnessProgram.g`: $\nabla g(x) = 2x$. -/
private lemma bdcaWitnessProgram_gradG (x : EuclideanSpace ℝ (Fin 2)) :
    bdcaWitnessProgram.gradG x = (2 : ℝ) • x := by
  have hg : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (bdcaWitnessProgram.g z).toReal) =
      fun z ↦ ‖z‖ ^ 2 := funext fun z ↦ by rw [bdcaWitnessProgram_g, EReal.toReal_coe]
  rw [BDCAProgram.gradG_def, hg]
  exact (hasGradientAt_norm_sq_bdca x).gradient

/-- On `bdcaWitnessProgram`, starting at $x_0 = (\frac{1}{2}, 0)$ with subgradient
$u_0 = (\frac{3}{2}, 0) \in \partial h(x_0)$ gives $y_0 = (\frac{3}{4}, 0)$, nonzero boosted
direction $d_0 = (\frac{1}{4}, 0)$, the BDCA descent bounds, and a single
Armijo-accepted BDCA step ($\alpha = \frac{1}{4}, \beta = \frac{1}{2}, \bar{\lambda} = 1$)
landing directly on the global DC minimizer $e_0 = (1, 0)$. -/
private lemma bdcaWitnessProgram_step_to_minimizer :
    let e₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
    let x₀ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀
    let u₀ : EuclideanSpace ℝ (Fin 2) := (3 / 2 : ℝ) • e₀
    let y₀ : EuclideanSpace ℝ (Fin 2) := (3 / 4 : ℝ) • e₀
    let d₀ : EuclideanSpace ℝ (Fin 2) := y₀ - x₀
    u₀ ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) bdcaWitnessProgram.h x₀ ∧
    bdcaWitnessProgram.subproblemMin u₀ = y₀ ∧
    d₀ ≠ 0 ∧
    (bdcaWitnessProgram.obj y₀).toReal ≤
      (bdcaWitnessProgram.obj x₀).toReal - bdcaWitnessProgram.ρ * ‖d₀‖ ^ 2 ∧
    rightDirectionalDeriv (fun z ↦ (bdcaWitnessProgram.obj z).toReal) y₀ d₀ =
      -(1 / 16 : ℝ) ∧
    (∀ lam ∈ Set.Icc (0 : ℝ) 1,
      y₀ + lam • d₀ ∈ bdcaWitnessProgram.U ∧
      (bdcaWitnessProgram.obj (y₀ + lam • d₀)).toReal ≤
        (bdcaWitnessProgram.obj y₀).toReal - (1 / 4 : ℝ) * lam ^ 2 * ‖d₀‖ ^ 2) ∧
    IsBDCAStep bdcaWitnessProgram (1 / 4) (1 / 2) 1 x₀ u₀ y₀ 1 e₀ ∧
    IsDCMinimizer bdcaWitnessProgram.g bdcaWitnessProgram.h e₀ := by
  dsimp only
  set x₀ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • witnessE0
  set u₀ : EuclideanSpace ℝ (Fin 2) := (3 / 2 : ℝ) • witnessE0
  set y₀ : EuclideanSpace ℝ (Fin 2) := (3 / 4 : ℝ) • witnessE0
  set d₀ : EuclideanSpace ℝ (Fin 2) := y₀ - x₀
  have hu₀ : u₀ ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      bdcaWitnessProgram.h x₀ := by
    rw [bdcaWitnessProgram_h, TauCeti.mem_subdifferential_coe_iff]
    intro z
    rw [innerₗ_apply_apply, eucl2_inner_apply, eucl2_norm_sq, eucl2_norm_sq]
    simp only [x₀, u₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      witnessE0_coord.1, witnessE0_coord.2, mul_one, mul_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have hle : z 0 ≤ |z 0| := le_abs_self (z 0)
    nlinarith [sq_nonneg (z 0 - 1 / 2), sq_nonneg (z 1)]
  have hy₀ : bdcaWitnessProgram.subproblemMin u₀ = y₀ := by
    rw [BDCAProgram.subproblemMin_eq_iff]
    refine ⟨Set.mem_univ y₀, ?_⟩
    rw [bdcaWitnessProgram_gradG]
    dsimp only [y₀, u₀]
    module
  have hd₀_eq : d₀ = (1 / 4 : ℝ) • witnessE0 := by dsimp only [d₀, y₀, x₀]; module
  have hd₀_ne : d₀ ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    simp [hd₀_eq, witnessE0_coord.1] at h
  have hobj_val (c : ℝ) (hc : 0 ≤ c) :
      (bdcaWitnessProgram.obj (c • witnessE0)).toReal = c ^ 2 / 2 - c := by
    rw [BDCAProgram.obj_apply, bdcaWitnessProgram_g, bdcaWitnessProgram_h, erealDcObj_coe_coe,
      EReal.toReal_coe, eucl2_norm_sq]
    simp only [PiLp.smul_apply, smul_eq_mul, witnessE0_coord.1, witnessE0_coord.2,
      mul_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      abs_of_nonneg hc]
    ring
  have hnorm_d : ‖d₀‖ ^ 2 = 1 / 16 := by
    rw [hd₀_eq, eucl2_norm_sq]
    simp [witnessE0_coord.1, witnessE0_coord.2]
    norm_num
  have hdesc : (bdcaWitnessProgram.obj y₀).toReal ≤
      (bdcaWitnessProgram.obj x₀).toReal - bdcaWitnessProgram.ρ * ‖d₀‖ ^ 2 := by
    rw [show y₀ = (3 / 4 : ℝ) • witnessE0 from rfl,
      show x₀ = (1 / 2 : ℝ) • witnessE0 from rfl,
      hobj_val (3 / 4) (by norm_num), hobj_val (1 / 2) (by norm_num),
      bdcaWitnessProgram_ρ, hnorm_d]
    norm_num
  have hdir : rightDirectionalDeriv (fun z ↦ (bdcaWitnessProgram.obj z).toReal) y₀ d₀ =
      -(1 / 16 : ℝ) := by
    refine rightDirectionalDeriv_eq_of_tendsto ?_
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        ((bdcaWitnessProgram.obj (y₀ + t • d₀)).toReal -
          (bdcaWitnessProgram.obj y₀).toReal) / t = t / 32 - 1 / 16 := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hsum : y₀ + t • d₀ = (3 / 4 + t / 4) • witnessE0 := by
        dsimp only [y₀]; rw [hd₀_eq]; module
      rw [hsum, show y₀ = (3 / 4 : ℝ) • witnessE0 from rfl,
        hobj_val (3 / 4 + t / 4) (by linarith), hobj_val (3 / 4) (by norm_num)]
      field_simp [ht.ne']; ring
    have hlin : Tendsto (fun t : ℝ ↦ t / 32 - 1 / 16) (𝓝[>] 0) (𝓝 (-(1 / 16 : ℝ))) := by
      have hc := ((by fun_prop : Continuous fun t : ℝ ↦ t / 32 - 1 / 16).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using hc
    exact hlin.congr' (hev.mono fun _ h ↦ h.symm)
  have harm : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      y₀ + lam • d₀ ∈ bdcaWitnessProgram.U ∧
      (bdcaWitnessProgram.obj (y₀ + lam • d₀)).toReal ≤
        (bdcaWitnessProgram.obj y₀).toReal - (1 / 4 : ℝ) * lam ^ 2 * ‖d₀‖ ^ 2 := by
    rintro lam ⟨hlam0, hlam1⟩
    refine ⟨Set.mem_univ _, ?_⟩
    have hsum : y₀ + lam • d₀ = (3 / 4 + lam / 4) • witnessE0 := by
      dsimp only [y₀]; rw [hd₀_eq]; module
    rw [hsum, show y₀ = (3 / 4 : ℝ) • witnessE0 from rfl,
      hobj_val (3 / 4 + lam / 4) (by linarith), hobj_val (3 / 4) (by norm_num), hnorm_d]
    nlinarith [mul_le_mul_of_nonneg_left hlam1 hlam0]
  have hback : IsArmijoBacktrack bdcaWitnessProgram (1 / 4) (1 / 2) 1 y₀ d₀ 1 := by
    refine ⟨0, by norm_num, (harm 1 (by simp)).1, (harm 1 (by simp)).2, fun j hj ↦ by omega⟩
  have hstep : IsBDCAStep bdcaWitnessProgram (1 / 4) (1 / 2) 1 x₀ u₀ y₀ 1 witnessE0 := by
    have heq : witnessE0 = y₀ + (1 : ℝ) • d₀ := by dsimp only [d₀, y₀, x₀]; module
    rw [heq]
    exact ⟨by norm_num, ⟨by norm_num, by norm_num⟩, zero_le_one, Set.mem_univ x₀, hu₀,
      hy₀.symm, rfl, Set.mem_univ _, Or.inr hback⟩
  have hmin : IsDCMinimizer bdcaWitnessProgram.g bdcaWitnessProgram.h witnessE0 := by
    have he0 : erealDcObj bdcaWitnessProgram.g bdcaWitnessProgram.h witnessE0 =
        ((-(1 / 2 : ℝ) : ℝ) : EReal) := by
      rw [bdcaWitnessProgram_g, bdcaWitnessProgram_h, erealDcObj_coe_coe, eucl2_norm_sq,
        EReal.coe_eq_coe_iff]
      simp [witnessE0_coord.1, witnessE0_coord.2]
    refine ⟨he0 ▸ EReal.coe_ne_top _, he0 ▸ EReal.coe_ne_bot _, fun z ↦ ?_⟩
    rw [he0, bdcaWitnessProgram_g, bdcaWitnessProgram_h, erealDcObj_coe_coe, EReal.coe_le_coe_iff,
      eucl2_norm_sq]
    have hsq : |z 0| ^ 2 = z 0 ^ 2 := sq_abs (z 0)
    nlinarith [sq_nonneg (|z 0| - 1), sq_nonneg (z 1)]
  exact ⟨hu₀, hy₀, hd₀_ne, hdesc, hdir, harm, hstep, hmin⟩

end Witness

end PaperLib.Optimization
