/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Conic Conditional Gradient Method: Problem Structure, Smoothness Bounds, and KKT Certificates

Foundational theory for the Accelerated Generalized Conditional Gradient (AGCG) method
(Pieper and Walter, *SIAM J. Control Optim.* 59 (2021), 78–104) for composite convex minimization
`J(x) = F(K x) + N(x)` on a Banach dual space `X ≃ₗᵢ[ℝ] StrongDual ℝ V`, where `N` is a weak-`*`
lower semicontinuous coercive positively 1-homogeneous convex gauge, `K : X →ₗ[ℝ] Y` is
weak-`*`-to-norm continuous into a real Hilbert space `Y` with preadjoint `K_star : Y →L[ℝ] V`,
and `F : Y → ℝ` is convex, Fréchet differentiable with Hilbert gradient `gradF`, and bounded below.

## Main declarations

* `Optimization.agcgWeak`, `Optimization.agcgObj`, `Optimization.agcgSubObj`,
  `Optimization.IsAgcgOptimalWeights`, `Optimization.IsAgcgNonTerminatingSeq`: weak-`*` embedding,
  composite objective, conic finite-support subproblem objective, optimal active-set weights, and
  non-terminating AGCG trajectories.
* `Optimization.agcg_gauge_add_le`, `Optimization.agcg_gauge_sum_le`,
  `Optimization.agcgObj_le_agcgSubObj`, `Optimization.agcg_inner_preadjoint_sub`,
  `Optimization.agcg_dual_le_mul_gauge`, `Optimization.agcg_compact_convex_image`,
  `Optimization.agcg_lowerSemicontinuous_obj`: gauge subadditivity, conic majorization, preadjoint
  pairing, compact convex weak-`*` ball images, and weak-`*` lower semicontinuity.
* `Optimization.agcg_convex_lower`, `Optimization.agcg_descent_lemma`,
  `Optimization.agcg_strong_convex_lower`, `Optimization.agcg_bregman_strong_lower_of_small`:
  first-order convexity, Lipschitz gradient descent, strong monotonicity quadratic lower bound,
  and local-to-global Bregman strong convexity bound.
* `Optimization.agcg_kkt_eq_one_of_mem`, `Optimization.agcg_sum_weights_eq_dual`,
  `Optimization.agcg_isMinOn_of_termination`, `Optimization.agcg_minimizer_dual_cert`:
  active-atom KKT identity, total weight identity, global optimality upon termination, and
  dual-certificate characterization at global minimizers.
* `Optimization.agcg_exists_minimizer`: global minimizer attainment via Banach–Alaoglu compactness.
* `Optimization.agcg_termination_euclideanFin2_witness`: concrete 2D soft-thresholding witness on
  `EuclideanSpace ℝ (Fin 2)` certifying global optimality via `agcg_isMinOn_of_termination`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology BigOperators
open scoped InnerProductSpace NNReal

namespace Optimization

/-! ### Core definitions and elementary API -/

section Defs

variable {V X Y : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Canonical weak-`*` embedding of `X` into `WeakDual ℝ V` induced by an isometric dual
identification `e : X ≃ₗᵢ[ℝ] StrongDual ℝ V`. -/
def agcgWeak (e : X ≃ₗᵢ[ℝ] StrongDual ℝ V) (x : X) : WeakDual ℝ V := StrongDual.toWeakDual (e x)

theorem agcgWeak_def (e : X ≃ₗᵢ[ℝ] StrongDual ℝ V) (x : X) :
    agcgWeak e x = StrongDual.toWeakDual (e x) := rfl

@[simp, grind =]
theorem agcgWeak_apply (e : X ≃ₗᵢ[ℝ] StrongDual ℝ V) (x : X) (v : V) :
    agcgWeak e x v = e x v := rfl

/-- The weak-`*` embedding `agcgWeak e` is injective. -/
theorem agcgWeak_injective (e : X ≃ₗᵢ[ℝ] StrongDual ℝ V) : Function.Injective (agcgWeak e) :=
  StrongDual.toWeakDual.injective.comp e.injective

@[simp, grind =]
theorem agcgWeak_symm_apply (e : X ≃ₗᵢ[ℝ] StrongDual ℝ V) (x : X) :
    e.symm (WeakDual.toStrongDual (agcgWeak e x)) = x := by simp [agcgWeak]

@[simp, grind =]
theorem agcgWeak_apply_symm (e : X ≃ₗᵢ[ℝ] StrongDual ℝ V) (φ : WeakDual ℝ V) :
    agcgWeak e (e.symm (WeakDual.toStrongDual φ)) = φ := by simp [agcgWeak]

/-- Norm-bounded elements of `X` map into the corresponding weak-`*` closed ball in
`WeakDual ℝ V`. -/
theorem agcgWeak_mem_closedBall {e : X ≃ₗᵢ[ℝ] StrongDual ℝ V} {x : X} {R : ℝ} (hx : ‖x‖ ≤ R) :
    agcgWeak e x ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ V) R := by
  simpa [agcgWeak, Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hx

/-- Composite conic conditional-gradient objective `J(x) = F(K x) + N(x)`. -/
def agcgObj (F : Y → ℝ) (K : X →ₗ[ℝ] Y) (N : X → ℝ) (x : X) : ℝ := F (K x) + N x

theorem agcgObj_def (F : Y → ℝ) (K : X →ₗ[ℝ] Y) (N : X → ℝ) (x : X) :
    agcgObj F K N x = F (K x) + N x := rfl

/-- Conic finite-support subproblem objective `F(∑ u ∈ A, w u • K u) + ∑ u ∈ A, w u`. -/
def agcgSubObj (F : Y → ℝ) (K : X →ₗ[ℝ] Y) (A : Finset X) (w : X → ℝ) : ℝ :=
  F (∑ u ∈ A, w u • K u) + ∑ u ∈ A, w u

theorem agcgSubObj_def (F : Y → ℝ) (K : X →ₗ[ℝ] Y) (A : Finset X) (w : X → ℝ) :
    agcgSubObj F K A w = F (∑ u ∈ A, w u • K u) + ∑ u ∈ A, w u := rfl

/-- Optimal active-set weights `w` on `A`: strictly positive on `A`, zero off `A`, and minimizing
`agcgSubObj F K A` over all nonnegative weight functions on `A`. -/
def IsAgcgOptimalWeights (F : Y → ℝ) (K : X →ₗ[ℝ] Y) (A : Finset X) (w : X → ℝ) : Prop :=
  (∀ u ∈ A, 0 < w u) ∧ (∀ u ∉ A, w u = 0) ∧
    ∀ w' : X → ℝ, (∀ u ∈ A, 0 ≤ w' u) → agcgSubObj F K A w ≤ agcgSubObj F K A w'

theorem isAgcgOptimalWeights_def (F : Y → ℝ) (K : X →ₗ[ℝ] Y) (A : Finset X) (w : X → ℝ) :
    IsAgcgOptimalWeights F K A w ↔
      (∀ u ∈ A, 0 < w u) ∧ (∀ u ∉ A, w u = 0) ∧
        ∀ w' : X → ℝ, (∀ u ∈ A, 0 ≤ w' u) → agcgSubObj F K A w ≤ agcgSubObj F K A w' := Iff.rfl

@[simp, grind =]
theorem isAgcgOptimalWeights_iff {F : Y → ℝ} {K : X →ₗ[ℝ] Y} {A : Finset X} {w : X → ℝ} :
    IsAgcgOptimalWeights F K A w ↔
      (∀ u ∈ A, 0 < w u) ∧ (∀ u ∉ A, w u = 0) ∧
        ∀ w' : X → ℝ, (∀ u ∈ A, 0 ≤ w' u) → agcgSubObj F K A w ≤ agcgSubObj F K A w' := Iff.rfl

/-- Non-terminating trajectory `(A, w, uHat)` of the Accelerated Generalized Conditional Gradient
method. -/
def IsAgcgNonTerminatingSeq (e : X ≃ₗᵢ[ℝ] StrongDual ℝ V) (N : X → ℝ) (K : X →ₗ[ℝ] Y)
    (K_star : Y →L[ℝ] V) (F : Y → ℝ) (gradF : Y → Y)
    (A : ℕ → Finset X) (w : ℕ → X → ℝ) (uHat : ℕ → X) : Prop :=
  let _ := Classical.decEq X; let B : Set X := {x : X | N x ≤ 1}
  let x : ℕ → X := fun k ↦ ∑ u ∈ A k, w k u • u
  let q : ℕ → V := fun k ↦ -K_star (gradF (K (x k)))
  (∀ k, (A k : Set X) ⊆ B.extremePoints ℝ) ∧ (∀ k, IsAgcgOptimalWeights F K (A k) (w k)) ∧
  (∀ k, uHat k ∈ B.extremePoints ℝ) ∧ (∀ k, 1 < e (uHat k) (q k)) ∧
  (∀ k, ∀ u ∈ B, e u (q k) ≤ e (uHat k) (q k)) ∧ (∀ k, A (k + 1) ⊆ insert (uHat k) (A k)) ∧
  (∀ k, ∀ w' : X → ℝ, (∀ u ∈ insert (uHat k) (A k), 0 ≤ w' u) →
    agcgSubObj F K (A (k + 1)) (w (k + 1)) ≤ agcgSubObj F K (insert (uHat k) (A k)) w')

theorem isAgcgNonTerminatingSeq_def (e : X ≃ₗᵢ[ℝ] StrongDual ℝ V) (N : X → ℝ) (K : X →ₗ[ℝ] Y)
    (K_star : Y →L[ℝ] V) (F : Y → ℝ) (gradF : Y → Y)
    (A : ℕ → Finset X) (w : ℕ → X → ℝ) (uHat : ℕ → X) :
    IsAgcgNonTerminatingSeq e N K K_star F gradF A w uHat ↔
      let _ := Classical.decEq X; let B : Set X := {x : X | N x ≤ 1}
      let x : ℕ → X := fun k ↦ ∑ u ∈ A k, w k u • u
      let q : ℕ → V := fun k ↦ -K_star (gradF (K (x k)))
      (∀ k, (A k : Set X) ⊆ B.extremePoints ℝ) ∧ (∀ k, IsAgcgOptimalWeights F K (A k) (w k)) ∧
      (∀ k, uHat k ∈ B.extremePoints ℝ) ∧ (∀ k, 1 < e (uHat k) (q k)) ∧
      (∀ k, ∀ u ∈ B, e u (q k) ≤ e (uHat k) (q k)) ∧ (∀ k, A (k + 1) ⊆ insert (uHat k) (A k)) ∧
      (∀ k, ∀ w' : X → ℝ, (∀ u ∈ insert (uHat k) (A k), 0 ≤ w' u) →
        agcgSubObj F K (A (k + 1)) (w (k + 1)) ≤ agcgSubObj F K (insert (uHat k) (A k)) w') :=
  Iff.rfl

@[simp, grind =]
theorem isAgcgNonTerminatingSeq_iff {e : X ≃ₗᵢ[ℝ] StrongDual ℝ V} {N : X → ℝ} {K : X →ₗ[ℝ] Y}
    {K_star : Y →L[ℝ] V} {F : Y → ℝ} {gradF : Y → Y}
    {A : ℕ → Finset X} {w : ℕ → X → ℝ} {uHat : ℕ → X} :
    IsAgcgNonTerminatingSeq e N K K_star F gradF A w uHat ↔
      let _ := Classical.decEq X; let B : Set X := {x : X | N x ≤ 1}
      let x : ℕ → X := fun k ↦ ∑ u ∈ A k, w k u • u
      let q : ℕ → V := fun k ↦ -K_star (gradF (K (x k)))
      (∀ k, (A k : Set X) ⊆ B.extremePoints ℝ) ∧ (∀ k, IsAgcgOptimalWeights F K (A k) (w k)) ∧
      (∀ k, uHat k ∈ B.extremePoints ℝ) ∧ (∀ k, 1 < e (uHat k) (q k)) ∧
      (∀ k, ∀ u ∈ B, e u (q k) ≤ e (uHat k) (q k)) ∧ (∀ k, A (k + 1) ⊆ insert (uHat k) (A k)) ∧
      (∀ k, ∀ w' : X → ℝ, (∀ u ∈ insert (uHat k) (A k), 0 ≤ w' u) →
        agcgSubObj F K (A (k + 1)) (w (k + 1)) ≤ agcgSubObj F K (insert (uHat k) (A k)) w') :=
  Iff.rfl

end Defs

/-! ### Gauge subadditivity, preadjoint pairing, and weak-`*` compactness -/

section GaugeAndDuality

variable {V X Y : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Subadditivity of a convex, positively 1-homogeneous functional `N` on `X`. -/
theorem agcg_gauge_add_le {N : X → ℝ} (hN_conv : ConvexOn ℝ Set.univ N)
    (hN_hom : ∀ t : ℝ, 0 ≤ t → ∀ x, N (t • x) = t * N x) (x y : X) :
    N (x + y) ≤ N x + N y := by
  have h1 : x + y = (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by module
  rw [h1, hN_hom 2 (by norm_num)]
  have h2 := hN_conv.2 (mem_univ x) (mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h2; linarith

/-- Finite-sum triangle inequality for a convex, positively 1-homogeneous functional `N`. -/
theorem agcg_gauge_sum_le {ι : Type*} {N : X → ℝ} (hN_conv : ConvexOn ℝ Set.univ N)
    (hN_hom : ∀ t : ℝ, 0 ≤ t → ∀ x, N (t • x) = t * N x) (s : Finset ι) (f : ι → X) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hN_hom 0 le_rfl (0 : X)).le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (agcg_gauge_add_le hN_conv hN_hom _ _).trans (by linarith)

/-- For nonnegative weights `w` on `A ⊆ {x | N x ≤ 1}`, the conic subproblem objective majorizes
the composite objective `agcgObj F K N` at `∑ u ∈ A, w u • u`. -/
theorem agcgObj_le_agcgSubObj {N : X → ℝ} {K : X →ₗ[ℝ] Y} {F : Y → ℝ}
    (hN_conv : ConvexOn ℝ Set.univ N) (hN_hom : ∀ t : ℝ, 0 ≤ t → ∀ x, N (t • x) = t * N x)
    {A : Finset X} {w : X → ℝ} (hA : (A : Set X) ⊆ {x : X | N x ≤ 1}) (hw : ∀ u ∈ A, 0 ≤ w u) :
    agcgObj F K N (∑ u ∈ A, w u • u) ≤ agcgSubObj F K A w := by
  rw [agcgObj_def, agcgSubObj_def, map_sum,
    Finset.sum_congr rfl fun u _ ↦ map_smul K (w u) u]; gcongr
  refine (agcg_gauge_sum_le hN_conv hN_hom A (fun u ↦ w u • u)).trans
    (Finset.sum_le_sum fun u hu ↦ ?_)
  rw [hN_hom (w u) (hw u hu) u]; have hNu : N u ≤ 1 := hA hu; nlinarith [hw u hu]

/-- Preadjoint identity expressing `⟪g, K x₂ - K x₁⟫_ℝ` as a difference of dual pairings with
`-K_star g`. -/
theorem agcg_inner_preadjoint_sub {e : X ≃ₗᵢ[ℝ] StrongDual ℝ V}
    {K : X →ₗ[ℝ] Y} {K_star : Y →L[ℝ] V}
    (hK_adj : ∀ x y, ⟪K x, y⟫_ℝ = e x (K_star y)) (g : Y) (x₁ x₂ : X) :
    ⟪g, K x₂ - K x₁⟫_ℝ = e x₁ (-K_star g) - e x₂ (-K_star g) := by
  rw [real_inner_comm, ← map_sub, hK_adj, map_sub, FunLike.coe_sub, Pi.sub_apply]
  simp only [map_neg]; ring

/-- Polar gauge inequality: if `e u q ≤ M` on `{x | N x ≤ 1}`, then `e x q ≤ M * N x` for all
`x : X`. -/
theorem agcg_dual_le_mul_gauge {e : X ≃ₗᵢ[ℝ] StrongDual ℝ V} {N : X → ℝ}
    (hN_nn : ∀ x, 0 ≤ N x) (hN_hom : ∀ t : ℝ, 0 ≤ t → ∀ x, N (t • x) = t * N x)
    (hN_coer : ∃ c > 0, ∀ x, c * ‖x‖ ≤ N x)
    {q : V} {M : ℝ} (hM : ∀ u ∈ {x : X | N x ≤ 1}, e u q ≤ M) (x : X) :
    e x q ≤ M * N x := by
  rcases eq_or_lt_of_le (hN_nn x) with h0 | hpos
  · obtain ⟨c, hc, hcoer⟩ := hN_coer
    have hx0 : x = 0 := norm_le_zero_iff.1 (by nlinarith [hcoer x])
    rw [← h0, hx0, map_zero, mul_zero]; simp
  · have hmem : (N x)⁻¹ • x ∈ {z : X | N z ≤ 1} := by
      change N ((N x)⁻¹ • x) ≤ 1
      rw [hN_hom (N x)⁻¹ (inv_nonneg.2 hpos.le) x, inv_mul_cancel₀ hpos.ne']
    have hle := hM _ hmem
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hle
    simpa [mul_inv_cancel_left₀ hpos.ne', mul_comm] using mul_le_mul_of_nonneg_left hle hpos.le

/-- The forward image under `K` of any weak-`*` closed ball in `WeakDual ℝ V` is compact and
convex in `Y`. -/
theorem agcg_compact_convex_image {e : X ≃ₗᵢ[ℝ] StrongDual ℝ V} {K : X →ₗ[ℝ] Y}
    (hK_cont : Continuous (fun φ : WeakDual ℝ V ↦ K (e.symm (WeakDual.toStrongDual φ)))) (R : ℝ) :
    IsCompact ((fun φ : WeakDual ℝ V ↦ K (e.symm (WeakDual.toStrongDual φ))) ''
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ V) R)) ∧
    Convex ℝ ((fun φ : WeakDual ℝ V ↦ K (e.symm (WeakDual.toStrongDual φ))) ''
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ V) R)) := by
  refine ⟨(WeakDual.isCompact_closedBall 0 R).image hK_cont, ?_⟩
  let Lmap : WeakDual ℝ V →ₗ[ℝ] Y :=
    K.comp (e.symm.toLinearEquiv.toLinearMap.comp WeakDual.toStrongDual.toLinearMap)
  simpa [Lmap] using ((convex_closedBall (0 : StrongDual ℝ V) R).linear_preimage
    WeakDual.toStrongDual.toLinearMap).linear_image Lmap

end GaugeAndDuality

/-! ### Smoothness, strong convexity, and Bregman quadratic bounds -/

section Smoothness

variable {V X Y : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma agcg_hasDerivAt_line {F : Y → ℝ} {gradF : Y → Y}
    (hF : ∀ y, HasFDerivAt F ((InnerProductSpace.toDual ℝ Y) (gradF y)) y) (y₁ y₂ : Y) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ F (y₁ + s • (y₂ - y₁)))
      ⟪gradF (y₁ + t • (y₂ - y₁)), y₂ - y₁⟫_ℝ t := by
  have hline : HasDerivAt (fun s : ℝ ↦ y₁ + s • (y₂ - y₁)) (y₂ - y₁) t := by
    simpa using (hasDerivAt_id t |>.smul_const (y₂ - y₁)).const_add y₁
  exact (hF (y₁ + t • (y₂ - y₁))).comp_hasDerivAt t hline

private lemma agcg_hasDerivAt_quad_shift {F : Y → ℝ} {gradF : Y → Y}
    (hF : ∀ y, HasFDerivAt F ((InnerProductSpace.toDual ℝ Y) (gradF y)) y)
    (y₁ y₂ : Y) (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ F (y₁ + s • (y₂ - y₁)) - F y₁ -
      s * ⟪gradF y₁, y₂ - y₁⟫_ℝ - (c / 2) * s ^ 2 * ‖y₂ - y₁‖ ^ 2)
      (⟪gradF (y₁ + t • (y₂ - y₁)) - gradF y₁, y₂ - y₁⟫_ℝ - c * t * ‖y₂ - y₁‖ ^ 2) t := by
  have h1 := agcg_hasDerivAt_line hF y₁ y₂ t
  have h2 : HasDerivAt (fun s : ℝ ↦ s * ⟪gradF y₁, y₂ - y₁⟫_ℝ) ⟪gradF y₁, y₂ - y₁⟫_ℝ t := by
    simpa using (hasDerivAt_id t).mul_const ⟪gradF y₁, y₂ - y₁⟫_ℝ
  have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have h3 : HasDerivAt (fun s : ℝ ↦ (c / 2) * s ^ 2 * ‖y₂ - y₁‖ ^ 2)
      (c * t * ‖y₂ - y₁‖ ^ 2) t := by
    convert (hp.const_mul (c / 2)).mul_const (‖y₂ - y₁‖ ^ 2) using 1; ring
  convert ((h1.sub_const (F y₁)).sub h2).sub h3 using 1; rw [inner_sub_left]

private lemma agcg_tendsto_line_slope {F : Y → ℝ} {gradF : Y → Y}
    (hF : ∀ y, HasFDerivAt F ((InnerProductSpace.toDual ℝ Y) (gradF y)) y) (y₁ d : Y) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (F (y₁ + t • d) - F y₁)) (𝓝[>] 0) (𝓝 ⟪gradF y₁, d⟫_ℝ) := by
  have hderiv : HasDerivAt (fun s : ℝ ↦ F (y₁ + s • d)) ⟪gradF y₁, d⟫_ℝ 0 := by
    simpa using agcg_hasDerivAt_line hF y₁ (y₁ + d) 0
  refine ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ ht ↦ ne_of_gt ht)).congr fun t ↦ ?_
  simp [slope_def_field, div_eq_inv_mul]

/-- Weak-`*` lower semicontinuity of the composite objective `agcgObj F K N` pulled back to
`WeakDual ℝ V`. -/
theorem agcg_lowerSemicontinuous_obj {e : X ≃ₗᵢ[ℝ] StrongDual ℝ V}
    {N : X → ℝ} {K : X →ₗ[ℝ] Y} {F : Y → ℝ} {gradF : Y → Y}
    (hN_lsc : LowerSemicontinuous (fun φ : WeakDual ℝ V ↦ N (e.symm (WeakDual.toStrongDual φ))))
    (hK_cont : Continuous (fun φ : WeakDual ℝ V ↦ K (e.symm (WeakDual.toStrongDual φ))))
    (hF_diff : ∀ y, HasFDerivAt F ((InnerProductSpace.toDual ℝ Y) (gradF y)) y) :
    LowerSemicontinuous (fun φ : WeakDual ℝ V ↦
      agcgObj F K N (e.symm (WeakDual.toStrongDual φ))) :=
  ((continuous_iff_continuousAt.2 fun y ↦ (hF_diff y).continuousAt).comp
    hK_cont).lowerSemicontinuous.add hN_lsc

/-- First-order gradient supporting-hyperplane inequality for a differentiable convex function `F`
on a real Hilbert space `Y`. -/
theorem agcg_convex_lower {F : Y → ℝ} {gradF : Y → Y}
    (hF_conv : ConvexOn ℝ Set.univ F)
    (hF_diff : ∀ y, HasFDerivAt F ((InnerProductSpace.toDual ℝ Y) (gradF y)) y)
    (y₁ y₂ : Y) : F y₁ + ⟪gradF y₁, y₂ - y₁⟫_ℝ ≤ F y₂ := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (F (y₁ + t • (y₂ - y₁)) - F y₁) ≤ F y₂ - F y₁ := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have hc := hF_conv.2 (mem_univ y₁) (mem_univ y₂) (sub_nonneg.2 ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hc
    rw [show y₁ + t • (y₂ - y₁) = (1 - t) • y₁ + t • y₂ by module]
    have h2 := mul_le_mul_of_nonneg_left (by linarith : F ((1 - t) • y₁ + t • y₂) - F y₁ ≤
      t * (F y₂ - F y₁)) (inv_nonneg.2 ht.1.le)
    simpa [inv_mul_cancel_left₀ ht.1.ne'] using h2
  linarith [le_of_tendsto (agcg_tendsto_line_slope hF_diff y₁ (y₂ - y₁)) hev]

/-- **Descent lemma on a convex set.** If `F` has Hilbert gradient `gradF` everywhere and `gradF`
is `L`-Lipschitz on a convex set `S`, then
`F y₂ ≤ F y₁ + ⟪gradF y₁, y₂ - y₁⟫_ℝ + (L / 2) * ‖y₂ - y₁‖ ^ 2` for all `y₁, y₂ ∈ S`. -/
theorem agcg_descent_lemma {F : Y → ℝ} {gradF : Y → Y} {S : Set Y} {L : ℝ≥0}
    (hS : Convex ℝ S)
    (hF_diff : ∀ y, HasFDerivAt F ((InnerProductSpace.toDual ℝ Y) (gradF y)) y)
    (hLip : LipschitzOnWith L gradF S) {y₁ y₂ : Y} (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) :
    F y₂ ≤ F y₁ + ⟪gradF y₁, y₂ - y₁⟫_ℝ + ((L : ℝ) / 2) * ‖y₂ - y₁‖ ^ 2 := by
  have hderiv := agcg_hasDerivAt_quad_shift hF_diff y₁ y₂ (L : ℝ)
  have hanti : AntitoneOn (fun t : ℝ ↦ F (y₁ + t • (y₂ - y₁)) - F y₁ -
      t * ⟪gradF y₁, y₂ - y₁⟫_ℝ - ((L : ℝ) / 2) * t ^ 2 * ‖y₂ - y₁‖ ^ 2) (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hderiv t).deriv]
    have hlip := hLip.norm_sub_le (hS.add_smul_sub_mem hy₁ hy₂ ⟨ht.1.le, ht.2.le⟩) hy₁
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] at hlip
    have hmul := mul_le_mul_of_nonneg_right hlip (norm_nonneg (y₂ - y₁))
    have hcs := real_inner_le_norm (gradF (y₁ + t • (y₂ - y₁)) - gradF y₁) (y₂ - y₁)
    nlinarith
  have hle := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [one_smul, add_sub_cancel, one_mul, one_pow, zero_smul, add_zero, zero_mul,
    sub_self] at hle
  linarith

/-- **Quadratic lower bound from strong monotonicity of `gradF`.** If `gradF` is `θ`-strongly
monotone on a convex set `S`, then
`F y₁ + ⟪gradF y₁, y₂ - y₁⟫_ℝ + (θ / 2) * ‖y₂ - y₁‖ ^ 2 ≤ F y₂` for all `y₁, y₂ ∈ S`. -/
theorem agcg_strong_convex_lower {F : Y → ℝ} {gradF : Y → Y} {S : Set Y} {θ : ℝ}
    (hS : Convex ℝ S)
    (hF_diff : ∀ y, HasFDerivAt F ((InnerProductSpace.toDual ℝ Y) (gradF y)) y)
    (hmono : ∀ y₁ ∈ S, ∀ y₂ ∈ S, θ * ‖y₂ - y₁‖ ^ 2 ≤ ⟪gradF y₂ - gradF y₁, y₂ - y₁⟫_ℝ)
    {y₁ y₂ : Y} (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) :
    F y₁ + ⟪gradF y₁, y₂ - y₁⟫_ℝ + (θ / 2) * ‖y₂ - y₁‖ ^ 2 ≤ F y₂ := by
  have hderiv := agcg_hasDerivAt_quad_shift hF_diff y₁ y₂ θ
  have hmono_ψ : MonotoneOn (fun t : ℝ ↦ F (y₁ + t • (y₂ - y₁)) - F y₁ -
      t * ⟪gradF y₁, y₂ - y₁⟫_ℝ - (θ / 2) * t ^ 2 * ‖y₂ - y₁‖ ^ 2) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hderiv t).deriv]
    have hm := hmono y₁ hy₁ (y₁ + t • (y₂ - y₁)) (hS.add_smul_sub_mem hy₁ hy₂ ⟨ht.1.le, ht.2.le⟩)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le, inner_smul_right] at hm
    nlinarith [ht.1]
  have hle := hmono_ψ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [one_smul, add_sub_cancel, one_mul, one_pow, zero_smul, add_zero, zero_mul,
    sub_self] at hle
  linarith

/-- **Local-to-global Bregman quadratic lower bound.** If `F` is globally convex on `Y` and
`gradF` is `θ_F`-strongly monotone on `Metric.ball y_bar ρ_F` (`ρ_F > 0`), any point `y` with
Bregman divergence strictly below `(θ_F / 2) * (ρ_F / 2) ^ 2` lies inside `Metric.ball y_bar ρ_F`
and satisfies `(θ_F / 2) * ‖y - y_bar‖ ^ 2 ≤ F y - F y_bar - ⟪gradF y_bar, y - y_bar⟫_ℝ`. -/
theorem agcg_bregman_strong_lower_of_small {F : Y → ℝ} {gradF : Y → Y}
    {y_bar y : Y} {ρ_F θ_F : ℝ} (hρ : 0 < ρ_F) (hF_conv : ConvexOn ℝ Set.univ F)
    (hF_diff : ∀ z, HasFDerivAt F ((InnerProductSpace.toDual ℝ Y) (gradF z)) z)
    (hmono : ∀ y₁ ∈ Metric.ball y_bar ρ_F, ∀ y₂ ∈ Metric.ball y_bar ρ_F,
      θ_F * ‖y₂ - y₁‖ ^ 2 ≤ ⟪gradF y₂ - gradF y₁, y₂ - y₁⟫_ℝ)
    (hsmall : F y - F y_bar - ⟪gradF y_bar, y - y_bar⟫_ℝ < (θ_F / 2) * (ρ_F / 2) ^ 2) :
    (θ_F / 2) * ‖y - y_bar‖ ^ 2 ≤ F y - F y_bar - ⟪gradF y_bar, y - y_bar⟫_ℝ := by
  have hy_ball : y ∈ Metric.ball y_bar ρ_F := by
    by_contra hnot; rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
    have hnorm_pos : 0 < ‖y - y_bar‖ := hρ.trans_le hnot
    set t : ℝ := (ρ_F / 2) / ‖y - y_bar‖
    have ht_pos : 0 < t := div_pos (half_pos hρ) hnorm_pos
    have ht_le : t ≤ 1 := (div_le_one hnorm_pos).2 (by linarith)
    set yt : Y := y_bar + t • (y - y_bar)
    have hyt_norm : ‖yt - y_bar‖ = ρ_F / 2 := by
      simp only [yt, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, t]
      exact div_mul_cancel₀ _ hnorm_pos.ne'
    have hsc := agcg_strong_convex_lower (convex_ball y_bar ρ_F) hF_diff hmono
      (Metric.mem_ball_self hρ) (by rw [Metric.mem_ball, dist_eq_norm, hyt_norm]; linarith)
    rw [hyt_norm] at hsc
    have hconv := hF_conv.2 (mem_univ y_bar) (mem_univ y) (sub_nonneg.2 ht_le) ht_pos.le
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hconv
    rw [show (1 - t) • y_bar + t • y = yt by simp only [yt]; module] at hconv
    have hinner : ⟪gradF y_bar, yt - y_bar⟫_ℝ = t * ⟪gradF y_bar, y - y_bar⟫_ℝ := by
      simp [yt, inner_smul_right]
    have hbreg_nn : 0 ≤ F y - F y_bar - ⟪gradF y_bar, y - y_bar⟫_ℝ := by
      linarith [agcg_convex_lower hF_conv hF_diff y_bar y]
    nlinarith
  linarith [agcg_strong_convex_lower (convex_ball y_bar ρ_F) hF_diff hmono
    (Metric.mem_ball_self hρ) hy_ball]

/-! ### Conic KKT active-atom identities, termination certificate, and existence -/

/-- **First-order KKT optimality on active atoms.** At optimal active-set weights `w` on `A`,
every active atom `u ∈ A` satisfies `e u (-K_star (gradF (K x))) = 1` where
`x = ∑ v ∈ A, w v • v`. -/
theorem agcg_kkt_eq_one_of_mem {e : X ≃ₗᵢ[ℝ] StrongDual ℝ V}
    {K : X →ₗ[ℝ] Y} {K_star : Y →L[ℝ] V} {F : Y → ℝ} {gradF : Y → Y}
    (hK_adj : ∀ x y, ⟪K x, y⟫_ℝ = e x (K_star y))
    (hF_diff : ∀ y, HasFDerivAt F ((InnerProductSpace.toDual ℝ Y) (gradF y)) y)
    {A : Finset X} {w : X → ℝ} (hw : IsAgcgOptimalWeights F K A w) {u : X} (hu : u ∈ A) :
    e u (-K_star (gradF (K (∑ v ∈ A, w v • v)))) = 1 := by
  classical
  set x : X := ∑ v ∈ A, w v • v
  have hKx : K x = ∑ v ∈ A, w v • K v := by simp [x, map_sum, map_smul]
  let g : ℝ → ℝ := fun t ↦ F (K x + t • K u) + (∑ v ∈ A, w v) + t
  have hg_loc : IsLocalMin g 0 := Metric.eventually_nhds_iff.2 ⟨w u, hw.1 u hu, fun t ht ↦ by
    rw [Real.dist_eq, sub_zero] at ht
    have hmin := hw.2.2 (Function.update w u (w u + t)) fun v hv ↦ by
      by_cases hvu : v = u
      · subst hvu; simp only [Function.update_self]; linarith [(abs_lt.1 ht).1]
      · simp only [Function.update_of_ne hvu]; exact (hw.1 v hv).le
    have hsum_w : ∑ v ∈ A, Function.update w u (w u + t) v = (∑ v ∈ A, w v) + t := by
      rw [← Finset.add_sum_erase _ _ hu, ← Finset.add_sum_erase _ _ hu,
        Finset.sum_congr rfl fun v hv ↦ Function.update_of_ne (Finset.ne_of_mem_erase hv) _ _,
        Function.update_self]; ring
    have hsum_K : ∑ v ∈ A, Function.update w u (w u + t) v • K v = K x + t • K u := by
      rw [← Finset.add_sum_erase _ _ hu, hKx, ← Finset.add_sum_erase _ _ hu,
        Finset.sum_congr rfl fun v hv ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)],
        Function.update_self, add_smul]; abel
    simp only [g, zero_smul, add_zero, agcgSubObj_def, hsum_w, hsum_K, hKx] at hmin ⊢; linarith⟩
  have hg_deriv : HasDerivAt g (⟪gradF (K x), K u⟫_ℝ + 1) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ F (K x + t • K u)) ⟪gradF (K x), K u⟫_ℝ 0 := by
      simpa using agcg_hasDerivAt_line hF_diff (K x) (K x + K u) 0
    exact (h1.add_const (∑ v ∈ A, w v)).add (hasDerivAt_id 0)
  have hzero := hg_loc.hasDerivAt_eq_zero hg_deriv
  rw [real_inner_comm, hK_adj] at hzero; rw [map_neg]; linarith

/-- At optimal active-set weights `w` on `A`, the total weight `∑ u ∈ A, w u` equals the dual
pairing `e x (-K_star (gradF (K x)))`. -/
theorem agcg_sum_weights_eq_dual {e : X ≃ₗᵢ[ℝ] StrongDual ℝ V}
    {K : X →ₗ[ℝ] Y} {K_star : Y →L[ℝ] V} {F : Y → ℝ} {gradF : Y → Y}
    (hK_adj : ∀ x y, ⟪K x, y⟫_ℝ = e x (K_star y))
    (hF_diff : ∀ y, HasFDerivAt F ((InnerProductSpace.toDual ℝ Y) (gradF y)) y)
    {A : Finset X} {w : X → ℝ} (hw : IsAgcgOptimalWeights F K A w) :
    ∑ u ∈ A, w u = e (∑ v ∈ A, w v • v) (-K_star (gradF (K (∑ v ∈ A, w v • v)))) := by
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    agcg_kkt_eq_one_of_mem hK_adj hF_diff hw hu, mul_one]

/-- **Optimality upon termination.** If `w` solves the conic subproblem on `A ⊆ {x | N x ≤ 1}`
and `e u (-K_star (gradF (K x))) ≤ 1` for all `u ∈ {x | N x ≤ 1}`, then `x = ∑ u ∈ A, w u • u`
is a global minimizer of `agcgObj F K N`. -/
theorem agcg_isMinOn_of_termination {e : X ≃ₗᵢ[ℝ] StrongDual ℝ V}
    {N : X → ℝ} {K : X →ₗ[ℝ] Y} {K_star : Y →L[ℝ] V} {F : Y → ℝ} {gradF : Y → Y}
    (hN_conv : ConvexOn ℝ Set.univ N) (hN_nn : ∀ x, 0 ≤ N x)
    (hN_hom : ∀ t : ℝ, 0 ≤ t → ∀ x, N (t • x) = t * N x)
    (hN_coer : ∃ c > 0, ∀ x, c * ‖x‖ ≤ N x)
    (hK_adj : ∀ x y, ⟪K x, y⟫_ℝ = e x (K_star y))
    (hF_conv : ConvexOn ℝ Set.univ F)
    (hF_diff : ∀ y, HasFDerivAt F ((InnerProductSpace.toDual ℝ Y) (gradF y)) y)
    {A : Finset X} {w : X → ℝ} (hA : (A : Set X) ⊆ {x : X | N x ≤ 1})
    (hw : IsAgcgOptimalWeights F K A w)
    (hterm : ∀ u ∈ {x : X | N x ≤ 1},
      e u (-K_star (gradF (K (∑ v ∈ A, w v • v)))) ≤ 1) :
    IsMinOn (agcgObj F K N) Set.univ (∑ u ∈ A, w u • u) := by
  set x : X := ∑ u ∈ A, w u • u
  refine isMinOn_iff.2 fun z _ ↦ ?_
  have h1 := agcg_convex_lower hF_conv hF_diff (K x) (K z)
  have h2 := agcg_inner_preadjoint_sub hK_adj (gradF (K x)) x z
  have h3 : e z (-K_star (gradF (K x))) ≤ N z := by
    simpa using agcg_dual_le_mul_gauge hN_nn hN_hom hN_coer hterm z
  have h4 := agcgObj_le_agcgSubObj (F := F) (K := K) hN_conv hN_hom hA (fun u hu ↦ (hw.1 u hu).le)
  have hKeq : ∑ u ∈ A, w u • K u = K x := by simp [x, map_sum, map_smul]
  have hsum := agcg_sum_weights_eq_dual hK_adj hF_diff hw
  rw [agcgObj_def, agcgSubObj_def, hKeq] at h4
  rw [agcgObj_def, agcgObj_def]; linarith

/-- **Dual optimality certificate at a global minimizer.** Any global minimizer `x_bar` of
`agcgObj F K N` satisfies `e z (-K_star (gradF (K x_bar))) ≤ N z` for all `z : X` and attains
equality `e x_bar (-K_star (gradF (K x_bar))) = N x_bar`. -/
theorem agcg_minimizer_dual_cert {e : X ≃ₗᵢ[ℝ] StrongDual ℝ V}
    {N : X → ℝ} {K : X →ₗ[ℝ] Y} {K_star : Y →L[ℝ] V} {F : Y → ℝ} {gradF : Y → Y}
    (hN_conv : ConvexOn ℝ Set.univ N) (hN_hom : ∀ t : ℝ, 0 ≤ t → ∀ x, N (t • x) = t * N x)
    (hK_adj : ∀ x y, ⟪K x, y⟫_ℝ = e x (K_star y))
    (hF_diff : ∀ y, HasFDerivAt F ((InnerProductSpace.toDual ℝ Y) (gradF y)) y)
    {x_bar : X} (hmin : IsMinOn (agcgObj F K N) Set.univ x_bar) :
    (∀ z : X, e z (-K_star (gradF (K x_bar))) ≤ N z) ∧
      e x_bar (-K_star (gradF (K x_bar))) = N x_bar := by
  set y_bar : Y := K x_bar
  have hle_all : ∀ z : X, e z (-K_star (gradF y_bar)) ≤ N z := fun z ↦ by
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, -N z ≤ t⁻¹ * (F (y_bar + t • K z) - F y_bar) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have h1 := isMinOn_iff.1 hmin (x_bar + t • z) (mem_univ _)
      rw [agcgObj_def, agcgObj_def, map_add, map_smul] at h1
      have h2 : N (x_bar + t • z) ≤ N x_bar + t * N z := by
        simpa [hN_hom t ht.le z] using agcg_gauge_add_le hN_conv hN_hom x_bar (t • z)
      have h4 := mul_le_mul_of_nonneg_left (by linarith : -t * N z ≤
        F (y_bar + t • K z) - F y_bar) (inv_nonneg.2 ht.le)
      have h5 : t⁻¹ * (-t * N z) = -N z := by field_simp [ht.ne']
      linarith
    have hlim := ge_of_tendsto (agcg_tendsto_line_slope hF_diff y_bar (K z)) hev
    rw [real_inner_comm, hK_adj] at hlim; rw [map_neg]; linarith
  refine ⟨hle_all, le_antisymm (hle_all x_bar) ?_⟩
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, N x_bar ≤ t⁻¹ * (F (y_bar + t • (-y_bar)) - F y_bar) := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have h1 := isMinOn_iff.1 hmin ((1 - t) • x_bar) (mem_univ _)
    rw [agcgObj_def, agcgObj_def, map_smul, hN_hom (1 - t) (sub_nonneg.2 ht.2.le) x_bar,
      show (1 - t) • y_bar = y_bar + t • (-y_bar) by module] at h1
    have h3 := mul_le_mul_of_nonneg_left (by linarith : t * N x_bar ≤
      F (y_bar + t • (-y_bar)) - F y_bar) (inv_nonneg.2 ht.1.le)
    simpa [inv_mul_cancel_left₀ ht.1.ne'] using h3
  have hlim := ge_of_tendsto (agcg_tendsto_line_slope hF_diff y_bar (-y_bar)) hev
  rw [inner_neg_right, real_inner_comm, hK_adj] at hlim; rw [map_neg]; linarith

/-- **Existence of a global minimizer.** Under coercivity and weak-`*` lower semicontinuity of
`N`, weak-`*`-to-norm continuity of `K`, Fréchet differentiability and lower boundedness of `F`,
`agcgObj F K N` attains its global minimum on `X`. -/
theorem agcg_exists_minimizer (e : X ≃ₗᵢ[ℝ] StrongDual ℝ V)
    {N : X → ℝ} {K : X →ₗ[ℝ] Y} {F : Y → ℝ} {gradF : Y → Y}
    (hN_coer : ∃ c > 0, ∀ x, c * ‖x‖ ≤ N x)
    (hN_lsc : LowerSemicontinuous (fun φ : WeakDual ℝ V ↦ N (e.symm (WeakDual.toStrongDual φ))))
    (hK_cont : Continuous (fun φ : WeakDual ℝ V ↦ K (e.symm (WeakDual.toStrongDual φ))))
    (hF_diff : ∀ y, HasFDerivAt F ((InnerProductSpace.toDual ℝ Y) (gradF y)) y)
    (hF_bdd : BddBelow (Set.range F)) :
    ∃ x_bar : X, IsMinOn (agcgObj F K N) Set.univ x_bar := by
  obtain ⟨c, hc, hcoer⟩ := hN_coer; obtain ⟨F_min, hF_min⟩ := hF_bdd
  set R : ℝ := max 0 ((agcgObj F K N 0 - F_min) / c)
  have hR_nn : 0 ≤ R := le_max_left 0 _
  set K_R : Set (WeakDual ℝ V) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R
  have h0_mem : agcgWeak e 0 ∈ K_R := agcgWeak_mem_closedBall (by rw [norm_zero]; exact hR_nn)
  obtain ⟨φ_bar, _, hφ_min⟩ := (agcg_lowerSemicontinuous_obj hN_lsc hK_cont hF_diff
    |>.lowerSemicontinuousOn K_R).exists_isMinOn ⟨agcgWeak e 0, h0_mem⟩
      (WeakDual.isCompact_closedBall 0 R)
  refine ⟨e.symm (WeakDual.toStrongDual φ_bar), isMinOn_iff.2 fun x _ ↦ ?_⟩
  by_cases hle : agcgObj F K N x ≤ agcgObj F K N 0
  · have hnx : ‖x‖ ≤ R := ((le_div_iff₀' hc).2 (by
      have := hF_min ⟨K x, rfl⟩; have := hcoer x; rw [agcgObj_def] at hle; linarith)).trans
        (le_max_right _ _)
    simpa using isMinOn_iff.1 hφ_min (agcgWeak e x) (agcgWeak_mem_closedBall hnx)
  · have h0_le : agcgObj F K N (e.symm (WeakDual.toStrongDual φ_bar)) ≤ agcgObj F K N 0 := by
      simpa using isMinOn_iff.1 hφ_min (agcgWeak e 0) h0_mem
    linarith

end Smoothness

/-! ### Concrete termination-optimality witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- **Concrete 2D termination certificate witness.** On `E = EuclideanSpace ℝ (Fin 2)` with the
`ℓ¹` gauge `N x = |x 0| + |x 1|`, `K = id`, and `F y = (1 / 2) * ‖y - (2, 1 / 2)‖ ^ 2`, the
singleton active set `A = {(1, 0)}` with unit weight solves the conic subproblem, satisfies the
strictly inactive dual bound `e u (-K_star (gradF (K x))) ≤ 1` on `{x | N x ≤ 1}`, and certifies
`(1, 0)` as a global minimizer via `agcg_isMinOn_of_termination`. -/
theorem agcg_termination_euclideanFin2_witness :
    let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
    let E := EuclideanSpace ℝ (Fin 2)
    let e : E ≃ₗᵢ[ℝ] StrongDual ℝ E := InnerProductSpace.toDual ℝ E
    let N : E → ℝ := fun x ↦ |x 0| + |x 1|
    let K : E →ₗ[ℝ] E := LinearMap.id
    let K_star : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let y₀ : E := WithLp.toLp 2 ![2, (1 / 2 : ℝ)]
    let F : E → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y - y₀‖ ^ 2
    let gradF : E → E := fun y ↦ y - y₀
    let u₀ : E := WithLp.toLp 2 ![1, 0]
    let A : Finset E := {u₀}
    let w : E → ℝ := fun u ↦ if u = u₀ then 1 else 0
    IsAgcgOptimalWeights F K A w ∧
      (∀ u ∈ {x : E | N x ≤ 1}, e u (-K_star (gradF (K (∑ v ∈ A, w v • v)))) ≤ 1) ∧
      IsMinOn (agcgObj F K N) Set.univ u₀ := by
  intro _ E e N K K_star y₀ F gradF u₀ A w
  have hu0 : u₀.ofLp 0 = 1 ∧ u₀.ofLp 1 = 0 := ⟨rfl, rfl⟩
  have hy0 : y₀.ofLp 0 = 2 ∧ y₀.ofLp 1 = 1 / 2 := ⟨rfl, rfl⟩
  have hN_conv : ConvexOn ℝ Set.univ N := ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    change |a * x.ofLp 0 + b * y.ofLp 0| + |a * x.ofLp 1 + b * y.ofLp 1| ≤
      a * (|x.ofLp 0| + |x.ofLp 1|) + b * (|y.ofLp 0| + |y.ofLp 1|)
    have h0 := (abs_add_le (a * x.ofLp 0) (b * y.ofLp 0)).trans
      (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have h1 := (abs_add_le (a * x.ofLp 1) (b * y.ofLp 1)).trans
      (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    linarith⟩
  have hN_nn : ∀ x, 0 ≤ N x := fun x ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hN_hom : ∀ t : ℝ, 0 ≤ t → ∀ x, N (t • x) = t * N x := fun t ht x ↦ by
    change |t * x.ofLp 0| + |t * x.ofLp 1| = t * (|x.ofLp 0| + |x.ofLp 1|)
    rw [abs_mul, abs_mul, abs_of_nonneg ht]; ring
  have hN_coer : ∃ c > 0, ∀ x : E, c * ‖x‖ ≤ N x := ⟨1, one_pos, fun x ↦ by
    rw [one_mul, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.2 ⟨hN_nn x, ?_⟩
    change ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 ≤ (|x.ofLp 0| + |x.ofLp 1|) ^ 2
    simp only [Real.norm_eq_abs]; nlinarith [abs_nonneg (x.ofLp 0), abs_nonneg (x.ofLp 1)]⟩
  have hF_diff : ∀ y : E, HasFDerivAt F ((InnerProductSpace.toDual ℝ E) (gradF y)) y := fun y ↦ by
    have h1 : HasFDerivAt (fun z : E ↦ ‖z - y₀‖ ^ 2)
        ((2 : ℝ) • (InnerProductSpace.toDual ℝ E) (y - y₀)) y := by
      refine ((hasStrictFDerivAt_norm_sq (y - y₀)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const y₀)).congr_fderiv ?_
      ext v; simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    refine (h1.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply, gradF]
  have hF_conv : ConvexOn ℝ Set.univ F := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have hpt : a • x + b • y - y₀ = a • (x - y₀) + b • (y - y₀) := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    simp only [F, hpt, smul_eq_mul]
    have hnorm := norm_add_le (a • (x - y₀)) (b • (y - y₀))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at hnorm
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hdiff : a * ‖x - y₀‖ ^ 2 + b * ‖y - y₀‖ ^ 2 - (a * ‖x - y₀‖ + b * ‖y - y₀‖) ^ 2 =
        a * b * (‖x - y₀‖ - ‖y - y₀‖) ^ 2 := by rw [show a = 1 - b by linarith]; ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x - y₀‖ - ‖y - y₀‖))]⟩
  have hnorm_sq : ∀ t : ℝ, ‖t • u₀ - y₀‖ ^ 2 = (t - 2) ^ 2 + (1 / 2 : ℝ) ^ 2 := fun t ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change ‖t * u₀.ofLp 0 - y₀.ofLp 0‖ ^ 2 + ‖t * u₀.ofLp 1 - y₀.ofLp 1‖ ^ 2 = _
    rw [hu0.1, hu0.2, hy0.1, hy0.2, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring
  have hw_opt : IsAgcgOptimalWeights F K A w := by
    refine ⟨fun u hu ↦ by rw [Finset.mem_singleton.1 hu]; simp [w],
      fun u hu ↦ ite_eq_right_iff.2 fun h ↦ (hu (Finset.mem_singleton.2 h)).elim, fun w' _ ↦ ?_⟩
    simp only [agcgSubObj_def, A, Finset.sum_singleton, w, ↓reduceIte, K, LinearMap.id_apply, F]
    rw [hnorm_sq 1, hnorm_sq (w' u₀)]; nlinarith [sq_nonneg (w' u₀ - 1)]
  have hsum_eq : ∑ v ∈ A, w v • v = u₀ := by simp [A, w]
  have hterm : ∀ u ∈ {x : E | N x ≤ 1},
      e u (-K_star (gradF (K (∑ v ∈ A, w v • v)))) ≤ 1 := fun u hu ↦ by
    rw [hsum_eq]
    have hu' : |u.ofLp 0| + |u.ofLp 1| ≤ 1 := hu
    change ⟪u, -(u₀ - y₀)⟫_ℝ ≤ 1
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    change -(u₀.ofLp 0 - y₀.ofLp 0) * u.ofLp 0 + -(u₀.ofLp 1 - y₀.ofLp 1) * u.ofLp 1 ≤ 1
    rw [hu0.1, hu0.2, hy0.1, hy0.2]
    linarith [le_abs_self (u.ofLp 0), le_abs_self (u.ofLp 1), abs_nonneg (u.ofLp 1)]
  have hA_sub : (A : Set E) ⊆ {x : E | N x ≤ 1} := by
    intro u hu; simp only [A, Finset.coe_singleton, Set.mem_singleton_iff] at hu; subst hu
    change |u₀.ofLp 0| + |u₀.ofLp 1| ≤ 1; rw [hu0.1, hu0.2]; norm_num
  have hmin := agcg_isMinOn_of_termination hN_conv hN_nn hN_hom hN_coer (fun _ _ ↦ rfl)
    hF_conv hF_diff hA_sub hw_opt hterm
  rw [hsum_eq] at hmin
  exact ⟨hw_opt, hterm, hmin⟩

end Witness

end Optimization

end

end
