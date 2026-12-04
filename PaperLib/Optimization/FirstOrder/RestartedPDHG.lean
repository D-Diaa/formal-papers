/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.AcceleratedPDHG

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Restarted Accelerated Primal-Dual Hybrid Gradient and Linear Convergence

Outer restart scheme, trajectory containment, linear distance convergence, and logarithmic restart
iteration complexity for accelerated primal-dual hybrid gradient (APDHG) on convex
equality-constrained quadratic programs over finite index types `ι` and `κ`:
$$\min_{x \in \mathbb{R}^\iota} \; \tfrac{1}{2} \langle x, Q x \rangle + \langle c, x \rangle
\qquad \text{subject to} \qquad A x = b.$$

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Optimization.restartedAPDHG`: outer restarted accelerated PDHG trajectory iterating the `K`-step
  ergodic epoch operator `Optimization.apdhgEpoch`.

## Main results

* `Optimization.restartedAPDHG_def`, `Optimization.restartedAPDHG_zero`,
  `Optimization.restartedAPDHG_succ`, `Optimization.restartedAPDHG_zero_epoch`: recursion,
  iteration identity, and zero-epoch stationarity for `Optimization.restartedAPDHG`.
* `Optimization.restartedAPDHG_linear_convergence`: simultaneous ball containment of radius
  `(3 / (1 - exp (-1))) * infDist z₀ Z*` and linear distance contraction
  `infDist z_n Z* ≤ exp (-n) * infDist z₀ Z*` under local quadratic growth of
  `Optimization.qpSmoothedGap`.
* `Optimization.infDist_restartedAPDHG_le_of_eps`: logarithmic outer restart complexity bound.
* `Optimization.exists_restartedAPDHG_witness_fin2`,
  `Optimization.exists_restartedAPDHG_zero_epoch_gt_fin2`: concrete `Fin 2` joint-hypothesis
  satisfiability and positive-epoch sharpness results.

## References

* Yunmei Chen, Guanghui Lan, and Yuyuan Ouyang (2014), *Optimal Primal-Dual Methods for a Class of
  Saddle Point Problems*, SIAM Journal on Optimization 24(4), 1779–1814,
  `doi:10.1137/130919362`.
* David Applegate, Oliver Hinder, Haihao Lu, and Miles Luby (2022), *Faster first-order primal-dual
  methods for linear programming using restarts and sharpness*, Mathematical Programming 201,
  133–184, `doi:10.1007/s10107-022-01901-9`.
-/

public section

noncomputable section

open Matrix Set
open scoped BigOperators InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator

namespace Optimization

/-! ### Restarted Outer Trajectory and Linear Convergence -/

private lemma geom_sum_exp_neg_one_le (n : ℕ) :
    ∑ j ∈ Finset.range n, Real.exp (-(j : ℝ)) ≤ 1 / (1 - Real.exp (-1)) := by
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hsub_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr hexp_lt
  have hpow_eq : ∀ j : ℕ, Real.exp (-(j : ℝ)) = (Real.exp (-1)) ^ j := fun j ↦ by
    rw [← Real.exp_nat_mul]
    congr 1; ring
  have hsum : (1 - Real.exp (-1)) * ∑ j ∈ Finset.range n, Real.exp (-(j : ℝ)) ≤ 1 := by
    simp_rw [hpow_eq]
    have hgeom := geom_sum_mul_neg (Real.exp (-1)) n
    have hpow_nn : 0 ≤ (Real.exp (-1)) ^ n := by positivity
    linarith
  exact (le_div_iff₀ hsub_pos).mpr (by linarith)

private lemma three_mul_geom_sum_exp_le {D₀ : ℝ} (hD₀ : 0 ≤ D₀) (n : ℕ) :
    3 * (∑ j ∈ Finset.range n, Real.exp (-(j : ℝ))) * D₀ ≤
      (3 / (1 - Real.exp (-1))) * D₀ := by
  calc 3 * (∑ j ∈ Finset.range n, Real.exp (-(j : ℝ))) * D₀
      ≤ 3 * (1 / (1 - Real.exp (-1))) * D₀ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (geom_sum_exp_neg_one_le n) (by norm_num)) hD₀
    _ = (3 / (1 - Real.exp (-1))) * D₀ := by ring

private lemma eight_mul_div_le_mul_exp_neg_two {a α K : ℝ} (ha : 0 < a) (hα : 0 < α)
    (hK_pos : 0 < K) (hK_alpha : 32 * Real.exp 1 ^ 2 * a / α ≤ K) :
    8 * a / K ≤ α * Real.exp (-2) := by
  have h32 : 32 * Real.exp 1 ^ 2 * a ≤ α * K := by
    have := (div_le_iff₀ hα).mp hK_alpha
    linarith
  have hexp_inv : Real.exp 1 ^ 2 * Real.exp (-2) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    norm_num
  have he2_pos : 0 < Real.exp 1 ^ 2 := by positivity
  rw [div_le_iff₀ hK_pos]
  have hmul : Real.exp 1 ^ 2 * (8 * a) ≤ Real.exp 1 ^ 2 * (α * Real.exp (-2) * K) := by
    calc Real.exp 1 ^ 2 * (8 * a)
        ≤ 32 * Real.exp 1 ^ 2 * a := by nlinarith [ha]
      _ ≤ α * K := h32
      _ = α * (Real.exp 1 ^ 2 * Real.exp (-2)) * K := by rw [hexp_inv]; ring
      _ = Real.exp 1 ^ 2 * (α * Real.exp (-2) * K) := by ring
  exact le_of_mul_le_mul_left hmul he2_pos

section RestartedAlgorithm

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Outer restarted accelerated PDHG trajectory applying `Optimization.apdhgEpoch` repeatedly from
initial primal-dual point `z₀`. -/
def restartedAPDHG (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) (K : ℕ)
    (z₀ : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    ℕ → WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)
  | 0 => z₀
  | n + 1 => apdhgEpoch Q c A b K (restartedAPDHG Q c A b K z₀ n)

/-- Defining iteration formula for `Optimization.restartedAPDHG`. -/
theorem restartedAPDHG_def (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) (K : ℕ)
    (z₀ : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) (n : ℕ) :
    restartedAPDHG Q c A b K z₀ n = (apdhgEpoch Q c A b K)^[n] z₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change apdhgEpoch Q c A b K (restartedAPDHG Q c A b K z₀ n) = _
    rw [ih, Function.iterate_succ_apply']

@[simp, grind =]
theorem restartedAPDHG_zero (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) (K : ℕ)
    (z₀ : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    restartedAPDHG Q c A b K z₀ 0 = z₀ := by
  rfl

@[simp, grind =]
theorem restartedAPDHG_succ (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) (K n : ℕ)
    (z₀ : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    restartedAPDHG Q c A b K z₀ (n + 1) =
      apdhgEpoch Q c A b K (restartedAPDHG Q c A b K z₀ n) := by
  rfl

/-- At degenerate epoch length `K = 0`, every outer restart remains fixed at `z₀`. -/
theorem restartedAPDHG_zero_epoch (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) (z₀ : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) (n : ℕ) :
    restartedAPDHG Q c A b 0 z₀ n = z₀ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- Simultaneous ball containment and linear convergence rate `exp (-n)` of restarted accelerated
PDHG (`Optimization.restartedAPDHG`) under local quadratic growth of the proximal-smoothed duality
gap. -/
theorem restartedAPDHG_linear_convergence {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    {c : EuclideanSpace ℝ ι} {A : Matrix κ ι ℝ} {b : EuclideanSpace ℝ κ}
    (hSaddle : (qpEqSaddleSet Q c A b).Nonempty) (hA : 0 < ‖A‖) {K : ℕ} (hK_pos : 1 ≤ K)
    {ξ α : ℝ} {z₀ : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)}
    (hGrowth : HasSmoothedGapQuadGrowth Q c A b ξ α
      (Metric.closedBall z₀
        ((3 / (1 - Real.exp (-1))) * Metric.infDist z₀ (qpEqSaddleSet Q c A b))))
    (hK : max (32 * Real.exp 1 ^ 2 * ‖Q‖ / α)
      (max (32 * Real.exp 1 ^ 2 * ‖A‖ / α)
        (max (64 * ‖Q‖ / ξ) (max (64 * ‖A‖ / ξ) (‖Q‖ / ‖A‖)))) ≤ (K : ℝ))
    (n : ℕ) :
    ‖restartedAPDHG Q c A b K z₀ n - z₀‖ ≤
        (3 / (1 - Real.exp (-1))) * Metric.infDist z₀ (qpEqSaddleSet Q c A b) ∧
      Metric.infDist (restartedAPDHG Q c A b K z₀ n) (qpEqSaddleSet Q c A b) ≤
        Real.exp (-(n : ℝ)) * Metric.infDist z₀ (qpEqSaddleSet Q c A b) := by
  let ZStar := qpEqSaddleSet Q c A b
  let D₀ := Metric.infDist z₀ ZStar
  let R := (3 / (1 - Real.exp (-1))) * D₀
  have hD₀_nn : 0 ≤ D₀ := Metric.infDist_nonneg
  rw [hasSmoothedGapQuadGrowth_iff] at hGrowth
  rcases hGrowth with ⟨hξ, hα, hGrowth_ineq⟩
  have hK1 := le_of_max_le_right hK
  have hK_alpha : 32 * Real.exp 1 ^ 2 * ‖A‖ / α ≤ (K : ℝ) := le_of_max_le_left hK1
  have hK_smooth : max (64 * ‖Q‖ / ξ) (max (64 * ‖A‖ / ξ) (‖Q‖ / ‖A‖)) ≤ (K : ℝ) :=
    le_of_max_le_right hK1
  have hKA : ‖Q‖ / ‖A‖ ≤ (K : ℝ) := le_of_max_le_right (le_of_max_le_right hK_smooth)
  have hClosed : IsClosed ZStar := isClosed_qpEqSaddleSet Q c A b
  suffices hind : ∀ m : ℕ,
      ‖restartedAPDHG Q c A b K z₀ m - z₀‖ ≤
          3 * (∑ j ∈ Finset.range m, Real.exp (-(j : ℝ))) * D₀ ∧
        Metric.infDist (restartedAPDHG Q c A b K z₀ m) ZStar ≤ Real.exp (-(m : ℝ)) * D₀ by
    obtain ⟨h1, h2⟩ := hind n
    exact ⟨h1.trans (three_mul_geom_sum_exp_le hD₀_nn n), h2⟩
  intro m
  induction m with
  | zero =>
    simp [D₀]
  | succ m ih =>
    obtain ⟨hm_ball, hm_dist⟩ := ih
    let zm := restartedAPDHG Q c A b K z₀ m
    let zNext := restartedAPDHG Q c A b K z₀ (m + 1)
    -- Step 1: Project `zm` onto the closed nonempty saddle set and bound the epoch displacement.
    obtain ⟨zmStar, hzmStar_mem, hzm_dist_eq⟩ :=
      hClosed.exists_infDist_eq_dist hSaddle zm
    rw [dist_eq_norm] at hzm_dist_eq
    have hstep_norm : ‖zNext - zm‖ ≤ 3 * Metric.infDist zm ZStar := by
      rw [hzm_dist_eq]
      exact norm_apdhgEpoch_sub_init_le hQ c hA b hK_pos hKA zm hzmStar_mem
    -- Step 2: Accumulate the triangle-inequality drift to keep `zNext` inside `closedBall z₀ R`.
    have hNext_sum : ‖zNext - z₀‖ ≤
        3 * (∑ j ∈ Finset.range (m + 1), Real.exp (-(j : ℝ))) * D₀ := by
      have htri : ‖zNext - z₀‖ ≤ ‖zm - z₀‖ + ‖zNext - zm‖ := by
        have : zNext - z₀ = (zm - z₀) + (zNext - zm) := by abel
        rw [this]; exact norm_add_le _ _
      rw [Finset.sum_range_succ]
      calc ‖zNext - z₀‖
          ≤ ‖zm - z₀‖ + ‖zNext - zm‖ := htri
        _ ≤ 3 * (∑ j ∈ Finset.range m, Real.exp (-(j : ℝ))) * D₀ +
              3 * (Real.exp (-(m : ℝ)) * D₀) := by linarith
        _ = 3 * (∑ j ∈ Finset.range m, Real.exp (-(j : ℝ)) + Real.exp (-(m : ℝ))) * D₀ := by ring
    have hNext_in_ball : zNext ∈ Metric.closedBall z₀ R := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hNext_sum.trans (three_mul_geom_sum_exp_le hD₀_nn (m + 1))
    -- Step 3: Combine local quadratic growth with `O(1 / K)` smoothed-gap decay for contraction.
    have hqg := hGrowth_ineq zNext hNext_in_ball zmStar hzmStar_mem
    have hgap := qpSmoothedGap_apdhgEpoch_le hQ c hA b hξ hK_pos hK_smooth zm zmStar
    have hK_real_pos : (0 : ℝ) < (K : ℝ) := by
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK_pos)
    have hrate_coeff : 8 * ‖A‖ / (K : ℝ) ≤ α * Real.exp (-2) :=
      eight_mul_div_le_mul_exp_neg_two hA hα hK_real_pos hK_alpha
    have hsq_step : α * Metric.infDist zNext ZStar ^ 2 ≤
        α * (Real.exp (-(m + 1 : ℕ)) * D₀) ^ 2 := by
      have hexp_split : (Real.exp (-((m + 1 : ℕ) : ℝ)) * D₀) ^ 2 =
          Real.exp (-2) * (Real.exp (-(m : ℝ)) * D₀) ^ 2 := by
        push_cast
        have h1 : Real.exp (-((m : ℝ) + 1)) = Real.exp (-1) * Real.exp (-(m : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (-1) ^ 2 = Real.exp (-2) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [h1]; ring_nf; rw [h2]; ring
      rw [hexp_split]
      have hdist_sq : ‖zm - zmStar‖ ^ 2 ≤ (Real.exp (-(m : ℝ)) * D₀) ^ 2 := by
        rw [← hzm_dist_eq]
        exact pow_le_pow_left₀ Metric.infDist_nonneg hm_dist 2
      calc α * Metric.infDist zNext ZStar ^ 2
          ≤ qpSmoothedGap Q c A b ξ zNext zmStar := hqg
        _ ≤ (8 * ‖A‖ / (K : ℝ)) * ‖zm - zmStar‖ ^ 2 := hgap
        _ ≤ (α * Real.exp (-2)) * ‖zm - zmStar‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hrate_coeff (sq_nonneg _)
        _ ≤ (α * Real.exp (-2)) * (Real.exp (-(m : ℝ)) * D₀) ^ 2 :=
            mul_le_mul_of_nonneg_left hdist_sq (by positivity)
        _ = α * (Real.exp (-2) * (Real.exp (-(m : ℝ)) * D₀) ^ 2) := by ring
    have hsq_le : Metric.infDist zNext ZStar ^ 2 ≤
        (Real.exp (-((m + 1 : ℕ) : ℝ)) * D₀) ^ 2 :=
      le_of_mul_le_mul_left hsq_step hα
    have hrhs_nn : 0 ≤ Real.exp (-((m + 1 : ℕ) : ℝ)) * D₀ := by positivity
    exact ⟨hNext_sum, (sq_le_sq₀ Metric.infDist_nonneg hrhs_nn).mp hsq_le⟩

/-- Outer restart iteration complexity bound: for any target accuracy `0 < ε`,
`⌈log (infDist z₀ Z* / ε)⌉` restarts suffice to achieve `infDist z_n Z* ≤ ε`. -/
theorem infDist_restartedAPDHG_le_of_eps {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    {c : EuclideanSpace ℝ ι} {A : Matrix κ ι ℝ} {b : EuclideanSpace ℝ κ}
    (hSaddle : (qpEqSaddleSet Q c A b).Nonempty) (hA : 0 < ‖A‖) {K : ℕ} (hK_pos : 1 ≤ K)
    {ξ α : ℝ} {z₀ : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)}
    (hGrowth : HasSmoothedGapQuadGrowth Q c A b ξ α
      (Metric.closedBall z₀
        ((3 / (1 - Real.exp (-1))) * Metric.infDist z₀ (qpEqSaddleSet Q c A b))))
    (hK : max (32 * Real.exp 1 ^ 2 * ‖Q‖ / α)
      (max (32 * Real.exp 1 ^ 2 * ‖A‖ / α)
        (max (64 * ‖Q‖ / ξ) (max (64 * ‖A‖ / ξ) (‖Q‖ / ‖A‖)))) ≤ (K : ℝ))
    {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : Nat.ceil (Real.log (Metric.infDist z₀ (qpEqSaddleSet Q c A b) / ε)) ≤ n) :
    Metric.infDist (restartedAPDHG Q c A b K z₀ n) (qpEqSaddleSet Q c A b) ≤ ε := by
  have hlin := (restartedAPDHG_linear_convergence hQ hSaddle hA hK_pos hGrowth hK n).2
  let D₀ := Metric.infDist z₀ (qpEqSaddleSet Q c A b)
  have hD₀_nn : 0 ≤ D₀ := Metric.infDist_nonneg
  by_cases hD : D₀ ≤ ε
  · have hexp_le : Real.exp (-(n : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))
    calc Metric.infDist (restartedAPDHG Q c A b K z₀ n) (qpEqSaddleSet Q c A b)
        ≤ Real.exp (-(n : ℝ)) * D₀ := hlin
      _ ≤ 1 * D₀ := mul_le_mul_of_nonneg_right hexp_le hD₀_nn
      _ ≤ ε := by linarith
  · push Not at hD
    have hD_pos : 0 < D₀ := lt_trans hε hD
    have hlog_le : Real.log (D₀ / ε) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have hneg_le : -(n : ℝ) ≤ Real.log (ε / D₀) := by
      rw [Real.log_div hε.ne' hD_pos.ne']
      rw [Real.log_div hD_pos.ne' hε.ne'] at hlog_le
      linarith
    have hexp_le : Real.exp (-(n : ℝ)) ≤ ε / D₀ := by
      calc Real.exp (-(n : ℝ))
          ≤ Real.exp (Real.log (ε / D₀)) := Real.exp_le_exp.mpr hneg_le
        _ = ε / D₀ := Real.exp_log (div_pos hε hD_pos)
    calc Metric.infDist (restartedAPDHG Q c A b K z₀ n) (qpEqSaddleSet Q c A b)
        ≤ Real.exp (-(n : ℝ)) * D₀ := hlin
      _ ≤ (ε / D₀) * D₀ := mul_le_mul_of_nonneg_right hexp_le hD₀_nn
      _ = ε := div_mul_cancel₀ ε hD_pos.ne'

end RestartedAlgorithm

/-! ### Concrete `Fin 2` Satisfiability and Positive-Epoch Sharpness Witnesses -/

private lemma norm_one_fin2 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
  apply le_antisymm Matrix.l2_opNorm_one_le
  calc (1 : ℝ) = ‖(1 : ℝ)‖ := (norm_one (α := ℝ)).symm
    _ = ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0‖ := by rw [Matrix.one_apply_eq]
    _ ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := Matrix.norm_apply_le_l2_opNorm _ 0 0

private lemma norm_one_fin2_pos : 0 < ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
  rw [norm_one_fin2]; norm_num

private def fin2TestPoint :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 ((EuclideanSpace.equiv (Fin 2) ℝ).symm (fun _ ↦ 1), 0)

private lemma fin2TestPoint_ne_zero : fin2TestPoint ≠ 0 := by
  intro h0
  have : fin2TestPoint.fst.ofLp 0 = (0 : WithLp 2
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))).fst.ofLp 0 := by rw [h0]
  change (1 : ℝ) = 0 at this
  norm_num at this

/-- Non-vacuity witness on `Fin 2`: for `Q = 1`, `A = 1`, `c = 0`, `b = 0`, and `ξ = 1`,
`HasSmoothedGapQuadGrowth` holds globally with `α = 1 / 4` and all hypotheses of
`Optimization.restartedAPDHG_linear_convergence` hold jointly at a non-saddle initial point
`z₀ ≠ 0`. -/
theorem exists_restartedAPDHG_witness_fin2 :
    ∃ (Q A : Matrix (Fin 2) (Fin 2) ℝ) (c b : EuclideanSpace ℝ (Fin 2))
      (K : ℕ) (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))),
      Q.PosSemidef ∧
      (qpEqSaddleSet Q c A b).Nonempty ∧
      0 < ‖A‖ ∧
      1 ≤ K ∧
      z₀ ∉ qpEqSaddleSet Q c A b ∧
      HasSmoothedGapQuadGrowth Q c A b 1 (1 / 4) Set.univ ∧
      max (32 * Real.exp 1 ^ 2 * ‖Q‖ / (1 / 4))
        (max (32 * Real.exp 1 ^ 2 * ‖A‖ / (1 / 4))
          (max (64 * ‖Q‖ / 1) (max (64 * ‖A‖ / 1) (‖Q‖ / ‖A‖)))) ≤ (K : ℝ) ∧
      ∀ n : ℕ,
        Metric.infDist (restartedAPDHG Q c A b K z₀ n) (qpEqSaddleSet Q c A b) ≤
          Real.exp (-(n : ℝ)) * Metric.infDist z₀ (qpEqSaddleSet Q c A b) := by
  obtain ⟨Q, A, c, b, rfl, rfl, rfl, rfl, hQ, hsaddle_eq, hGrowth_univ⟩ :=
    exists_hasSmoothedGapQuadGrowth_fin2
  have hSaddle :
      (qpEqSaddleSet (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0).Nonempty :=
    by rw [hsaddle_eq]; exact Set.singleton_nonempty 0
  let Bmax : ℝ := max (32 * Real.exp 1 ^ 2 * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ / (1 / 4))
    (max (32 * Real.exp 1 ^ 2 * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ / (1 / 4))
      (max (64 * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ / 1)
        (max (64 * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ / 1)
          (‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ / ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖))))
  let K : ℕ := max 1 (Nat.ceil Bmax)
  have hK_pos : 1 ≤ K := le_max_left 1 _
  have hK_bound : Bmax ≤ (K : ℝ) := by
    calc Bmax ≤ (Nat.ceil Bmax : ℝ) := Nat.le_ceil Bmax
      _ ≤ (K : ℝ) := by exact_mod_cast le_max_right 1 (Nat.ceil Bmax)
  have hz₀_not : fin2TestPoint ∉ qpEqSaddleSet (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 0 := by
    rw [hsaddle_eq, Set.mem_singleton_iff]
    exact fin2TestPoint_ne_zero
  have hGrowth_ball : HasSmoothedGapQuadGrowth (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 0 1 (1 / 4)
      (Metric.closedBall fin2TestPoint
        ((3 / (1 - Real.exp (-1))) *
          Metric.infDist fin2TestPoint
            (qpEqSaddleSet (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 0))) := by
    have hgu := hasSmoothedGapQuadGrowth_iff.mp hGrowth_univ
    exact hasSmoothedGapQuadGrowth_iff.mpr
      ⟨hgu.1, hgu.2.1, fun z _ zStar hzStar ↦ hgu.2.2 z (Set.mem_univ z) zStar hzStar⟩
  exact ⟨1, 1, 0, 0, K, fin2TestPoint, hQ, hSaddle, norm_one_fin2_pos, hK_pos, hz₀_not,
    hGrowth_univ, hK_bound, fun n ↦ (restartedAPDHG_linear_convergence hQ hSaddle
      norm_one_fin2_pos hK_pos hGrowth_ball hK_bound n).2⟩

/-- Sharpness witness for positive epoch length `1 ≤ K` in
`Optimization.restartedAPDHG_linear_convergence`: when `K = 0`, even under `Q.PosSemidef`,
nonempty saddle set, `0 < ‖A‖`, and global `(1, 1 / 4)`-quadratic growth on `Fin 2`, every outer
step `n ≥ 1` from `z₀ ∉ qpEqSaddleSet Q c A b` fails the `exp (-n)` contraction bound strictly. -/
theorem exists_restartedAPDHG_zero_epoch_gt_fin2 :
    ∃ (Q A : Matrix (Fin 2) (Fin 2) ℝ) (c b : EuclideanSpace ℝ (Fin 2))
      (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))),
      Q.PosSemidef ∧
      (qpEqSaddleSet Q c A b).Nonempty ∧
      0 < ‖A‖ ∧
      HasSmoothedGapQuadGrowth Q c A b 1 (1 / 4) Set.univ ∧
      z₀ ∉ qpEqSaddleSet Q c A b ∧
      ∀ n : ℕ, 1 ≤ n →
        Real.exp (-(n : ℝ)) * Metric.infDist z₀ (qpEqSaddleSet Q c A b) <
          Metric.infDist (restartedAPDHG Q c A b 0 z₀ n) (qpEqSaddleSet Q c A b) := by
  obtain ⟨Q, A, c, b, rfl, rfl, rfl, rfl, hQ, hsaddle_eq, hGrowth_univ⟩ :=
    exists_hasSmoothedGapQuadGrowth_fin2
  have hSaddle :
      (qpEqSaddleSet (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0).Nonempty :=
    by rw [hsaddle_eq]; exact Set.singleton_nonempty 0
  have hz₀_not : fin2TestPoint ∉ qpEqSaddleSet (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 0 := by
    rw [hsaddle_eq, Set.mem_singleton_iff]
    exact fin2TestPoint_ne_zero
  refine ⟨1, 1, 0, 0, fin2TestPoint, hQ, hSaddle, norm_one_fin2_pos, hGrowth_univ, hz₀_not,
    fun n hn ↦ ?_⟩
  rw [restartedAPDHG_zero_epoch]
  have hdist_pos :
      0 < Metric.infDist fin2TestPoint (qpEqSaddleSet (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 0) := by
    rw [hsaddle_eq, Metric.infDist_singleton, dist_zero_right]
    exact norm_pos_iff.mpr fin2TestPoint_ne_zero
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hexp_lt : Real.exp (-(n : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  calc Real.exp (-(n : ℝ)) *
        Metric.infDist fin2TestPoint (qpEqSaddleSet (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 0)
      < 1 * Metric.infDist fin2TestPoint
          (qpEqSaddleSet (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 0) :=
        mul_lt_mul_of_pos_right hexp_lt hdist_pos
    _ = Metric.infDist fin2TestPoint (qpEqSaddleSet (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 0) :=
        one_mul _

end Optimization
