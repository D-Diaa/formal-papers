/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuous-Time Khasminskii Exponential Moment Bounds and Markov Grid Iteration

This module develops continuous-time Khasminskii exponential moment bounds from conditional
tail-increment inequalities together with iterated Markov time-grid conditional expectation bounds,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Moment-to-exponential comparison inequalities**: convexity power-increment inequality
   (`PaperLib.ProbabilityTheory.add_pow_succ_sub_pow_succ_le`), discrete summation-by-parts
   telescoping (`PaperLib.ProbabilityTheory.sum_pow_mul_sub_eq_sum_sub_pow_mul_tail`,
   `PaperLib.ProbabilityTheory.pow_succ_le_sum_sub_pow_mul_tail_add`), factorial moment recursion
   (`PaperLib.ProbabilityTheory.le_factorial_mul_pow_of_succ_le`), geometric-series comparison
   (`PaperLib.ProbabilityTheory.le_inv_one_sub_of_le_tsum_of_le_pow`), and Taylor partial-sum
   dominated convergence (`PaperLib.ProbabilityTheory.integral_exp_le_inv_one_sub_of_moment_le`)
   from factorial moment bounds to $\int_\Omega \exp(X)\,\mathrm{d}P \le (1 - \delta)^{-1}$.
2. **Uniform partition grids, mesh oscillation, and continuous-time Khasminskii bounds**: uniform
   discretization `PaperLib.ProbabilityTheory.khasminskiiGrid` of $[0, T]$, vanishing mesh
   oscillation `PaperLib.ProbabilityTheory.khasminskiiMeshOsc` for continuous nondecreasing paths,
   bounded-process moment recursion, and monotone-truncation passage to unbounded continuous
   nondecreasing adapted processes satisfying $P[A_T - A_t \mid \mathcal{F}_t] \le \delta$ with
   $0 \le \delta < 1$ almost surely
   (`PaperLib.ProbabilityTheory.khasminskii_lintegral_exp_le_inv_one_sub`,
   `PaperLib.ProbabilityTheory.integrable_exp_of_khasminskii`,
   `PaperLib.ProbabilityTheory.khasminskii_integral_exp_le_inv_one_sub`).
3. **Shifted Markov time-grid tower iteration and active linear-drift example**: one-step and
   $k$-step conditional expectation tower bounds along
   `PaperLib.ProbabilityTheory.markovTimeGrid` ($T_i = T - (k - i) T_\delta$), together with a
   nontrivial linear-drift example on $\mathbb{R}$ with $A_1(0) = 1 / 2 > 0$.

## Main definitions

* `PaperLib.ProbabilityTheory.khasminskiiGrid`: uniform partition point
  $t_{n, k} = \frac{k}{n + 1} T$ on $[0, T]$.
* `PaperLib.ProbabilityTheory.markovTimeGrid`: shifted Markov time grid
  $T_i = T - (k - i) T_\delta$.
* `PaperLib.ProbabilityTheory.khasminskiiMeshOsc`: pathwise maximum increment along
  `khasminskiiGrid T n`.

## Main results

* `PaperLib.ProbabilityTheory.add_pow_succ_sub_pow_succ_le`,
  `PaperLib.ProbabilityTheory.sum_pow_mul_sub_eq_sum_sub_pow_mul_tail`,
  `PaperLib.ProbabilityTheory.pow_succ_le_sum_sub_pow_mul_tail_add`,
  `PaperLib.ProbabilityTheory.le_factorial_mul_pow_of_succ_le`,
  `PaperLib.ProbabilityTheory.le_inv_one_sub_of_le_tsum_of_le_pow`,
  `PaperLib.ProbabilityTheory.integral_exp_le_inv_one_sub_of_moment_le`: elementary convexity,
  summation-by-parts, factorial-moment, and Taylor exponential comparison inequalities.
* `PaperLib.ProbabilityTheory.khasminskiiGrid_zero`,
  `PaperLib.ProbabilityTheory.khasminskiiGrid_add_one`,
  `PaperLib.ProbabilityTheory.khasminskiiGrid_mem_Icc`,
  `PaperLib.ProbabilityTheory.khasminskiiGrid_mono`,
  `PaperLib.ProbabilityTheory.khasminskiiGrid_sub_succ`,
  `PaperLib.ProbabilityTheory.tendsto_khasminskiiMeshOsc_zero`: grid bounds, step size, and
  vanishing mesh oscillation for continuous nondecreasing sample paths.
* `PaperLib.ProbabilityTheory.khasminskii_bdd_grid_sum_integral_le`,
  `PaperLib.ProbabilityTheory.khasminskii_bdd_grid_step_le`,
  `PaperLib.ProbabilityTheory.khasminskii_bdd_moment_succ_le`,
  `PaperLib.ProbabilityTheory.khasminskii_bdd_integral_exp_le_inv_one_sub`: bounded-process
  discretization, moment recursion, and exponential moment bound.
* `PaperLib.ProbabilityTheory.khasminskii_lintegral_exp_le_inv_one_sub`,
  `PaperLib.ProbabilityTheory.integrable_exp_of_khasminskii`,
  `PaperLib.ProbabilityTheory.khasminskii_integral_exp_le_inv_one_sub`: Lebesgue exponential moment
  bound, automatic exponential integrability, and Bochner exponential moment bound under
  Khasminskii's condition.
* `PaperLib.ProbabilityTheory.markovTimeGrid_zero`,
  `PaperLib.ProbabilityTheory.markovTimeGrid_self`,
  `PaperLib.ProbabilityTheory.markovTimeGrid_succ`,
  `PaperLib.ProbabilityTheory.markovTimeGrid_mono`,
  `PaperLib.ProbabilityTheory.integral_exp_markovTimeGrid_succ_le`,
  `PaperLib.ProbabilityTheory.integral_exp_markovTimeGrid_self_le`: one-step and $k$-step
  exponential moment tower bounds along `markovTimeGrid`.
* `PaperLib.ProbabilityTheory.exists_khasminskii_process`: active linear-drift example on
  $\mathbb{R}$.

## References

* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed., Probability
  Theory and Stochastic Modelling **99**, Springer Nature Switzerland, Ch. 5 & Ch. 8,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.
* V. I. Bogachev, *Measure Theory. Vol. I, II* (2007), Springer-Verlag, Berlin, Vol. I,
  Ch. 2 & Ch. 5, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed.,
  Springer-Verlag, New York, 1991.

## Tags

Khasminskii bound, exponential moment, optimal stopping, Markov time grid, filtration,
conditional expectation
-/

public section

open Finset Filter MeasureTheory Set
open scoped Topology ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### Moment-to-exponential building blocks and summation-by-parts bounds -/

section MomentToExp

/-- Convexity power-increment inequality: for $d \ge 0$, $x \ge 0$, and $p \in \mathbb{N}$,
$(x + d)^{p + 1} - x^{p + 1} \le (p + 1)\,d\,(x + d)^p$. -/
theorem add_pow_succ_sub_pow_succ_le {d x : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) (p : ℕ) :
    (x + d) ^ (p + 1) - x ^ (p + 1) ≤ (p + 1 : ℝ) * d * (x + d) ^ p := by
  induction p with
  | zero =>
    simp only [Nat.zero_add, pow_one, Nat.cast_zero, pow_zero, mul_one]
    linarith
  | succ p ih =>
    have hxd : 0 ≤ x + d := add_nonneg hx hd
    have h1 : (x + d) * ((x + d) ^ (p + 1) - x ^ (p + 1)) ≤
        (p + 1 : ℝ) * d * (x + d) ^ (p + 1) := by
      have hm := mul_le_mul_of_nonneg_left ih hxd
      linarith [show (x + d) * ((p + 1 : ℝ) * d * (x + d) ^ p) =
        (p + 1 : ℝ) * d * (x + d) ^ (p + 1) by ring]
    have h2 : d * x ^ (p + 1) ≤ d * (x + d) ^ (p + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx (by linarith) (p + 1)) hd
    have hsplit : (x + d) ^ (p + 2) - x ^ (p + 2) =
        (x + d) * ((x + d) ^ (p + 1) - x ^ (p + 1)) + d * x ^ (p + 1) := by ring
    push_cast
    linarith

/-- Factorial-power bound from a linear-factorial moment recursion: if $\delta \ge 0$, $M(0) \le 1$,
and $M(q + 1) \le (q + 1)\,\delta\,M(q)$ for every $q \in \mathbb{N}$, then
$M(p) \le p!\,\delta^p$ for every $p \in \mathbb{N}$. -/
theorem le_factorial_mul_pow_of_succ_le {M : ℕ → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hM0 : M 0 ≤ 1)
    (hrec : ∀ q, M (q + 1) ≤ (q + 1 : ℝ) * δ * M q) (p : ℕ) :
    M p ≤ (p.factorial : ℝ) * δ ^ p := by
  induction p with
  | zero => simpa using hM0
  | succ p ih =>
    have hc : 0 ≤ (p + 1 : ℝ) * δ := mul_nonneg (by positivity) hδ0
    calc
      M (p + 1) ≤ (p + 1 : ℝ) * δ * M p := hrec p
      _ ≤ (p + 1 : ℝ) * δ * ((p.factorial : ℝ) * δ ^ p) := mul_le_mul_of_nonneg_left ih hc
      _ = ((p + 1).factorial : ℝ) * δ ^ (p + 1) := by
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
        push_cast
        ring

/-- Geometric-series majorant bound: if $0 \le \delta < 1$, $0 \le M(m) \le \delta^m$ for all
$m \in \mathbb{N}$, and $S \le \sum_{m=0}^\infty M(m)$, then $S \le (1 - \delta)^{-1}$. -/
theorem le_inv_one_sub_of_le_tsum_of_le_pow {δ S : ℝ} {M : ℕ → ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hM_nn : ∀ m, 0 ≤ M m) (hM_le : ∀ m, M m ≤ δ ^ m)
    (hS : S ≤ ∑' m, M m) : S ≤ (1 - δ)⁻¹ := by
  have h_geom : Summable (fun m : ℕ ↦ δ ^ m) := summable_geometric_of_lt_one hδ0 hδ1
  exact hS.trans (((Summable.of_nonneg_of_le hM_nn hM_le h_geom).tsum_le_tsum hM_le h_geom).trans_eq
    (tsum_geometric_of_lt_one hδ0 hδ1))

/-- Moment-to-exponential integral comparison on a measure space: if $0 \le \delta < 1$,
$X : \Omega \to \mathbb{R}$ is nonnegative, $\exp(X)$ is $P$-integrable, and
$\int_\Omega X(\omega)^p\,\mathrm{d}P(\omega) \le p!\,\delta^p$ for every $p \in \mathbb{N}$, then
$\int_\Omega \exp(X(\omega))\,\mathrm{d}P(\omega) \le (1 - \delta)^{-1}$. -/
theorem integral_exp_le_inv_one_sub_of_moment_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X : Ω → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hX_nn : ∀ ω, 0 ≤ X ω) (hInt_exp : Integrable (fun ω ↦ Real.exp (X ω)) P)
    (hmom : ∀ p : ℕ, (∫ ω, X ω ^ p ∂P) ≤ (p.factorial : ℝ) * δ ^ p) :
    (∫ ω, Real.exp (X ω) ∂P) ≤ (1 - δ)⁻¹ := by
  -- Step 1: deduce measurability of `X` and integrability of each Taylor summand `X ^ p / p!`.
  have hX_meas : AEStronglyMeasurable X P := by
    have heq : (fun ω ↦ Real.log (Real.exp (X ω))) = X := funext fun ω ↦ Real.log_exp (X ω)
    exact heq ▸ (Real.measurable_log.comp_aemeasurable hInt_exp.aemeasurable).aestronglyMeasurable
  have hterm_int : ∀ p : ℕ, Integrable (fun ω ↦ X ω ^ p / (p.factorial : ℝ)) P := fun p ↦
    Integrable.mono' hInt_exp
      (((hX_meas.aemeasurable.pow_const p).div_const _).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg (hX_nn ω) p) (Nat.cast_nonneg _))]
        exact Real.pow_div_factorial_le_exp (X ω) (hX_nn ω) p)
  -- Step 2: apply dominated convergence to the partial Taylor sums of `exp(X)`.
  let S : ℕ → Ω → ℝ := fun N ω ↦ ∑ p ∈ range N, X ω ^ p / (p.factorial : ℝ)
  have hS_tendsto : Tendsto (fun N ↦ ∫ ω, S N ω ∂P) atTop (𝓝 (∫ ω, Real.exp (X ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ Real.exp (X ω))
      (fun N ↦ (integrable_finsetSum (range N) fun p _ ↦ hterm_int p).aestronglyMeasurable)
      hInt_exp (fun N ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun ω ↦ ?_)
    · have hS_nn : 0 ≤ S N ω :=
        sum_nonneg fun p _ ↦ div_nonneg (pow_nonneg (hX_nn ω) p) (Nat.cast_nonneg _)
      rw [Real.norm_of_nonneg hS_nn]
      exact Real.sum_le_exp_of_nonneg (hX_nn ω) N
    · have hexp : HasSum (fun p : ℕ ↦ X ω ^ p / (p.factorial : ℝ)) (Real.exp (X ω)) :=
        Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (X ω)
      exact hexp.tendsto_sum_nat
  -- Step 3: bound each partial-sum integral by the geometric series `∑' p, δ ^ p = (1 - δ)⁻¹`.
  have h_geom : Summable (fun p : ℕ ↦ δ ^ p) := summable_geometric_of_lt_one hδ0 hδ1
  refine le_of_tendsto' hS_tendsto fun N ↦ ?_
  calc
    (∫ ω, S N ω ∂P) = ∑ p ∈ range N, ∫ ω, X ω ^ p / (p.factorial : ℝ) ∂P :=
      integral_finsetSum (range N) fun p _ ↦ hterm_int p
    _ ≤ ∑ p ∈ range N, δ ^ p := by
      refine sum_le_sum fun p _ ↦ ?_
      rw [integral_div]
      have hfac_pos : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
      exact (div_le_iff₀ hfac_pos).mpr ((hmom p).trans_eq (mul_comm _ _))
    _ ≤ ∑' p : ℕ, δ ^ p := h_geom.sum_le_tsum (range N) (fun p _ ↦ pow_nonneg hδ0 p)
    _ = (1 - δ)⁻¹ := tsum_geometric_of_lt_one hδ0 hδ1

/-- Summation-by-parts identity rewriting $\sum_{k=0}^{n-1} u_k^p (u_{k+1} - u_k)$ in terms of
tail increments $u_n - u_{k+1}$ when $u_0 = 0$ and $p \ne 0$. -/
theorem sum_pow_mul_sub_eq_sum_sub_pow_mul_tail {u : ℕ → ℝ} {p : ℕ} (hp : p ≠ 0) (hu0 : u 0 = 0)
    (n : ℕ) :
    ∑ k ∈ range n, u k ^ p * (u (k + 1) - u k) =
      ∑ k ∈ range n, (u (k + 1) ^ p - u k ^ p) * (u n - u (k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, sub_self, mul_zero, add_zero, ih]
    have htel : ∑ k ∈ range n, (u (k + 1) ^ p - u k ^ p) = u n ^ p := by
      rw [sum_range_sub (fun k ↦ u k ^ p), hu0, zero_pow hp, sub_zero]
    calc
      (∑ k ∈ range n, (u (k + 1) ^ p - u k ^ p) * (u n - u (k + 1))) +
          u n ^ p * (u (n + 1) - u n)
        = (∑ k ∈ range n, (u (k + 1) ^ p - u k ^ p) * (u n - u (k + 1))) +
            (∑ k ∈ range n, (u (k + 1) ^ p - u k ^ p)) * (u (n + 1) - u n) := by rw [htel]
      _ = ∑ k ∈ range n, (u (k + 1) ^ p - u k ^ p) * (u (n + 1) - u (k + 1)) := by
          rw [sum_mul, ← sum_add_distrib]
          exact sum_congr rfl fun k _ ↦ by ring

/-- Convexity-telescoping upper bound on $u_n^{p+1}$ for $p \ne 0$ and a sequence with $u_0 = 0$,
$u_k \le u_{k+1}$, and $u_{k+1} - u_k \le \Delta$ for all $k < n$. -/
theorem pow_succ_le_sum_sub_pow_mul_tail_add {u : ℕ → ℝ} {p : ℕ} (hp : p ≠ 0) (hu0 : u 0 = 0)
    {n : ℕ} {Δ : ℝ} (hmono : ∀ k < n, u k ≤ u (k + 1)) (hstep : ∀ k < n, u (k + 1) - u k ≤ Δ) :
    u n ^ (p + 1) ≤
      (p + 1 : ℝ) * (∑ k ∈ range n, (u (k + 1) ^ p - u k ^ p) * (u n - u (k + 1))) +
        (p + 1 : ℝ) * Δ * u n ^ p := by
  -- Step 1: verify nonnegativity on `[0, n]` and rewrite `u n ^ (p + 1)` and `u n ^ p` as
  -- telescoping sums.
  have hunn : ∀ k ≤ n, 0 ≤ u k := fun k hk ↦ by
    induction k with
    | zero => simp [hu0]
    | succ k ihk => exact (ihk (Nat.le_of_succ_le hk)).trans (hmono k (Nat.lt_of_succ_le hk))
  have htel1 : u n ^ (p + 1) = ∑ k ∈ range n, (u (k + 1) ^ (p + 1) - u k ^ (p + 1)) := by
    rw [sum_range_sub (fun k ↦ u k ^ (p + 1)), hu0, zero_pow (Nat.succ_ne_zero p), sub_zero]
  have htel2 : u n ^ p = ∑ k ∈ range n, (u (k + 1) ^ p - u k ^ p) := by
    rw [sum_range_sub (fun k ↦ u k ^ p), hu0, zero_pow hp, sub_zero]
  -- Step 2: apply summation by parts and bound each increment termwise via convexity and `Δ`.
  rw [htel1, ← sum_pow_mul_sub_eq_sum_sub_pow_mul_tail hp hu0, htel2, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun k hk ↦ ?_
  have hkn : k < n := mem_range.mp hk
  have hd_nn : 0 ≤ u (k + 1) - u k := sub_nonneg.mpr (hmono k hkn)
  have hpow_nn : 0 ≤ u (k + 1) ^ p - u k ^ p :=
    sub_nonneg.mpr (pow_le_pow_left₀ (hunn k hkn.le) (hmono k hkn) p)
  have hconv : u (k + 1) ^ (p + 1) - u k ^ (p + 1) ≤
      (p + 1 : ℝ) * (u (k + 1) - u k) * u (k + 1) ^ p := by
    simpa [sub_add_cancel] using add_pow_succ_sub_pow_succ_le hd_nn (hunn k hkn.le) p
  have hstep_mul : (u (k + 1) - u k) * (u (k + 1) ^ p - u k ^ p) ≤
      Δ * (u (k + 1) ^ p - u k ^ p) := mul_le_mul_of_nonneg_right (hstep k hkn) hpow_nn
  nlinarith

end MomentToExp

/-! ### Uniform partition grids and shifted Markov time grids -/

section PartitionGrids

/-- Uniform partition point $t_{n, k} = \frac{k}{n + 1} T$ for horizon $T \in \mathbb{R}$, mesh
index $n \in \mathbb{N}$, and node $k \in \mathbb{N}$. -/
noncomputable def khasminskiiGrid (T : ℝ) (n k : ℕ) : ℝ := ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) * T

/-- Function-level definition of `khasminskiiGrid`. -/
lemma khasminskiiGrid_def (T : ℝ) (n : ℕ) :
    khasminskiiGrid T n = fun k : ℕ ↦ ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) * T := by rfl

/-- Pointwise evaluation of `khasminskiiGrid`. -/
@[grind =]
theorem khasminskiiGrid_apply (T : ℝ) (n k : ℕ) :
    khasminskiiGrid T n k = ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) * T := by rfl

/-- Initial endpoint $t_{n, 0} = 0$ of `khasminskiiGrid`. -/
@[simp]
theorem khasminskiiGrid_zero (T : ℝ) (n : ℕ) : khasminskiiGrid T n 0 = 0 := by
  simp [khasminskiiGrid_apply]

/-- Terminal endpoint $t_{n, n+1} = T$ of `khasminskiiGrid`. -/
@[simp]
theorem khasminskiiGrid_add_one (T : ℝ) (n : ℕ) : khasminskiiGrid T n (n + 1) = T := by
  rw [khasminskiiGrid_apply, div_self (by positivity), one_mul]

/-- Nonnegativity of `khasminskiiGrid T n k` when `0 ≤ T`. -/
theorem khasminskiiGrid_nonneg {T : ℝ} (hT : 0 ≤ T) (n k : ℕ) :
    0 ≤ khasminskiiGrid T n k := by
  rw [khasminskiiGrid_apply]
  positivity

/-- Upper bound `khasminskiiGrid T n k ≤ T` for `0 ≤ T` and `k ≤ n + 1`. -/
theorem khasminskiiGrid_le {T : ℝ} (hT : 0 ≤ T) (n : ℕ) {k : ℕ} (hk : k ≤ n + 1) :
    khasminskiiGrid T n k ≤ T := by
  have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hk_le : (k : ℝ) / (n + 1 : ℕ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hk)
  rw [khasminskiiGrid_apply]
  simpa using mul_le_mul_of_nonneg_right hk_le hT

/-- Grid nodes `khasminskiiGrid T n k` lie in `[0, T]` when `0 ≤ T` and `k ≤ n + 1`. -/
theorem khasminskiiGrid_mem_Icc {T : ℝ} (hT : 0 ≤ T) (n : ℕ) {k : ℕ} (hk : k ≤ n + 1) :
    khasminskiiGrid T n k ∈ Icc 0 T :=
  ⟨khasminskiiGrid_nonneg hT n k, khasminskiiGrid_le hT n hk⟩

/-- Monotonicity of `khasminskiiGrid` in the node index `k` when `0 ≤ T`. -/
@[gcongr]
theorem khasminskiiGrid_mono {T : ℝ} (hT : 0 ≤ T) (n : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    khasminskiiGrid T n j ≤ khasminskiiGrid T n k := by
  rw [khasminskiiGrid_apply, khasminskiiGrid_apply]
  gcongr

/-- Uniform mesh spacing $t_{n, k + 1} - t_{n, k} = T / (n + 1)$ of `khasminskiiGrid`. -/
theorem khasminskiiGrid_sub_succ (T : ℝ) (n k : ℕ) :
    khasminskiiGrid T n (k + 1) - khasminskiiGrid T n k = T / (n + 1 : ℕ) := by
  rw [khasminskiiGrid_apply, khasminskiiGrid_apply]
  push_cast
  ring

/-- The shifted Markov time grid $T_i = T - (k - i) T_\delta$ over horizon $T$ with step size
$T_\delta$. -/
def markovTimeGrid (T Tδ : ℝ) (k i : ℕ) : ℝ := T - ((k : ℝ) - (i : ℝ)) * Tδ

/-- Function-level definition of `markovTimeGrid`. -/
lemma markovTimeGrid_def (T Tδ : ℝ) (k : ℕ) :
    markovTimeGrid T Tδ k = fun i : ℕ ↦ T - ((k : ℝ) - (i : ℝ)) * Tδ := by rfl

/-- Pointwise evaluation of `markovTimeGrid`. -/
@[grind =]
theorem markovTimeGrid_apply (T Tδ : ℝ) (k i : ℕ) :
    markovTimeGrid T Tδ k i = T - ((k : ℝ) - (i : ℝ)) * Tδ := by rfl

/-- Initial evaluation $T_0 = T - k T_\delta$ of `markovTimeGrid`. -/
theorem markovTimeGrid_zero (T Tδ : ℝ) (k : ℕ) :
    markovTimeGrid T Tδ k 0 = T - (k : ℝ) * Tδ := by
  simp [markovTimeGrid_apply]

/-- Terminal evaluation $T_k = T$ of `markovTimeGrid`. -/
@[simp]
theorem markovTimeGrid_self (T Tδ : ℝ) (k : ℕ) : markovTimeGrid T Tδ k k = T := by
  simp [markovTimeGrid_apply]

/-- Step identity $T_{i+1} = T_i + T_\delta$ for `markovTimeGrid`. -/
theorem markovTimeGrid_succ (T Tδ : ℝ) (k i : ℕ) :
    markovTimeGrid T Tδ k (i + 1) = markovTimeGrid T Tδ k i + Tδ := by
  simp only [markovTimeGrid_apply, Nat.cast_add, Nat.cast_one]
  ring

/-- Monotonicity of `markovTimeGrid` in the step index `i` when `0 ≤ Tδ`. -/
@[gcongr]
theorem markovTimeGrid_mono {T Tδ : ℝ} (hTδ : 0 ≤ Tδ) (k : ℕ) {i j : ℕ} (hij : i ≤ j) :
    markovTimeGrid T Tδ k i ≤ markovTimeGrid T Tδ k j := by
  rw [markovTimeGrid_apply, markovTimeGrid_apply]
  have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  nlinarith

end PartitionGrids

/-! ### Pathwise mesh oscillation, Khasminskii bounds, and Markov grid iteration -/

section ProcessBounds

variable {Ω : Type*}

private lemma nonneg_of_monotoneOn_Icc_of_zero {f : ℝ → ℝ} {T : ℝ} (hf0 : f 0 = 0)
    (hmono : MonotoneOn f (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ f t := by
  rw [← hf0]
  exact hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1

/-- Pathwise maximum increment
$\max_{0 \le k \le n} (B(t_{n, k+1}, \omega) - B(t_{n, k}, \omega))$ along `khasminskiiGrid T n`. -/
noncomputable def khasminskiiMeshOsc (B : ℝ → Ω → ℝ) (T : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (range (n + 1)).sup' nonempty_range_add_one
    (fun k ↦ B (khasminskiiGrid T n (k + 1)) ω - B (khasminskiiGrid T n k) ω)

/-- Function-level definition of `khasminskiiMeshOsc`. -/
lemma khasminskiiMeshOsc_def (B : ℝ → Ω → ℝ) (T : ℝ) (n : ℕ) :
    khasminskiiMeshOsc B T n = fun ω ↦ (range (n + 1)).sup' nonempty_range_add_one
      (fun k ↦ B (khasminskiiGrid T n (k + 1)) ω - B (khasminskiiGrid T n k) ω) := by rfl

/-- Pointwise evaluation of `khasminskiiMeshOsc`. -/
@[grind =]
theorem khasminskiiMeshOsc_apply (B : ℝ → Ω → ℝ) (T : ℝ) (n : ℕ) (ω : Ω) :
    khasminskiiMeshOsc B T n ω = (range (n + 1)).sup' nonempty_range_add_one
      (fun k ↦ B (khasminskiiGrid T n (k + 1)) ω - B (khasminskiiGrid T n k) ω) := by rfl

/-- At mesh index `n = 0`, `khasminskiiMeshOsc B T 0 ω` reduces to `B T ω - B 0 ω`. -/
@[simp]
theorem khasminskiiMeshOsc_zero (B : ℝ → Ω → ℝ) (T : ℝ) (ω : Ω) :
    khasminskiiMeshOsc B T 0 ω = B T ω - B 0 ω := by
  rw [khasminskiiMeshOsc_apply]
  simp

/-- Each grid increment `B (khasminskiiGrid T n (k + 1)) ω - B (khasminskiiGrid T n k) ω` for
`k < n + 1` is bounded above by `khasminskiiMeshOsc B T n ω`. -/
theorem le_khasminskiiMeshOsc (B : ℝ → Ω → ℝ) (T : ℝ) (n : ℕ) (ω : Ω) {k : ℕ}
    (hk : k < n + 1) :
    B (khasminskiiGrid T n (k + 1)) ω - B (khasminskiiGrid T n k) ω ≤
      khasminskiiMeshOsc B T n ω := by
  rw [khasminskiiMeshOsc_apply]
  exact le_sup' (fun j ↦ B (khasminskiiGrid T n (j + 1)) ω - B (khasminskiiGrid T n j) ω)
    (mem_range.mpr hk)

/-- Nonnegativity of `khasminskiiMeshOsc B T n ω` for `0 ≤ T` and a nondecreasing sample path on
`[0, T]`. -/
theorem khasminskiiMeshOsc_nonneg {B : ℝ → Ω → ℝ} {T : ℝ} (hT : 0 ≤ T) (n : ℕ) {ω : Ω}
    (hmono : MonotoneOn (fun t ↦ B t ω) (Icc 0 T)) :
    0 ≤ khasminskiiMeshOsc B T n ω := by
  refine le_trans ?_ (le_khasminskiiMeshOsc B T n ω (Nat.zero_lt_succ n))
  exact sub_nonneg.mpr (hmono (khasminskiiGrid_mem_Icc hT n (Nat.zero_le _))
    (khasminskiiGrid_mem_Icc hT n (Nat.succ_le_succ (Nat.zero_le _)))
    (khasminskiiGrid_mono hT n (Nat.zero_le 1)))

/-- For $0 \le T$ and a continuous nondecreasing sample path $t \mapsto B(t, \omega)$ on $[0, T]$,
the mesh oscillation `khasminskiiMeshOsc B T n ω` converges to $0$ as $n \to \infty$. -/
theorem tendsto_khasminskiiMeshOsc_zero {B : ℝ → Ω → ℝ} {T : ℝ} (hT : 0 ≤ T) (ω : Ω)
    (hmono : MonotoneOn (fun t ↦ B t ω) (Icc 0 T))
    (hcont : ContinuousOn (fun t ↦ B t ω) (Icc 0 T)) :
    Tendsto (fun n ↦ khasminskiiMeshOsc B T n ω) atTop (𝓝 0) := by
  -- Step 1: extract a modulus of uniform continuity on the compact interval `[0, T]`.
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont) ε hε with ⟨η, hη, huc⟩
  rcases exists_nat_gt (T / η) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  -- Step 2: for `n ≥ N`, every grid subinterval has length `T / (n + 1) < η`.
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (khasminskiiMeshOsc_nonneg hT n hmono)]
  rw [khasminskiiMeshOsc_apply]
  refine (sup'_lt_iff nonempty_range_add_one).mpr fun k hk ↦ ?_
  have hk1 : k + 1 ≤ n + 1 := Nat.succ_le_of_lt (mem_range.mp hk)
  have hkm : k ≤ n + 1 := Nat.le_of_lt (mem_range.mp hk)
  have hdist : dist (khasminskiiGrid T n (k + 1)) (khasminskiiGrid T n k) < η := by
    rw [Real.dist_eq, khasminskiiGrid_sub_succ, abs_of_nonneg (div_nonneg hT (by positivity))]
    have hn_gt : T / η < (n + 1 : ℕ) := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
    exact (div_lt_iff₀ (by positivity)).mpr (((div_lt_iff₀ hη).mp hn_gt).trans_eq (mul_comm _ _))
  have hlt := huc _ (khasminskiiGrid_mem_Icc hT n hk1) _ (khasminskiiGrid_mem_Icc hT n hkm) hdist
  rw [Real.dist_eq] at hlt
  exact (le_abs_self _).trans_lt hlt

/-- Uniform upper bound `khasminskiiMeshOsc B T n ω ≤ M` when `B 0 ω = 0`, `B · ω` is
nondecreasing on `[0, T]`, and `B t ω ≤ M` on `[0, T]`. -/
theorem khasminskiiMeshOsc_le {B : ℝ → Ω → ℝ} {T M : ℝ} (hT : 0 ≤ T) (n : ℕ) {ω : Ω}
    (hB0 : B 0 ω = 0) (hmono : MonotoneOn (fun t ↦ B t ω) (Icc 0 T))
    (hle : ∀ t ∈ Icc 0 T, B t ω ≤ M) :
    khasminskiiMeshOsc B T n ω ≤ M := by
  rw [khasminskiiMeshOsc_apply]
  exact sup'_le nonempty_range_add_one _ fun k hk ↦ by
    have h1 := khasminskiiGrid_mem_Icc hT n (Nat.succ_le_of_lt (mem_range.mp hk))
    have h0 := khasminskiiGrid_mem_Icc hT n (Nat.le_of_lt (mem_range.mp hk))
    linarith [hle _ h1, nonneg_of_monotoneOn_Icc_of_zero hB0 hmono h0]

/-- Strong measurability of `khasminskiiMeshOsc B T n` when `B t` is strongly measurable for every
`t ∈ [0, T]`. -/
theorem stronglyMeasurable_khasminskiiMeshOsc [MeasurableSpace Ω] {B : ℝ → Ω → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hB : ∀ t ∈ Icc 0 T, StronglyMeasurable (B t)) (n : ℕ) :
    StronglyMeasurable (khasminskiiMeshOsc B T n) := by
  have hsub : ∀ k ≤ n, StronglyMeasurable
      (fun ω ↦ B (khasminskiiGrid T n (k + 1)) ω - B (khasminskiiGrid T n k) ω) := fun k hk ↦
    (hB _ (khasminskiiGrid_mem_Icc hT n (Nat.succ_le_succ hk))).sub
      (hB _ (khasminskiiGrid_mem_Icc hT n (Nat.le_succ_of_le hk)))
  suffices h : ∀ m ≤ n, StronglyMeasurable (fun ω ↦ (range (m + 1)).sup' nonempty_range_add_one
      (fun k ↦ B (khasminskiiGrid T n (k + 1)) ω - B (khasminskiiGrid T n k) ω)) by
    simpa only [khasminskiiMeshOsc_def] using h n le_rfl
  intro m hm
  induction m with
  | zero => simpa using hsub 0 (Nat.zero_le n)
  | succ m ih =>
    have heq : (fun ω ↦ (range (m + 2)).sup' nonempty_range_add_one
        (fun k ↦ B (khasminskiiGrid T n (k + 1)) ω - B (khasminskiiGrid T n k) ω)) =
        fun ω ↦ (B (khasminskiiGrid T n (m + 2)) ω - B (khasminskiiGrid T n (m + 1)) ω) ⊔
          (range (m + 1)).sup' nonempty_range_add_one
            (fun k ↦ B (khasminskiiGrid T n (k + 1)) ω - B (khasminskiiGrid T n k) ω) :=
      funext fun ω ↦ by
        simp only [range_add_one (n := m + 1)]
        exact sup'_insert nonempty_range_add_one _
    rw [heq]
    exact (hsub (m + 1) hm).sup (ih (Nat.le_of_succ_le hm))

private lemma integrable_of_nonneg_of_le [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {C : ℝ} (hX : StronglyMeasurable X) (hX0 : ∀ ω, 0 ≤ X ω) (hXC : ∀ ω, X ω ≤ C) :
    Integrable X P :=
  Integrable.of_bound hX.aestronglyMeasurable C
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hX0 ω)]; exact hXC ω)

private lemma integrable_mul_of_nonneg_of_le [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : Ω → ℝ} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hX : StronglyMeasurable X)
    (hY : StronglyMeasurable Y) (hX0 : ∀ ω, 0 ≤ X ω) (hY0 : ∀ ω, 0 ≤ Y ω)
    (hXC : ∀ ω, X ω ≤ C₁) (hYC : ∀ ω, Y ω ≤ C₂) :
    Integrable (fun ω ↦ X ω * Y ω) P :=
  integrable_of_nonneg_of_le (hX.mul hY) (fun ω ↦ mul_nonneg (hX0 ω) (hY0 ω))
    (fun ω ↦ mul_le_mul (hXC ω) (hYC ω) (hY0 ω) hC₁)

private lemma integrable_pow_of_bounded_monotone [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {B : ℝ → Ω → ℝ} {T M : ℝ} (hB0 : ∀ ω, B 0 ω = 0)
    (hB_mono : ∀ ω, MonotoneOn (fun t ↦ B t ω) (Icc 0 T))
    (hB_le : ∀ t ∈ Icc 0 T, ∀ ω, B t ω ≤ M)
    (hB_meas : ∀ t ∈ Icc 0 T, StronglyMeasurable (B t))
    (q : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (fun ω ↦ B t ω ^ q) P :=
  integrable_of_nonneg_of_le ((hB_meas t ht).pow q)
    (fun ω ↦ pow_nonneg (nonneg_of_monotoneOn_Icc_of_zero (hB0 ω) (hB_mono ω) ht) q)
    (fun ω ↦ pow_le_pow_left₀ (nonneg_of_monotoneOn_Icc_of_zero (hB0 ω) (hB_mono ω) ht)
      (hB_le t ht ω) q)

private lemma integral_mul_le_mul_integral_of_condExp_le [m0 : MeasurableSpace Ω] {P : Measure Ω}
    {m : MeasurableSpace Ω} (hm : m ≤ m0) [SigmaFinite (P.trim hm)] {Y Z : Ω → ℝ} {δ : ℝ}
    (hY_nn : ∀ ω, 0 ≤ Y ω) (hY_meas : StronglyMeasurable[m] Y) (hY_int : Integrable Y P)
    (hZ_int : Integrable Z P) (hYZ_int : Integrable (fun ω ↦ Y ω * Z ω) P)
    (h_cond : ∀ᵐ ω ∂P, P[Z | m] ω ≤ δ) :
    (∫ ω, Y ω * Z ω ∂P) ≤ δ * ∫ ω, Y ω ∂P := by
  have h_pull := condExp_mul_of_stronglyMeasurable_left hY_meas hYZ_int hZ_int
  have h_ae : ∀ᵐ ω ∂P, P[Y * Z | m] ω ≤ δ * Y ω := by
    filter_upwards [h_pull, h_cond] with ω hω_eq hω_le
    rw [hω_eq, Pi.mul_apply, mul_comm δ]
    exact mul_le_mul_of_nonneg_left hω_le (hY_nn ω)
  exact (integral_condExp hm).symm.trans_le
    ((integral_mono_ae integrable_condExp (hY_int.const_mul δ) h_ae).trans_eq
      (integral_const_mul δ Y))

private lemma integrable_khasminskiiGrid_term [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {B : ℝ → Ω → ℝ} {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (hB0 : ∀ ω, B 0 ω = 0)
    (hB_mono : ∀ ω, MonotoneOn (fun t ↦ B t ω) (Icc 0 T))
    (hB_le : ∀ t ∈ Icc 0 T, ∀ ω, B t ω ≤ M)
    (hB_meas : ∀ t ∈ Icc 0 T, StronglyMeasurable (B t)) (p : ℕ) {n k : ℕ} (hk : k < n + 1) :
    Integrable (fun ω ↦ (B (khasminskiiGrid T n (k + 1)) ω ^ p - B (khasminskiiGrid T n k) ω ^ p) *
      (B T ω - B (khasminskiiGrid T n (k + 1)) ω)) P := by
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have h1 := khasminskiiGrid_mem_Icc hT n (Nat.succ_le_of_lt hk)
  have h0 := khasminskiiGrid_mem_Icc hT n (Nat.le_of_lt hk)
  have hB_nn : ∀ t ∈ Icc 0 T, ∀ ω, 0 ≤ B t ω := fun t ht ω ↦
    nonneg_of_monotoneOn_Icc_of_zero (hB0 ω) (hB_mono ω) ht
  exact integrable_mul_of_nonneg_of_le (pow_nonneg hM p)
    (((hB_meas _ h1).pow p).sub ((hB_meas _ h0).pow p)) ((hB_meas T hTT).sub (hB_meas _ h1))
    (fun ω ↦ sub_nonneg.mpr (pow_le_pow_left₀ (hB_nn _ h0 ω)
      (hB_mono ω h0 h1 (khasminskiiGrid_mono hT n k.le_succ)) p))
    (fun ω ↦ sub_nonneg.mpr (hB_mono ω h1 hTT h1.2))
    (fun ω ↦ by linarith [pow_le_pow_left₀ (hB_nn _ h1 ω) (hB_le _ h1 ω) p,
      pow_nonneg (hB_nn _ h0 ω) p])
    (fun ω ↦ by linarith [hB_le T hTT ω, hB_nn _ h1 ω])

/-- Telescoping conditional-expectation sum bound over `khasminskiiGrid T n` on a probability
space: for $0 \le T$, $0 \le M$, $p \ne 0$, and an $(\mathcal{F}_t)$-strongly adapted process $B$
on $[0, T]$ with $B_0 = 0$, nondecreasing paths, $B_t \le M$, and
$P[B_T - B_t \mid \mathcal{F}_t] \le \delta$ almost surely on $[0, T]$, the grid-weighted tail sum
is bounded above by $\delta \int_\Omega B_T^p\,\mathrm{d}P$. -/
theorem khasminskii_bdd_grid_sum_integral_le [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℝ m0) {B : ℝ → Ω → ℝ} {T δ M : ℝ}
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hB0 : ∀ ω, B 0 ω = 0)
    (hB_mono : ∀ ω, MonotoneOn (fun t ↦ B t ω) (Icc 0 T))
    (hB_le : ∀ t ∈ Icc 0 T, ∀ ω, B t ω ≤ M)
    (hB_adapt : ∀ t ∈ Icc 0 T, StronglyMeasurable[ℱ t] (B t))
    (h_khas : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P, P[fun ω' ↦ B T ω' - B t ω' | ℱ t] ω ≤ δ)
    {p : ℕ} (hp : p ≠ 0) (n : ℕ) :
    (∑ k ∈ range (n + 1),
      ∫ ω, (B (khasminskiiGrid T n (k + 1)) ω ^ p - B (khasminskiiGrid T n k) ω ^ p) *
        (B T ω - B (khasminskiiGrid T n (k + 1)) ω) ∂P) ≤ δ * ∫ ω, B T ω ^ p ∂P := by
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hB_nn : ∀ t ∈ Icc 0 T, ∀ ω, 0 ≤ B t ω := fun t ht ω ↦
    nonneg_of_monotoneOn_Icc_of_zero (hB0 ω) (hB_mono ω) ht
  have hB_meas : ∀ t ∈ Icc 0 T, StronglyMeasurable (B t) := fun t ht ↦ (hB_adapt t ht).mono (ℱ.le t)
  have hB_pow_int : ∀ (q : ℕ) (t : ℝ), t ∈ Icc 0 T → Integrable (fun ω ↦ B t ω ^ q) P :=
    fun q _ ht ↦ integrable_pow_of_bounded_monotone hB0 hB_mono hB_le hB_meas q ht
  -- Step 1: bound each grid term by pulling out `B_{t_{k+1}}^p - B_{t_k}^p` under
  -- `P[· | ℱ_{t_{k+1}}]`.
  have h_each : ∀ k ∈ range (n + 1),
      (∫ ω, (B (khasminskiiGrid T n (k + 1)) ω ^ p - B (khasminskiiGrid T n k) ω ^ p) *
        (B T ω - B (khasminskiiGrid T n (k + 1)) ω) ∂P) ≤
        δ * ∫ ω, (B (khasminskiiGrid T n (k + 1)) ω ^ p - B (khasminskiiGrid T n k) ω ^ p) ∂P := by
    intro k hk
    have h1 := khasminskiiGrid_mem_Icc hT n (Nat.succ_le_of_lt (mem_range.mp hk))
    have h0 := khasminskiiGrid_mem_Icc hT n (Nat.le_of_lt (mem_range.mp hk))
    have : IsFiniteMeasure (P.trim (ℱ.le (khasminskiiGrid T n (k + 1)))) :=
      isFiniteMeasure_trim (ℱ.le _)
    have hZ_int : Integrable (fun ω ↦ B T ω - B (khasminskiiGrid T n (k + 1)) ω) P :=
      integrable_of_nonneg_of_le ((hB_meas T hTT).sub (hB_meas _ h1))
        (fun ω ↦ sub_nonneg.mpr (hB_mono ω h1 hTT h1.2))
        (fun ω ↦ by linarith [hB_le T hTT ω, hB_nn _ h1 ω])
    exact integral_mul_le_mul_integral_of_condExp_le (ℱ.le _)
      (fun ω ↦ sub_nonneg.mpr (pow_le_pow_left₀ (hB_nn _ h0 ω)
        (hB_mono ω h0 h1 (khasminskiiGrid_mono hT n k.le_succ)) p))
      (((hB_adapt _ h1).pow p).sub
        (((hB_adapt _ h0).mono (ℱ.mono (khasminskiiGrid_mono hT n k.le_succ))).pow p))
      ((hB_pow_int p _ h1).sub (hB_pow_int p _ h0)) hZ_int
      (integrable_khasminskiiGrid_term hT hM hB0 hB_mono hB_le hB_meas p (mem_range.mp hk))
      (h_khas _ h1)
  -- Step 2: telescope the sum of `p`-th power increments back to `B T ^ p`.
  refine (sum_le_sum h_each).trans_eq ?_
  rw [← mul_sum, ← integral_finsetSum (range (n + 1)) (f := fun k ω ↦
      B (khasminskiiGrid T n (k + 1)) ω ^ p - B (khasminskiiGrid T n k) ω ^ p) fun k hk ↦
    (hB_pow_int p _ (khasminskiiGrid_mem_Icc hT n (Nat.succ_le_of_lt (mem_range.mp hk)))).sub
      (hB_pow_int p _ (khasminskiiGrid_mem_Icc hT n (Nat.le_of_lt (mem_range.mp hk))))]
  congr 2
  ext ω
  rw [sum_range_sub (fun k ↦ B (khasminskiiGrid T n k) ω ^ p), khasminskiiGrid_add_one,
    khasminskiiGrid_zero, hB0, zero_pow hp, sub_zero]

/-- Finite-mesh conditional-expectation step bound on a probability space: for $0 \le T$,
$0 \le M$, $p \ne 0$, and an $(\mathcal{F}_t)$-strongly adapted process $B$ on $[0, T]$ with
$B_0 = 0$, nondecreasing paths, $B_t \le M$, and $P[B_T - B_t \mid \mathcal{F}_t] \le \delta$
almost surely on $[0, T]$, $\int_\Omega B_T^{p+1}\,\mathrm{d}P \le
(p + 1)\,\delta \int_\Omega B_T^p\,\mathrm{d}P +
(p + 1) \int_\Omega \Delta_n(B, T)\,B_T^p\,\mathrm{d}P$. -/
theorem khasminskii_bdd_grid_step_le [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℝ m0) {B : ℝ → Ω → ℝ} {T δ M : ℝ}
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hB0 : ∀ ω, B 0 ω = 0)
    (hB_mono : ∀ ω, MonotoneOn (fun t ↦ B t ω) (Icc 0 T))
    (hB_le : ∀ t ∈ Icc 0 T, ∀ ω, B t ω ≤ M)
    (hB_adapt : ∀ t ∈ Icc 0 T, StronglyMeasurable[ℱ t] (B t))
    (h_khas : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P, P[fun ω' ↦ B T ω' - B t ω' | ℱ t] ω ≤ δ)
    {p : ℕ} (hp : p ≠ 0) (n : ℕ) :
    (∫ ω, B T ω ^ (p + 1) ∂P) ≤ (p + 1 : ℝ) * δ * (∫ ω, B T ω ^ p ∂P) +
      (p + 1 : ℝ) * ∫ ω, khasminskiiMeshOsc B T n ω * B T ω ^ p ∂P := by
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hB_nn : ∀ t ∈ Icc 0 T, ∀ ω, 0 ≤ B t ω := fun t ht ω ↦
    nonneg_of_monotoneOn_Icc_of_zero (hB0 ω) (hB_mono ω) ht
  have hB_meas : ∀ t ∈ Icc 0 T, StronglyMeasurable (B t) := fun t ht ↦ (hB_adapt t ht).mono (ℱ.le t)
  -- Step 1: establish the pointwise convexity-telescoping upper bound along `khasminskiiGrid T n`.
  have h_pt : ∀ ω, B T ω ^ (p + 1) ≤ (p + 1 : ℝ) * (∑ k ∈ range (n + 1),
      (B (khasminskiiGrid T n (k + 1)) ω ^ p - B (khasminskiiGrid T n k) ω ^ p) *
        (B T ω - B (khasminskiiGrid T n (k + 1)) ω)) +
      (p + 1 : ℝ) * (khasminskiiMeshOsc B T n ω * B T ω ^ p) := fun ω ↦ by
    simpa only [khasminskiiGrid_add_one, mul_assoc] using pow_succ_le_sum_sub_pow_mul_tail_add
      (u := fun k ↦ B (khasminskiiGrid T n k) ω) hp (by rw [khasminskiiGrid_zero, hB0])
      (n := n + 1) (Δ := khasminskiiMeshOsc B T n ω)
      (fun k hk ↦ hB_mono ω (khasminskiiGrid_mem_Icc hT n hk.le)
        (khasminskiiGrid_mem_Icc hT n hk) (khasminskiiGrid_mono hT n k.le_succ))
      (fun k hk ↦ le_khasminskiiMeshOsc B T n ω hk)
  -- Step 2: verify integrability of all terms, integrate, and invoke the conditional sum bound.
  have h_term_int : ∀ k ∈ range (n + 1), Integrable (fun ω ↦
      (B (khasminskiiGrid T n (k + 1)) ω ^ p - B (khasminskiiGrid T n k) ω ^ p) *
        (B T ω - B (khasminskiiGrid T n (k + 1)) ω)) P := fun k hk ↦
    integrable_khasminskiiGrid_term hT hM hB0 hB_mono hB_le hB_meas p (mem_range.mp hk)
  have h_err_int : Integrable (fun ω ↦ khasminskiiMeshOsc B T n ω * B T ω ^ p) P :=
    integrable_mul_of_nonneg_of_le hM (stronglyMeasurable_khasminskiiMeshOsc hT hB_meas n)
      ((hB_meas T hTT).pow p) (fun ω ↦ khasminskiiMeshOsc_nonneg hT n (hB_mono ω))
      (fun ω ↦ pow_nonneg (hB_nn T hTT ω) p)
      (fun ω ↦ khasminskiiMeshOsc_le hT n (hB0 ω) (hB_mono ω) fun t ht ↦ hB_le t ht ω)
      (fun ω ↦ pow_le_pow_left₀ (hB_nn T hTT ω) (hB_le T hTT ω) p)
  have h_sum_int := integrable_finsetSum _ h_term_int
  have h_int_le := integral_mono
    (integrable_pow_of_bounded_monotone hB0 hB_mono hB_le hB_meas (p + 1) hTT)
    ((h_sum_int.const_mul (p + 1 : ℝ)).add (h_err_int.const_mul (p + 1 : ℝ))) h_pt
  dsimp only [Pi.add_apply, Pi.pow_apply] at h_int_le
  rw [integral_add (h_sum_int.const_mul _) (h_err_int.const_mul _), integral_const_mul,
    integral_const_mul, integral_finsetSum _ h_term_int] at h_int_le
  have h_sum_le := khasminskii_bdd_grid_sum_integral_le ℱ hT hM hB0 hB_mono hB_le hB_adapt h_khas
    hp n
  linarith [mul_le_mul_of_nonneg_left h_sum_le (by positivity : (0 : ℝ) ≤ p + 1)]

/-- Moment recursion $\int_\Omega B_T^{p+1}\,\mathrm{d}P \le (p + 1)\,\delta \int_\Omega
B_T^p\,\mathrm{d}P$ on a probability space for $0 \le T$, $0 \le M$, $p \in \mathbb{N}$, and a
continuous nondecreasing $(\mathcal{F}_t)$-strongly adapted process $B$ on $[0, T]$ with $B_0 = 0$,
$B_t \le M$, and $P[B_T - B_t \mid \mathcal{F}_t] \le \delta$ almost surely on $[0, T]$. -/
theorem khasminskii_bdd_moment_succ_le [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℝ m0) {B : ℝ → Ω → ℝ} {T δ M : ℝ}
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hB0 : ∀ ω, B 0 ω = 0)
    (hB_mono : ∀ ω, MonotoneOn (fun t ↦ B t ω) (Icc 0 T))
    (hB_cont : ∀ ω, ContinuousOn (fun t ↦ B t ω) (Icc 0 T))
    (hB_le : ∀ t ∈ Icc 0 T, ∀ ω, B t ω ≤ M)
    (hB_adapt : ∀ t ∈ Icc 0 T, StronglyMeasurable[ℱ t] (B t))
    (h_khas : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P, P[fun ω' ↦ B T ω' - B t ω' | ℱ t] ω ≤ δ)
    (p : ℕ) :
    (∫ ω, B T ω ^ (p + 1) ∂P) ≤ (p + 1 : ℝ) * δ * ∫ ω, B T ω ^ p ∂P := by
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hB_nn : ∀ t ∈ Icc 0 T, ∀ ω, 0 ≤ B t ω := fun t ht ω ↦
    nonneg_of_monotoneOn_Icc_of_zero (hB0 ω) (hB_mono ω) ht
  have hB_meas : ∀ t ∈ Icc 0 T, StronglyMeasurable (B t) := fun t ht ↦ (hB_adapt t ht).mono (ℱ.le t)
  rcases eq_or_ne p 0 with rfl | hp
  · -- Step 1 (`p = 0`): integrate the `t = 0` Khasminskii hypothesis via the tower property.
    simp only [pow_one, pow_zero, integral_const, probReal_univ, one_smul, Nat.cast_zero,
      zero_add, one_mul, mul_one]
    have h_eq : B T = fun ω ↦ B T ω - B 0 ω := funext fun ω ↦ by simp [hB0 ω]
    have : IsFiniteMeasure (P.trim (ℱ.le 0)) := isFiniteMeasure_trim (ℱ.le 0)
    rw [h_eq, ← integral_condExp (ℱ.le 0)]
    exact (integral_mono_ae integrable_condExp (integrable_const δ) (h_khas 0 h0T)).trans_eq
      (by simp)
  · -- Step 2 (`p ≠ 0`): send mesh size `n → ∞` in `khasminskii_bdd_grid_step_le` via DCT.
    have h_tend : Tendsto (fun n : ℕ ↦ (p + 1 : ℝ) * δ * (∫ ω, B T ω ^ p ∂P) +
        (p + 1 : ℝ) * ∫ ω, khasminskiiMeshOsc B T n ω * B T ω ^ p ∂P) atTop
        (𝓝 ((p + 1 : ℝ) * δ * ∫ ω, B T ω ^ p ∂P)) := by
      suffices h0 : Tendsto (fun n : ℕ ↦ ∫ ω, khasminskiiMeshOsc B T n ω * B T ω ^ p ∂P) atTop
          (𝓝 0) by simpa using tendsto_const_nhds.add (h0.const_mul (p + 1 : ℝ))
      have h_dom : Tendsto (fun n : ℕ ↦ ∫ ω, khasminskiiMeshOsc B T n ω * B T ω ^ p ∂P) atTop
          (𝓝 (∫ ω, Function.const Ω (0 : ℝ) ω ∂P)) :=
        tendsto_integral_of_dominated_convergence (Function.const Ω (M * M ^ p))
          (fun n ↦ ((stronglyMeasurable_khasminskiiMeshOsc hT hB_meas n).mul
            ((hB_meas T hTT).pow p)).aestronglyMeasurable)
          (integrable_const _) (fun n ↦ Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (khasminskiiMeshOsc_nonneg hT n (hB_mono ω))
              (pow_nonneg (hB_nn T hTT ω) p))]
            exact mul_le_mul
              (khasminskiiMeshOsc_le hT n (hB0 ω) (hB_mono ω) fun t ht ↦ hB_le t ht ω)
              (pow_le_pow_left₀ (hB_nn T hTT ω) (hB_le T hTT ω) p)
              (pow_nonneg (hB_nn T hTT ω) p) hM)
          (Eventually.of_forall fun ω ↦ by
            simpa using (tendsto_khasminskiiMeshOsc_zero hT ω (hB_mono ω) (hB_cont ω)).mul
              tendsto_const_nhds)
      simpa using h_dom
    exact ge_of_tendsto h_tend (Eventually.of_forall fun n ↦
      khasminskii_bdd_grid_step_le ℱ hT hM hB0 hB_mono hB_le hB_adapt h_khas hp n)

/-- Bounded Khasminskii exponential moment inequality on a probability space: for $0 \le T$,
$0 \le \delta < 1$, $0 \le M$, and a continuous nondecreasing $(\mathcal{F}_t)$-strongly adapted
process $B$ on $[0, T]$ with $B_0 = 0$, $B_t \le M$, and
$P[B_T - B_t \mid \mathcal{F}_t] \le \delta$ almost surely on $[0, T]$,
$\int_\Omega \exp(B_T)\,\mathrm{d}P \le (1 - \delta)^{-1}$. -/
theorem khasminskii_bdd_integral_exp_le_inv_one_sub [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℝ m0) {B : ℝ → Ω → ℝ} {T δ M : ℝ}
    (hT : 0 ≤ T) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hM : 0 ≤ M) (hB0 : ∀ ω, B 0 ω = 0)
    (hB_mono : ∀ ω, MonotoneOn (fun t ↦ B t ω) (Icc 0 T))
    (hB_cont : ∀ ω, ContinuousOn (fun t ↦ B t ω) (Icc 0 T))
    (hB_le : ∀ t ∈ Icc 0 T, ∀ ω, B t ω ≤ M)
    (hB_adapt : ∀ t ∈ Icc 0 T, StronglyMeasurable[ℱ t] (B t))
    (h_khas : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P, P[fun ω' ↦ B T ω' - B t ω' | ℱ t] ω ≤ δ) :
    (∫ ω, Real.exp (B T ω) ∂P) ≤ (1 - δ)⁻¹ := by
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hInt_exp : Integrable (fun ω ↦ Real.exp (B T ω)) P :=
    integrable_of_nonneg_of_le (Real.continuous_exp.comp_stronglyMeasurable
      ((hB_adapt T hTT).mono (ℱ.le T))) (fun ω ↦ Real.exp_nonneg (B T ω))
      (fun ω ↦ Real.exp_le_exp.mpr (hB_le T hTT ω))
  refine integral_exp_le_inv_one_sub_of_moment_le P hδ0 hδ1
    (fun ω ↦ nonneg_of_monotoneOn_Icc_of_zero (hB0 ω) (hB_mono ω) hTT) hInt_exp fun p ↦ ?_
  exact le_factorial_mul_pow_of_succ_le (M := fun q ↦ ∫ ω, B T ω ^ q ∂P) hδ0 (by simp)
    (fun q ↦ khasminskii_bdd_moment_succ_le ℱ hT hM hB0 hB_mono hB_cont hB_le hB_adapt
      h_khas q) p

/-- Continuous-time Khasminskii Lebesgue-integral exponential bound on a probability space: for
$0 \le T$, $0 \le \delta < 1$, and a continuous nondecreasing $(\mathcal{F}_t)$-strongly adapted
process $A$ on $[0, T]$ with $A_0 = 0$, $A_T$ $P$-integrable, and
$P[A_T - A_t \mid \mathcal{F}_t] \le \delta$ almost surely for all $t \in [0, T]$,
$\int_\Omega^- \exp(A_T)\,\mathrm{d}P \le (1 - \delta)^{-1}$. -/
theorem khasminskii_lintegral_exp_le_inv_one_sub [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℝ m0) {A : ℝ → Ω → ℝ} {T δ : ℝ}
    (hT : 0 ≤ T) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hA0 : ∀ ω, A 0 ω = 0)
    (hA_mono : ∀ ω, MonotoneOn (fun t ↦ A t ω) (Icc 0 T))
    (hA_cont : ∀ ω, ContinuousOn (fun t ↦ A t ω) (Icc 0 T))
    (hA_adapt : ∀ t ∈ Icc 0 T, StronglyMeasurable[ℱ t] (A t))
    (hA_int : Integrable (A T) P)
    (h_khas : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P, P[fun ω' ↦ A T ω' - A t ω' | ℱ t] ω ≤ δ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (A T ω)) ∂P) ≤ ENNReal.ofReal ((1 - δ)⁻¹) := by
  -- Step 1: reduce to the monotone supremum over truncated exponential integrands
  -- `exp (min (A T ω) M)`.
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  let f : ℕ → Ω → ℝ≥0∞ := fun M ω ↦ ENNReal.ofReal (Real.exp (min (A T ω) M))
  have hf_meas : ∀ M, Measurable (f M) := fun M ↦ ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (((hA_adapt T hTT).mono (ℱ.le T)).measurable.min measurable_const))
  have hf_mono : Monotone f := fun M₁ M₂ h12 ω ↦
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (min_le_min_left _ (by exact_mod_cast h12)))
  have hf_sup : ∀ ω, (⨆ M, f M ω) = ENNReal.ofReal (Real.exp (A T ω)) := fun ω ↦
    le_antisymm (iSup_le fun M ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (min_le_left _ _)))
      (let ⟨M, hM⟩ := exists_nat_ge (A T ω); le_trans (by simp [f, min_eq_left hM]) (le_iSup _ M))
  simp_rw [← hf_sup]
  rw [lintegral_iSup hf_meas hf_mono]
  refine iSup_le fun M ↦ ?_
  -- Step 2: verify the bounded Khasminskii hypotheses for the truncated process `min (A t ω) M`.
  let B : ℝ → Ω → ℝ := fun t ω ↦ min (A t ω) M
  have hBM_meas : ∀ s ∈ Icc 0 T, StronglyMeasurable (B s) := fun s hs ↦
    (((hA_adapt s hs).mono (ℱ.le s)).measurable.min measurable_const).stronglyMeasurable
  have h_int_M : Integrable (fun ω ↦ Real.exp (B T ω)) P :=
    integrable_of_nonneg_of_le (Real.continuous_exp.comp_stronglyMeasurable (hBM_meas T hTT))
      (fun ω ↦ Real.exp_nonneg (B T ω)) (fun ω ↦ Real.exp_le_exp.mpr (min_le_right (A T ω) M))
  have h_bdd_M : (∫ ω, Real.exp (B T ω) ∂P) ≤ (1 - δ)⁻¹ := by
    refine khasminskii_bdd_integral_exp_le_inv_one_sub ℱ hT hδ0 hδ1 (Nat.cast_nonneg M)
      (fun ω ↦ by simp [B, hA0 ω]) (fun ω s hs t ht hst ↦ min_le_min_right _ (hA_mono ω hs ht hst))
      (fun ω ↦ (hA_cont ω).inf continuousOn_const) (fun t _ ω ↦ min_le_right (A t ω) M)
      (fun t ht ↦ ((hA_adapt t ht).measurable.min measurable_const).stronglyMeasurable)
      fun t ht ↦ ?_
    have : IsFiniteMeasure (P.trim (ℱ.le t)) := isFiniteMeasure_trim (ℱ.le t)
    have hAt_int : Integrable (A t) P := Integrable.mono' hA_int
      ((hA_adapt t ht).mono (ℱ.le t)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (nonneg_of_monotoneOn_Icc_of_zero (hA0 ω) (hA_mono ω) ht)]
        exact hA_mono ω ht hTT ht.2)
    have hBM_int : ∀ s ∈ Icc 0 T, Integrable (B s) P := fun s hs ↦ integrable_of_nonneg_of_le
      (hBM_meas s hs) (fun ω ↦ le_min (nonneg_of_monotoneOn_Icc_of_zero (hA0 ω) (hA_mono ω) hs)
        (Nat.cast_nonneg M)) (fun ω ↦ min_le_right (A s ω) M)
    have h_inc_le : ∀ ω, B T ω - B t ω ≤ A T ω - A t ω := fun ω ↦ by
      have hle : A t ω ≤ A T ω := hA_mono ω ht hTT ht.2
      by_cases h1 : A t ω ≤ M
      · linarith [min_eq_left h1, min_le_left (A T ω) (M : ℝ)]
      · push Not at h1
        dsimp only [B]
        rw [min_eq_right (h1.le.trans hle), min_eq_right h1.le]
        linarith
    filter_upwards [condExp_mono (m := ℱ t) ((hBM_int T hTT).sub (hBM_int t ht))
      (hA_int.sub hAt_int) (Eventually.of_forall h_inc_le), h_khas t ht] with ω h1 h2
    exact h1.trans h2
  -- Step 3: pass from the Bochner integral of `exp (B T)` back to the Lebesgue integral.
  rw [← ofReal_integral_eq_lintegral_ofReal h_int_M
    (Eventually.of_forall fun ω ↦ Real.exp_nonneg (B T ω))]
  exact ENNReal.ofReal_le_ofReal h_bdd_M

/-- Automatic exponential integrability under Khasminskii's condition on a probability space: for
$0 \le T$, $0 \le \delta < 1$, and a continuous nondecreasing $(\mathcal{F}_t)$-strongly adapted
process $A$ on $[0, T]$ with $A_0 = 0$, $A_T$ $P$-integrable, and
$P[A_T - A_t \mid \mathcal{F}_t] \le \delta$ almost surely for all $t \in [0, T]$, $\exp(A_T)$ is
$P$-integrable without a priori exponential-integrability assumptions. -/
theorem integrable_exp_of_khasminskii [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℝ m0) {A : ℝ → Ω → ℝ} {T δ : ℝ}
    (hT : 0 ≤ T) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hA0 : ∀ ω, A 0 ω = 0)
    (hA_mono : ∀ ω, MonotoneOn (fun t ↦ A t ω) (Icc 0 T))
    (hA_cont : ∀ ω, ContinuousOn (fun t ↦ A t ω) (Icc 0 T))
    (hA_adapt : ∀ t ∈ Icc 0 T, StronglyMeasurable[ℱ t] (A t))
    (hA_int : Integrable (A T) P)
    (h_khas : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P, P[fun ω' ↦ A T ω' - A t ω' | ℱ t] ω ≤ δ) :
    Integrable (fun ω ↦ Real.exp (A T ω)) P := by
  have h_lint := khasminskii_lintegral_exp_le_inv_one_sub ℱ hT hδ0 hδ1 hA0 hA_mono hA_cont
    hA_adapt hA_int h_khas
  have hAT_meas : StronglyMeasurable (A T) := (hA_adapt T ⟨hT, le_rfl⟩).mono (ℱ.le T)
  exact ⟨(Real.continuous_exp.comp_stronglyMeasurable hAT_meas).aestronglyMeasurable (μ := P),
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦ Real.exp_nonneg _)).mpr
      (h_lint.trans_lt ENNReal.ofReal_lt_top)⟩

/-- Khasminskii's exponential moment theorem on a probability space: if $0 \le T$,
$0 \le \delta < 1$, and $A$ is a continuous nondecreasing $(\mathcal{F}_t)$-strongly adapted
process on $[0, T]$ with $A_0 = 0$, $A_T$ $P$-integrable, and
$P[A_T - A_t \mid \mathcal{F}_t] \le \delta$ almost surely for all $t \in [0, T]$, then
$\int_\Omega \exp(A_T(\omega))\,\mathrm{d}P(\omega) \le (1 - \delta)^{-1}$. -/
theorem khasminskii_integral_exp_le_inv_one_sub [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℝ m0) {A : ℝ → Ω → ℝ} {T δ : ℝ}
    (hT : 0 ≤ T) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hA0 : ∀ ω, A 0 ω = 0)
    (hA_mono : ∀ ω, MonotoneOn (fun t ↦ A t ω) (Icc 0 T))
    (hA_cont : ∀ ω, ContinuousOn (fun t ↦ A t ω) (Icc 0 T))
    (hA_adapt : ∀ t ∈ Icc 0 T, StronglyMeasurable[ℱ t] (A t))
    (hA_int : Integrable (A T) P)
    (h_khas : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P, P[fun ω' ↦ A T ω' - A t ω' | ℱ t] ω ≤ δ) :
    (∫ ω, Real.exp (A T ω) ∂P) ≤ (1 - δ)⁻¹ := by
  have h_lint := khasminskii_lintegral_exp_le_inv_one_sub ℱ hT hδ0 hδ1 hA0 hA_mono hA_cont
    hA_adapt hA_int h_khas
  have h_int := integrable_exp_of_khasminskii ℱ hT hδ0 hδ1 hA0 hA_mono hA_cont hA_adapt hA_int
    h_khas
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦ Real.exp_nonneg _)
    h_int.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_lint).trans_eq
    (ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_nonneg.mpr hδ1.le)))

/-- One-step Markov conditional expectation tower bound along the shifted time grid
$T_i = T - (k - i) T_\delta$: for a sub-$\sigma$-algebra $\mathcal{F}_i \le \mathcal{F}$ with
$\mu|_{\mathcal{F}_i}$ $\sigma$-finite, if $X_i(\omega) = \exp(A(T_i, \omega) - A(T_0, \omega))$ is
$\mathcal{F}_i$-strongly measurable and $\mu$-integrable, the increment
$\Delta_i(\omega) = \exp(A(T_i + T_\delta, \omega) - A(T_i, \omega))$ and $X_{i+1}$ are
$\mu$-integrable, and $\mu[\Delta_i \mid \mathcal{F}_i] \le c$ $\mu$-almost everywhere, then
$\int_\Omega \exp(A(T_{i+1}, \omega) - A(T_0, \omega))\,\mathrm{d}\mu \le c \int_\Omega
\exp(A(T_i, \omega) - A(T_0, \omega))\,\mathrm{d}\mu$. -/
theorem integral_exp_markovTimeGrid_succ_le {m_i : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} (hm : m_i ≤ m0) [SigmaFinite (μ.trim hm)] {A : ℝ → Ω → ℝ} {T Tδ c : ℝ}
    {k i : ℕ}
    (h_meas : StronglyMeasurable[m_i]
      (fun ω ↦ Real.exp (A (markovTimeGrid T Tδ k i) ω - A (markovTimeGrid T Tδ k 0) ω)))
    (h_int_prefix : Integrable
      (fun ω ↦ Real.exp (A (markovTimeGrid T Tδ k i) ω - A (markovTimeGrid T Tδ k 0) ω)) μ)
    (h_int_inc : Integrable
      (fun ω ↦ Real.exp (A (markovTimeGrid T Tδ k i + Tδ) ω - A (markovTimeGrid T Tδ k i) ω)) μ)
    (h_int_succ : Integrable
      (fun ω ↦ Real.exp (A (markovTimeGrid T Tδ k (i + 1)) ω - A (markovTimeGrid T Tδ k 0) ω)) μ)
    (h_cond_le : ∀ᵐ ω ∂μ,
      μ[fun ω' ↦
        Real.exp (A (markovTimeGrid T Tδ k i + Tδ) ω' - A (markovTimeGrid T Tδ k i) ω') | m_i] ω ≤
          c) :
    (∫ ω, Real.exp (A (markovTimeGrid T Tδ k (i + 1)) ω - A (markovTimeGrid T Tδ k 0) ω) ∂μ) ≤
      c * ∫ ω, Real.exp (A (markovTimeGrid T Tδ k i) ω - A (markovTimeGrid T Tδ k 0) ω) ∂μ := by
  let X := fun ω ↦ Real.exp (A (markovTimeGrid T Tδ k i) ω - A (markovTimeGrid T Tδ k 0) ω)
  let Δ := fun ω ↦ Real.exp (A (markovTimeGrid T Tδ k i + Tδ) ω - A (markovTimeGrid T Tδ k i) ω)
  have h_prod_eq :
      (fun ω ↦ Real.exp (A (markovTimeGrid T Tδ k (i + 1)) ω - A (markovTimeGrid T Tδ k 0) ω)) =
        fun ω ↦ X ω * Δ ω := funext fun ω ↦ by
    rw [markovTimeGrid_succ, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  rw [h_prod_eq]
  exact integral_mul_le_mul_integral_of_condExp_le hm (fun ω ↦ Real.exp_nonneg _) h_meas
    h_int_prefix h_int_inc (h_prod_eq ▸ h_int_succ) h_cond_le

/-- Terminal-horizon exponential integral bound at $T_k = T$ along the shifted grid
$T_i = T - (k - i) T_\delta$: if $\delta < 1$, $\mu(\Omega) \le 1$, $\mathcal{F}_i \le \mathcal{F}$
for $i < k$, $X_i(\omega) = \exp(A(T_i, \omega) - A(T_0, \omega))$ is $\mu$-integrable for all
$i \le k$ and $\mathcal{F}_i$-strongly measurable for $i < k$,
$\Delta_i(\omega) = \exp(A(T_i + T_\delta, \omega) - A(T_i, \omega))$ is $\mu$-integrable for
$i < k$, and $\mu[\Delta_i \mid \mathcal{F}_i] \le (1 - \delta)^{-1}$ $\mu$-almost everywhere for
$i < k$, then
$\int_\Omega \exp(A(T, \omega) - A(T_0, \omega))\,\mathrm{d}\mu \le (1 - \delta)^{-k}$. -/
theorem integral_exp_markovTimeGrid_self_le {m : ℕ → MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} {A : ℝ → Ω → ℝ} {T Tδ δ : ℝ} (hδ1 : δ < 1) {k : ℕ}
    (hμ : μ univ ≤ 1) (hm : ∀ i < k, m i ≤ m0)
    (h_meas : ∀ i < k, StronglyMeasurable[m i]
      (fun ω ↦ Real.exp (A (markovTimeGrid T Tδ k i) ω - A (markovTimeGrid T Tδ k 0) ω)))
    (h_int : ∀ i ≤ k, Integrable
      (fun ω ↦ Real.exp (A (markovTimeGrid T Tδ k i) ω - A (markovTimeGrid T Tδ k 0) ω)) μ)
    (h_int_inc : ∀ i < k, Integrable
      (fun ω ↦ Real.exp (A (markovTimeGrid T Tδ k i + Tδ) ω - A (markovTimeGrid T Tδ k i) ω)) μ)
    (h_cond_le : ∀ i < k, ∀ᵐ ω ∂μ,
      μ[fun ω' ↦
        Real.exp (A (markovTimeGrid T Tδ k i + Tδ) ω' - A (markovTimeGrid T Tδ k i) ω') | m i] ω ≤
          (1 - δ)⁻¹) :
    (∫ ω, Real.exp (A T ω - A (markovTimeGrid T Tδ k 0) ω) ∂μ) ≤ ((1 - δ)⁻¹) ^ k := by
  -- Step 1: establish finiteness of `μ` and the base case `j = 0`.
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  have ha0 : (∫ ω, Real.exp (A (markovTimeGrid T Tδ k 0) ω - A (markovTimeGrid T Tδ k 0) ω) ∂μ) ≤
      1 := by
    simp only [sub_self, Real.exp_zero, integral_const, smul_eq_mul, mul_one, Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hμ)
  -- Step 2: iterate the one-step Markov bound from `j = 0` to `j = k`.
  have h_iter : ∀ j ≤ k,
      (∫ ω, Real.exp (A (markovTimeGrid T Tδ k j) ω - A (markovTimeGrid T Tδ k 0) ω) ∂μ) ≤
        ((1 - δ)⁻¹) ^ j := by
    intro j hj
    induction j with
    | zero => simpa using ha0
    | succ j ih =>
      have hjk : j < k := Nat.lt_of_succ_le hj
      have : IsFiniteMeasure (μ.trim (hm j hjk)) := isFiniteMeasure_trim (hm j hjk)
      exact (integral_exp_markovTimeGrid_succ_le (hm j hjk) (h_meas j hjk) (h_int j hjk.le)
        (h_int_inc j hjk) (h_int (j + 1) hj) (h_cond_le j hjk)).trans
        ((mul_le_mul_of_nonneg_left (ih hjk.le) (inv_pos.mpr (sub_pos.mpr hδ1)).le).trans_eq
          (pow_succ' _ j).symm)
  simpa only [markovTimeGrid_self] using h_iter k le_rfl

end ProcessBounds

/-! ### Active linear-drift example on $\mathbb{R}$ -/

section Examples

/-- Active example on the nontrivial measurable carrier $\mathbb{R}$ showing simultaneous
satisfaction of all hypotheses of Khasminskii's continuous-time exponential moment theorem at
horizon $T = 1$ and bound $\delta = 1 / 2$ via $A(t, \omega) = \frac{1}{2} \max(t, 0)$, with
$A(1, 0) = 1 / 2 > 0$ and $\int_{\mathbb{R}} \exp(A(1, \omega))\,\mathrm{d}P(\omega) \le
(1 - 1 / 2)^{-1}$. -/
theorem exists_khasminskii_process :
    ∃ (P : Measure ℝ) (ℱ : Filtration ℝ (inferInstance : MeasurableSpace ℝ)) (A : ℝ → ℝ → ℝ),
      IsProbabilityMeasure P ∧
      (∀ ω, A 0 ω = 0) ∧
      (∀ ω, MonotoneOn (fun t ↦ A t ω) (Icc 0 1)) ∧
      (∀ ω, ContinuousOn (fun t ↦ A t ω) (Icc 0 1)) ∧
      (∀ t, t ∈ Icc (0 : ℝ) 1 → StronglyMeasurable[ℱ t] (A t)) ∧
      Integrable (A 1) P ∧
      (∀ t, t ∈ Icc (0 : ℝ) 1 →
        ∀ᵐ ω ∂P, P[fun ω' ↦ A 1 ω' - A t ω' | ℱ t] ω ≤ (1 / 2 : ℝ)) ∧
      A 1 0 = 1 / 2 ∧
      0 < A 1 0 ∧
      (∫ ω, Real.exp (A 1 ω) ∂P) ≤ (1 - (1 / 2 : ℝ))⁻¹ := by
  -- Step 1: instantiate the Dirac law at `0`, constant filtration, and linear drift
  -- `t ↦ max t 0 / 2`.
  let P : Measure ℝ := Measure.dirac (0 : ℝ)
  let mR : MeasurableSpace ℝ := inferInstance
  let ℱ : Filtration ℝ mR := Filtration.const ℝ mR le_rfl
  let A : ℝ → ℝ → ℝ := fun t ↦ Function.const ℝ ((1 / 2 : ℝ) * max t 0)
  have hA0 : ∀ ω, A 0 ω = 0 := fun ω ↦ by simp [A]
  have hA_mono : ∀ ω, MonotoneOn (fun t ↦ A t ω) (Icc 0 1) :=
    fun ω s _ t _ hst ↦ mul_le_mul_of_nonneg_left (max_le_max_right 0 hst) (by positivity)
  have hA_cont : ∀ ω, ContinuousOn (fun t ↦ A t ω) (Icc 0 1) :=
    fun ω ↦ (continuous_const.mul (continuous_id.max continuous_const)).continuousOn
  have hA_adapt : ∀ t, t ∈ Icc (0 : ℝ) 1 → StronglyMeasurable[ℱ t] (A t) :=
    fun t _ ↦ stronglyMeasurable_const
  have hA_int : Integrable (A 1) P := integrable_const _
  -- Step 2: bound `P[A 1 - A t | ℱ t] ≤ 1 / 2` and apply `khasminskii_integral_exp_le_inv_one_sub`.
  have h_khas : ∀ t, t ∈ Icc (0 : ℝ) 1 →
      ∀ᵐ ω ∂P, P[fun ω' ↦ A 1 ω' - A t ω' | ℱ t] ω ≤ (1 / 2 : ℝ) := by
    intro t ht
    have hsub_int : Integrable (fun ω' ↦ A 1 ω' - A t ω') P :=
      (integrable_const ((1 / 2 : ℝ) * max 1 0)).sub (integrable_const ((1 / 2 : ℝ) * max t 0))
    have hle : (fun ω' ↦ A 1 ω' - A t ω') ≤ᵐ[P] Function.const ℝ (1 / 2 : ℝ) :=
      Eventually.of_forall fun ω' ↦ by
        dsimp only [A, Function.const_apply]
        rw [max_eq_left zero_le_one, max_eq_left ht.1]
        linarith [ht.1, ht.2]
    filter_upwards [condExp_mono (m := ℱ t) hsub_int (integrable_const (1 / 2 : ℝ)) hle] with ω hω
    rw [condExp_const (ℱ.le t) (1 / 2 : ℝ)] at hω
    exact hω
  refine ⟨P, ℱ, A, inferInstance, hA0, hA_mono, hA_cont, hA_adapt, hA_int, h_khas,
    by norm_num [A], by norm_num [A], ?_⟩
  exact khasminskii_integral_exp_le_inv_one_sub ℱ zero_le_one (by norm_num) (by norm_num)
    hA0 hA_mono hA_cont hA_adapt hA_int h_khas

end Examples

end PaperLib.ProbabilityTheory
