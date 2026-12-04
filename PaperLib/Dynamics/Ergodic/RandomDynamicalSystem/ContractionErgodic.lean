/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.RandomDynamicalSystem.Letac

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Breiman's Ergodic Theorem and Uniform Typicality for Random Contraction Orbits

This module proves Breiman's ergodic theorem for i.i.d. continuous random dynamical systems on
compact metric Borel spaces and deduces uniform typicality of random contraction orbits across all
initial conditions:

1. **Exponential martingale-difference bound** (`Dynamics.integral_exp_martingaleSum_le`):
   Hoeffding's lemma and step independence yield the exponential moment bound
   $\mathbb{E}[\exp(t \sum_{k=0}^{N-1} D_k)] \le \exp(2 N \|g\|_\infty^2 t^2)$ for the
   martingale-difference increments $D_k(\omega) = g(\varphi(k + 1, \omega, x_0)) -
   (K g)(\varphi(k, \omega, x_0))$.
2. **Breiman's ergodic theorem** (`Dynamics.ae_invariant_of_mapClusterPt_discreteEmpirical`):
   for any i.i.d. continuous RDS $\varphi$ on a compact metric Borel space $M$ and any initial
   point $x_0 \in M$, for $P$-almost every $\omega \in \Omega$, every weak-$*$ cluster point
   $\mu \in \mathcal{P}(M)$ of the empirical probability measures
   $T^{-1} \sum_{t=0}^{T-1} \delta_{\varphi(t, \omega, x_0)}$ is stationary for
   `Dynamics.rdsTransitionKernel`.
3. **Unique stationary convergence** (`Dynamics.ae_tendsto_discreteEmpirical_of_unique_stationary`):
   combining Breiman's ergodic theorem with Prokhorov compactness of `ProbabilityMeasure M`, when
   the transition kernel admits a unique stationary probability measure $m$, the empirical measures
   converge weakly to $m$ almost surely.
4. **Uniform typicality of random contraction orbits**
   (`Dynamics.exists_ae_forall_tendsto_discreteEmpirical_of_isUniformContractionRDS`):
   for any uniform contraction RDS with contraction rate $r \in [0, 1)$ on a nonempty compact
   metric Borel space $M$, there exists a single measurable full-measure event
   $\Omega_* \subseteq \Omega$ ($P(\Omega_*) = 1$) such that for every $\omega \in \Omega_*$
   and every initial point $x \in M$, the empirical measures along $t \mapsto \varphi(t, \omega, x)$
   converge weakly to the unique stationary measure $P.\mathrm{map}(\pi_p)$.

## Main results

* `Dynamics.integral_exp_martingaleSum_le`: exponential MGF bound for the martingale-difference sum
  associated to a bounded continuous observable along an i.i.d. continuous RDS orbit.
* `Dynamics.ae_invariant_of_mapClusterPt_discreteEmpirical`: Breiman's ergodic theorem for i.i.d.
  continuous RDS on compact metric Borel spaces.
* `Dynamics.ae_tendsto_discreteEmpirical_of_unique_stationary`: almost-sure weak convergence of
  empirical measures under a unique stationary probability measure.
* `Dynamics.exists_ae_forall_tendsto_discreteEmpirical_of_isUniformContractionRDS`: uniform
  typicality of random contraction orbits across all initial conditions on a single full-measure
  measurable event $\Omega_*$.

## References

* L. Breiman, *The strong law of large numbers for a class of Markov chains*,
  Ann. Math. Statist. **31** (1960), 801–803, `doi:10.1214/aoms/1177705810`.
* P. Diaconis and D. Freedman, *Iterated random functions*,
  SIAM Rev. **41** (1999), 45–76, `doi:10.1137/s0036144598338446`.
* Y. Kifer, *Ergodic Theory of Random Transformations*,
  Birkhäuser, Boston, 1986, `doi:10.1007/978-1-4684-9175-3`.
* L. Arnold, *Random Dynamical Systems*,
  Springer-Verlag, Berlin, 1998, `doi:10.1007/978-3-662-12878-7`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed.,
  Springer, Cham, 2021, `doi:10.1007/978-3-030-61871-1`.

## Tags

random dynamical system, Breiman ergodic theorem, empirical measure, Hoeffding bound,
uniform contraction, Letac principle
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Dynamics

/-! ### 1. Breiman's Ergodic Theorem and Unique Stationary Convergence -/

section BreimanErgodic

variable {Ω M : Type*} [MeasurableSpace Ω] [MetricSpace M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]

omit [CompactSpace M] [BorelSpace M] in
private lemma abs_integral_bcf_le_norm {μ : Measure M} [IsProbabilityMeasure μ]
    (g : BoundedContinuousFunction M ℝ) : |∫ y, g y ∂μ| ≤ ‖g‖ := by
  rw [← Real.norm_eq_abs]
  calc ‖∫ y, g y ∂μ‖
      ≤ ∫ y, ‖g y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _, ‖g‖ ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun y ↦ g.norm_coe_le_norm y)
    _ = ‖g‖ := by simp

omit [CompactSpace M] [BorelSpace M] in
private lemma abs_sub_integral_bcf_le {μ : Measure M} [IsProbabilityMeasure μ]
    (g : BoundedContinuousFunction M ℝ) (x : M) :
    |g x - ∫ y, g y ∂μ| ≤ 2 * ‖g‖ := by
  calc |g x - ∫ y, g y ∂μ|
      ≤ |g x| + |∫ y, g y ∂μ| := abs_sub _ _
    _ ≤ ‖g‖ + ‖g‖ := add_le_add (g.norm_coe_le_norm x) (abs_integral_bcf_le_norm g)
    _ = 2 * ‖g‖ := by ring

omit [CompactSpace M] in
private lemma abs_integral_bcf_sub_le_dist {μ : Measure M} [IsProbabilityMeasure μ]
    (g₁ g₂ : BoundedContinuousFunction M ℝ) :
    |(∫ x, g₁ x ∂μ) - ∫ x, g₂ x ∂μ| ≤ dist g₁ g₂ := by
  rw [← integral_sub (g₁.integrable _) (g₂.integrable _), ← Real.norm_eq_abs]
  calc ‖∫ x, (g₁ x - g₂ x) ∂μ‖
      ≤ ∫ x, ‖g₁ x - g₂ x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _, dist g₁ g₂ ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun x ↦ by
            simpa [Real.dist_eq] using
              BoundedContinuousFunction.dist_coe_le_dist (f := g₁) (g := g₂) x)
    _ = dist g₁ g₂ := by simp

/-- Helper: measurable reconstruction of the finite orbit `(φ 0 ω x₀, ..., φ N ω x₀)` from the
first `N` one-step continuous maps `(rdsStepMap 0 ω, ..., rdsStepMap (N - 1) ω)`. -/
private def rdsPrefixEval (x₀ : M) :
    ∀ n : ℕ, (Finset.range n → C(M, M)) → M
  | 0, _ => x₀
  | k + 1, f =>
      f ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩
        (rdsPrefixEval x₀ k fun i ↦ f ⟨i.1, Finset.mem_range.mpr
          (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))⟩)

private lemma measurable_rdsPrefixEval (x₀ : M) (n : ℕ) :
    Measurable (rdsPrefixEval x₀ n) := by
  induction n with
  | zero => exact measurable_const
  | succ k ih =>
    have h1 : Measurable fun f : Finset.range (k + 1) → C(M, M) ↦
        f ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩ :=
      measurable_pi_apply _
    have h2 : Measurable fun f : Finset.range (k + 1) → C(M, M) ↦
        fun i : Finset.range k ↦ f ⟨i.1, Finset.mem_range.mpr
          (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))⟩ :=
      Measurable.of_eval fun i ↦ measurable_pi_apply _
    exact continuous_eval.measurable.comp (h1.prodMk (ih.comp h2))

omit [CompactSpace M] [BorelSpace M] in
private lemma rdsPrefixEval_eq {P : Measure Ω} {θ : Ω → Ω} {φ : ℕ → Ω → M → M}
    (h : IsIIDContinuousRDS P θ φ) (x₀ : M) (n : ℕ) (ω : Ω) :
    rdsPrefixEval x₀ n (fun i : Finset.range n ↦ rdsStepMap θ φ h.continuous_one i.1 ω) =
      φ n ω x₀ := by
  induction n with
  | zero =>
    exact (h.isRandomCocycle.apply_zero ω x₀).symm
  | succ k ih =>
    change rdsStepMap θ φ h.continuous_one k ω
      (rdsPrefixEval x₀ k (fun i : Finset.range k ↦ rdsStepMap θ φ h.continuous_one i.1 ω)) =
      φ (k + 1) ω x₀
    rw [ih, rdsStepMap_apply, ← h.isRandomCocycle.apply_succ k ω x₀]

/-- Exponential moment-generating-function bound for the martingale-difference sum
$\sum_{k=0}^{N-1} \bigl(g(\varphi(k+1, \omega, x_0)) - (K g)(\varphi(k, \omega, x_0))\bigr)$
associated with an i.i.d. continuous random dynamical system. -/
theorem integral_exp_martingaleSum_le {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : Ω → Ω} {φ : ℕ → Ω → M → M} (h : IsIIDContinuousRDS P θ φ)
    (x₀ : M) (g : BoundedContinuousFunction M ℝ) (N : ℕ) (t : ℝ) :
    let K := rdsTransitionKernel P φ (h.isRandomCocycle.measurable 1)
    let D : ℕ → Ω → ℝ := fun k ω ↦ g (φ (k + 1) ω x₀) - ∫ y, g y ∂(K (φ k ω x₀))
    ∫ ω, Real.exp (t * ∑ k ∈ Finset.range N, D k ω) ∂P ≤
      Real.exp (2 * (N : ℝ) * ‖g‖ ^ 2 * t ^ 2) := by
  intro K D
  have hm_step : ∀ k : ℕ, Measurable (rdsStepMap θ φ h.continuous_one k) :=
    fun k ↦ measurable_rdsStepMap h.measurePreserving.measurable
      (h.isRandomCocycle.measurable 1) h.continuous_one k
  have hKg_cont : Continuous (fun x : M ↦ ∫ y, g y ∂(K x)) :=
    (isWeakFellerKernel_rdsTransitionKernel (h.isRandomCocycle.measurable 1)
      h.continuous_one).continuous_integral g
  induction N with
  | zero =>
    simp
  | succ N ih =>
    -- Step 1: Express the prefix sum and `φ N ω x₀` as measurable functions of steps `0..N-1`.
    let hist : Ω → (Finset.range N → C(M, M)) :=
      fun ω i ↦ rdsStepMap θ φ h.continuous_one i.1 ω
    have hm_hist : Measurable hist := Measurable.of_eval fun i ↦ hm_step i.1
    let restrictPrefix : ∀ k : ℕ, k ≤ N →
        (Finset.range N → C(M, M)) → (Finset.range k → C(M, M)) :=
      fun k hk f i ↦ f ⟨i.1, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp i.2) hk)⟩
    have hm_restr : ∀ k (hk : k ≤ N), Measurable (restrictPrefix k hk) :=
      fun k hk ↦ Measurable.of_eval fun i ↦ measurable_pi_apply _
    let Sfn : (Finset.range N → C(M, M)) → ℝ := fun f ↦
      ∑ k : Fin N,
        (g (rdsPrefixEval x₀ (k.1 + 1) (restrictPrefix (k.1 + 1) k.isLt f)) -
          ∫ y, g y ∂(K (rdsPrefixEval x₀ k.1 (restrictPrefix k.1 (Nat.le_of_lt k.isLt) f))))
    have hm_Sfn : Measurable Sfn := by
      refine Finset.measurable_sum _ fun k _ ↦ ?_
      exact (g.continuous.measurable.comp ((measurable_rdsPrefixEval x₀ (k.1 + 1)).comp
        (hm_restr (k.1 + 1) k.isLt))).sub
        (hKg_cont.measurable.comp ((measurable_rdsPrefixEval x₀ k.1).comp
          (hm_restr k.1 (Nat.le_of_lt k.isLt))))
    have hSfn_eq : ∀ ω, Sfn (hist ω) = ∑ k ∈ Finset.range N, D k ω := by
      intro ω
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [D]
      have h1 : rdsPrefixEval x₀ (k.1 + 1) (restrictPrefix (k.1 + 1) k.isLt (hist ω)) =
          φ (k.1 + 1) ω x₀ := rdsPrefixEval_eq h x₀ (k.1 + 1) ω
      have h2 : rdsPrefixEval x₀ k.1 (restrictPrefix k.1 (Nat.le_of_lt k.isLt) (hist ω)) =
          φ k.1 ω x₀ := rdsPrefixEval_eq h x₀ k.1 ω
      rw [h1, h2]
    let Xfn : (Finset.range N → C(M, M)) → M := rdsPrefixEval x₀ N
    have hXfn_eq : ∀ ω, Xfn (hist ω) = φ N ω x₀ := rdsPrefixEval_eq h x₀ N
    -- Step 2: Independence of `rdsStepMap N` from the prefix `hist`.
    have hdisj : Disjoint ({N} : Finset ℕ) (Finset.range N) := by simp
    have hind_N : IndepFun (rdsStepMap θ φ h.continuous_one N) hist P := by
      have hind_f := h.iIndepFun_stepMap.indepFun_finset {N} (Finset.range N) hdisj hm_step
      have hev : Measurable
          (fun f : ({N} : Finset ℕ) → C(M, M) ↦ f ⟨N, Finset.mem_singleton_self N⟩) :=
        measurable_pi_apply _
      exact hind_f.comp hev measurable_id
    -- Step 3: Set up the product integrand `F` and establish its uniform bound / integrability.
    let F : C(M, M) × (Finset.range N → C(M, M)) → ℝ := fun q ↦
      Real.exp (t * Sfn q.2) * Real.exp (t * (g (q.1 (Xfn q.2)) - ∫ y, g y ∂(K (Xfn q.2))))
    have hF_eq : ∀ ω, Real.exp (t * ∑ k ∈ Finset.range (N + 1), D k ω) =
        F (rdsStepMap θ φ h.continuous_one N ω, hist ω) := by
      intro ω
      rw [Finset.sum_range_succ, mul_add, Real.exp_add]
      dsimp only [F, D]
      rw [hSfn_eq ω, hXfn_eq ω, rdsStepMap_apply, h.isRandomCocycle.apply_succ N ω x₀]
    have hm_F : Measurable F := by
      have hm1 : Measurable fun q : C(M, M) × (Finset.range N → C(M, M)) ↦
          Real.exp (t * Sfn q.2) :=
        Real.continuous_exp.measurable.comp
          (measurable_const.mul (hm_Sfn.comp measurable_snd))
      have hm2 : Measurable fun q : C(M, M) × (Finset.range N → C(M, M)) ↦
          Real.exp (t * (g (q.1 (Xfn q.2)) - ∫ y, g y ∂(K (Xfn q.2)))) := by
        have hev : Measurable fun q : C(M, M) × (Finset.range N → C(M, M)) ↦ q.1 (Xfn q.2) :=
          continuous_eval.measurable.comp
            (measurable_fst.prodMk ((measurable_rdsPrefixEval x₀ N).comp measurable_snd))
        exact Real.continuous_exp.measurable.comp (measurable_const.mul
          ((g.continuous.measurable.comp hev).sub
            (hKg_cont.measurable.comp ((measurable_rdsPrefixEval x₀ N).comp measurable_snd))))
      exact hm1.mul hm2
    have hS_bd : ∀ h_val : Finset.range N → C(M, M), |Sfn h_val| ≤ (N : ℝ) * (2 * ‖g‖) := by
      intro h_val
      dsimp only [Sfn]
      calc |∑ k : Fin N, _|
          ≤ ∑ k : Fin N,
              |g (rdsPrefixEval x₀ (k.1 + 1) (restrictPrefix (k.1 + 1) k.isLt h_val)) -
                ∫ y, g y ∂(K (rdsPrefixEval x₀ k.1
                  (restrictPrefix k.1 (Nat.le_of_lt k.isLt) h_val)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin N, (2 * ‖g‖) :=
            Finset.sum_le_sum fun k _ ↦ abs_sub_integral_bcf_le g _
        _ = (N : ℝ) * (2 * ‖g‖) := by simp
    have hF_bd : ∀ q : C(M, M) × (Finset.range N → C(M, M)),
        ‖F q‖ ≤ Real.exp (|t| * ((N + 1 : ℝ) * (2 * ‖g‖))) := by
      intro q
      have hpos : 0 ≤ F q := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg hpos]
      dsimp only [F]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : t * Sfn q.2 ≤ |t| * ((N : ℝ) * (2 * ‖g‖)) :=
        (le_abs_self _).trans
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hS_bd q.2) (abs_nonneg t))
      have h2 : t * (g (q.1 (Xfn q.2)) - ∫ y, g y ∂(K (Xfn q.2))) ≤ |t| * (2 * ‖g‖) :=
        (le_abs_self _).trans
          (by rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (abs_sub_integral_bcf_le g _) (abs_nonneg t))
      linarith
    have hF_int : Integrable F
        ((P.map (rdsStepMap θ φ h.continuous_one N)).prod (P.map hist)) :=
      Integrable.of_bound hm_F.aestronglyMeasurable
        (Real.exp (|t| * ((N + 1 : ℝ) * (2 * ‖g‖)))) (Filter.Eventually.of_forall hF_bd)
    -- Step 4: Hoeffding's lemma for the inner integral at any fixed `x : M`.
    have hinner_hoeff : ∀ x : M,
        ∫ f, Real.exp (t * (g (f x) - ∫ y, g y ∂(K x)))
            ∂(P.map (rdsStepMap θ φ h.continuous_one N)) ≤
          Real.exp (2 * ‖g‖ ^ 2 * t ^ 2) := by
      intro x
      rw [h.map_rdsStepMap N]
      have hm0 : Measurable (rdsStepMap θ φ h.continuous_one 0) := hm_step 0
      have hmeas_ev : Measurable fun f : C(M, M) ↦
          Real.exp (t * (g (f x) - ∫ y, g y ∂(K x))) :=
        Real.continuous_exp.measurable.comp (measurable_const.mul
          ((g.continuous.measurable.comp (ContinuousMap.measurable_eval x)).sub measurable_const))
      rw [integral_map hm0.aemeasurable hmeas_ev.aestronglyMeasurable]
      let Z : Ω → ℝ := fun ω ↦ g (φ 1 ω x) - ∫ y, g y ∂(K x)
      have hZ_meas : Measurable Z :=
        (g.continuous.measurable.comp (h.isRandomCocycle.measurable_eval 1 x)).sub measurable_const
      have hZ_mem : ∀ᵐ ω ∂P, Z ω ∈ Set.Icc (-(2 * ‖g‖)) (2 * ‖g‖) :=
        Filter.Eventually.of_forall fun ω ↦ abs_le.mp (abs_sub_integral_bcf_le g (φ 1 ω x))
      have hZ_mean : ∫ ω, Z ω ∂P = 0 := by
        dsimp only [Z]
        have hint_g : Integrable (fun ω ↦ g (φ 1 ω x)) P :=
          Integrable.of_bound
            (g.continuous.measurable.comp
              (h.isRandomCocycle.measurable_eval 1 x)).aestronglyMeasurable
            ‖g‖ (Filter.Eventually.of_forall fun ω ↦ g.norm_coe_le_norm _)
        rw [integral_sub hint_g (integrable_const _), integral_const, probReal_univ,
          one_smul, integral_rdsTransitionKernel (h.isRandomCocycle.measurable 1) g g.continuous x,
          sub_self]
      have hsg :=
        hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hZ_meas.aemeasurable hZ_mem hZ_mean
      have hmgf := hsg.mgf_le t
      have hparam : (((‖(2 * ‖g‖) - (-(2 * ‖g‖))‖₊ : ℝ≥0) / 2) ^ 2 : ℝ≥0) =
          4 * ‖g‖ ^ 2 := by
        have h4 : (2 * ‖g‖) - (-(2 * ‖g‖)) = 4 * ‖g‖ := by ring
        have hnn : 0 ≤ 4 * ‖g‖ := by positivity
        simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, h4,
          Real.norm_eq_abs, abs_of_nonneg hnn]
        ring
      have hle : ∫ ω, Real.exp (t * Z ω) ∂P ≤ Real.exp (2 * ‖g‖ ^ 2 * t ^ 2) := by
        calc ∫ ω, Real.exp (t * Z ω) ∂P
            = mgf Z P t := rfl
          _ ≤ Real.exp (↑(((‖(2 * ‖g‖) - -(2 * ‖g‖)‖₊ / 2) ^ 2 : ℝ≥0)) * t ^ 2 / 2) := hmgf
          _ = Real.exp (2 * ‖g‖ ^ 2 * t ^ 2) := by
              rw [hparam]
              ring_nf
      simpa [Z, rdsStepMap_apply] using hle
    -- Step 5: Apply Fubini, the inner Hoeffding bound, and the induction hypothesis.
    calc ∫ ω, Real.exp (t * ∑ k ∈ Finset.range (N + 1), D k ω) ∂P
        = ∫ ω, F (rdsStepMap θ φ h.continuous_one N ω, hist ω) ∂P := by
            refine integral_congr_ae (Filter.Eventually.of_forall hF_eq)
      _ = ∫ q, F q ∂(P.map fun ω ↦ (rdsStepMap θ φ h.continuous_one N ω, hist ω)) :=
            (integral_map ((hm_step N).prodMk hm_hist).aemeasurable
              hm_F.aestronglyMeasurable).symm
      _ = ∫ q, F q ∂((P.map (rdsStepMap θ φ h.continuous_one N)).prod (P.map hist)) := by
            rw [hind_N.map_prod_eq_prod_map_map (hm_step N).aemeasurable hm_hist.aemeasurable]
      _ = ∫ h_val, ∫ f, F (f, h_val) ∂(P.map (rdsStepMap θ φ h.continuous_one N))
            ∂(P.map hist) := integral_prod_symm F hF_int
      _ = ∫ h_val, Real.exp (t * Sfn h_val) *
            (∫ f, Real.exp (t * (g (f (Xfn h_val)) - ∫ y, g y ∂(K (Xfn h_val))))
              ∂(P.map (rdsStepMap θ φ h.continuous_one N))) ∂(P.map hist) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun h_val ↦ ?_)
            dsimp only [F]
            exact integral_const_mul _ _
      _ ≤ ∫ h_val, Real.exp (t * Sfn h_val) * Real.exp (2 * ‖g‖ ^ 2 * t ^ 2) ∂(P.map hist) := by
            refine integral_mono_of_nonneg ?_ ?_ ?_
            · refine Filter.Eventually.of_forall fun h_val ↦ mul_nonneg (Real.exp_pos _).le ?_
              exact integral_nonneg fun _ ↦ (Real.exp_pos _).le
            · refine Integrable.of_bound ?_
                (Real.exp (|t| * ((N : ℝ) * (2 * ‖g‖))) * Real.exp (2 * ‖g‖ ^ 2 * t ^ 2))
                (Filter.Eventually.of_forall fun h_val ↦ ?_)
              · exact ((Real.continuous_exp.measurable.comp
                  (measurable_const.mul hm_Sfn)).mul measurable_const).aestronglyMeasurable
              · rw [Real.norm_eq_abs, abs_of_nonneg
                  (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
                refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
                exact (le_abs_self _).trans
                  (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hS_bd h_val) (abs_nonneg t))
            · exact Filter.Eventually.of_forall fun h_val ↦
                mul_le_mul_of_nonneg_left (hinner_hoeff (Xfn h_val)) (Real.exp_pos _).le
      _ = (∫ h_val, Real.exp (t * Sfn h_val) ∂(P.map hist)) * Real.exp (2 * ‖g‖ ^ 2 * t ^ 2) :=
            integral_mul_const _ _
      _ = (∫ ω, Real.exp (t * ∑ k ∈ Finset.range N, D k ω) ∂P) *
            Real.exp (2 * ‖g‖ ^ 2 * t ^ 2) := by
            congr 1
            have hm_expS : Measurable fun h_val : Finset.range N → C(M, M) ↦
                Real.exp (t * Sfn h_val) :=
              Real.continuous_exp.measurable.comp (measurable_const.mul hm_Sfn)
            rw [integral_map hm_hist.aemeasurable hm_expS.aestronglyMeasurable]
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
            change Real.exp (t * Sfn (hist ω)) = Real.exp (t * ∑ k ∈ Finset.range N, D k ω)
            rw [hSfn_eq ω]
      _ ≤ Real.exp (2 * (N : ℝ) * ‖g‖ ^ 2 * t ^ 2) * Real.exp (2 * ‖g‖ ^ 2 * t ^ 2) :=
            mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = Real.exp (2 * ((N + 1 : ℕ) : ℝ) * ‖g‖ ^ 2 * t ^ 2) := by
            rw [← Real.exp_add]
            congr 1
            push_cast
            ring

/-- Helper: almost-sure convergence of the empirical martingale-difference average to zero for a
fixed bounded continuous observable `g`. -/
private lemma ae_tendsto_martingaleAvg_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : Ω → Ω} {φ : ℕ → Ω → M → M} (h : IsIIDContinuousRDS P θ φ)
    (x₀ : M) (g : BoundedContinuousFunction M ℝ) :
    let K := rdsTransitionKernel P φ (h.isRandomCocycle.measurable 1)
    let D : ℕ → Ω → ℝ := fun k ω ↦ g (φ (k + 1) ω x₀) - ∫ y, g y ∂(K (φ k ω x₀))
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, D k ω) atTop (𝓝 0) := by
  intro K D
  have hKg_cont : Continuous (fun x : M ↦ ∫ y, g y ∂(K x)) :=
    (isWeakFellerKernel_rdsTransitionKernel (h.isRandomCocycle.measurable 1)
      h.continuous_one).continuous_integral g
  have hD_meas : ∀ k, Measurable (D k) := fun k ↦
    (g.continuous.measurable.comp (h.isRandomCocycle.measurable_eval (k + 1) x₀)).sub
      (hKg_cont.measurable.comp (h.isRandomCocycle.measurable_eval k x₀))
  have hD_bd : ∀ k ω, |D k ω| ≤ 2 * ‖g‖ := fun k ω ↦ abs_sub_integral_bcf_le g _
  -- Step 1: Handle `‖g‖ = 0` directly; otherwise apply Chernoff + Borel–Cantelli.
  by_cases hg0 : ‖g‖ = 0
  · refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hzero : ∀ N : ℕ, (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, D k ω = 0 := by
      intro N
      have hDk : ∀ k, D k ω = 0 := fun k ↦ by
        have hle := hD_bd k ω
        rw [hg0, mul_zero] at hle
        exact abs_nonpos_iff.mp hle
      simp [hDk]
    simp_rw [hzero]
    exact tendsto_const_nhds
  -- Step 2: For each `ε = 1 / (m + 1)`, bound the tail event via Chernoff and Borel–Cantelli.
  have htail : ∀ m : ℕ,
      ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
        |(N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, D k ω| < ((m + 1 : ℕ) : ℝ)⁻¹ := by
    intro m
    set ε : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹
    have hε : 0 < ε := by positivity
    let E : ℕ → Set Ω := fun N ↦ {ω | ε ≤ |(N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, D k ω|}
    set c : ℝ := ε ^ 2 / (8 * ‖g‖ ^ 2) with hc_def
    have hc : 0 < c := by positivity
    have hE_le : ∀ N : ℕ, 1 ≤ N → P (E N) ≤ ENNReal.ofReal (2 * Real.exp (-c * (N : ℝ))) := by
      intro N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      set t : ℝ := ε / (4 * ‖g‖ ^ 2) with ht_def
      have ht : 0 ≤ t := by positivity
      let S : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range N, D k ω
      have hS_meas : Measurable S := Finset.measurable_sum _ fun k _ ↦ hD_meas k
      have hS_bd : ∀ ω, |S ω| ≤ (N : ℝ) * (2 * ‖g‖) := fun ω ↦ by
        calc |∑ k ∈ Finset.range N, D k ω|
            ≤ ∑ k ∈ Finset.range N, |D k ω| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.range N, (2 * ‖g‖) := Finset.sum_le_sum fun k _ ↦ hD_bd k ω
          _ = (N : ℝ) * (2 * ‖g‖) := by simp
      have hint_exp : ∀ u : ℝ, Integrable (fun ω ↦ Real.exp (u * S ω)) P := fun u ↦
        Integrable.of_bound
          (Real.continuous_exp.measurable.comp (measurable_const.mul hS_meas)).aestronglyMeasurable
          (Real.exp (|u| * ((N : ℝ) * (2 * ‖g‖)))) (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_exp.mpr ((le_abs_self _).trans
              (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hS_bd ω) (abs_nonneg u))))
      have hsub : E N ⊆ {ω | (N : ℝ) * ε ≤ S ω} ∪ {ω | S ω ≤ -((N : ℝ) * ε)} := by
        intro ω hω
        change ε ≤ |(N : ℝ)⁻¹ * S ω| at hω
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)] at hω
        have h1 : (N : ℝ) * ε ≤ |S ω| := by
          have := mul_le_mul_of_nonneg_left hω hNpos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul] at this
        rcases le_abs.mp h1 with hpos | hneg
        · exact Or.inl hpos
        · exact Or.inr (show S ω ≤ -((N : ℝ) * ε) by linarith)
      have hupper : P.real {ω | (N : ℝ) * ε ≤ S ω} ≤ Real.exp (-c * (N : ℝ)) := by
        have h1 := measure_ge_le_exp_mul_mgf ((N : ℝ) * ε) ht (hint_exp t)
        have h2 := integral_exp_martingaleSum_le h x₀ g N t
        calc P.real {ω | (N : ℝ) * ε ≤ S ω}
            ≤ Real.exp (-t * ((N : ℝ) * ε)) * mgf S P t := h1
          _ ≤ Real.exp (-t * ((N : ℝ) * ε)) * Real.exp (2 * (N : ℝ) * ‖g‖ ^ 2 * t ^ 2) :=
              mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
          _ = Real.exp (-c * (N : ℝ)) := by
              rw [← Real.exp_add]
              congr 1
              rw [ht_def, hc_def]
              field_simp
              ring
      have hlower : P.real {ω | S ω ≤ -((N : ℝ) * ε)} ≤ Real.exp (-c * (N : ℝ)) := by
        have h1 := measure_le_le_exp_mul_mgf (-((N : ℝ) * ε)) (neg_nonpos.mpr ht) (hint_exp (-t))
        have h2 := integral_exp_martingaleSum_le h x₀ g N (-t)
        calc P.real {ω | S ω ≤ -((N : ℝ) * ε)}
            ≤ Real.exp (-(-t) * -((N : ℝ) * ε)) * mgf S P (-t) := h1
          _ ≤ Real.exp (-(-t) * -((N : ℝ) * ε)) *
                Real.exp (2 * (N : ℝ) * ‖g‖ ^ 2 * (-t) ^ 2) :=
              mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
          _ = Real.exp (-c * (N : ℝ)) := by
              rw [← Real.exp_add]
              congr 1
              rw [ht_def, hc_def]
              field_simp
              ring
      have hreal : P.real (E N) ≤ 2 * Real.exp (-c * (N : ℝ)) := by
        calc P.real (E N)
            ≤ P.real ({ω | (N : ℝ) * ε ≤ S ω} ∪ {ω | S ω ≤ -((N : ℝ) * ε)}) :=
              measureReal_mono hsub
          _ ≤ P.real {ω | (N : ℝ) * ε ≤ S ω} + P.real {ω | S ω ≤ -((N : ℝ) * ε)} :=
              measureReal_union_le _ _
          _ ≤ Real.exp (-c * (N : ℝ)) + Real.exp (-c * (N : ℝ)) := add_le_add hupper hlower
          _ = 2 * Real.exp (-c * (N : ℝ)) := by ring
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (E N))]
      exact ENNReal.ofReal_le_ofReal hreal
    have hsum_ne_top : ∑' N : ℕ, P (E N) ≠ ∞ := by
      have hgeo : Summable fun N : ℕ ↦ 2 * Real.exp (-c * (N : ℝ)) := by
        have hpow : ∀ N : ℕ, 2 * Real.exp (-c * (N : ℝ)) = 2 * (Real.exp (-c)) ^ N := fun N ↦ by
          rw [← Real.exp_nat_mul]
          congr 2
          ring
        simp_rw [hpow]
        refine (summable_geometric_of_lt_one (Real.exp_pos _).le ?_).mul_left 2
        exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
      have hbound : ∀ N : ℕ, P (E N) ≤
          if N = 0 then 1 else ENNReal.ofReal (2 * Real.exp (-c * (N : ℝ))) := fun N ↦ by
        split_ifs with h0
        · exact prob_le_one
        · exact hE_le N (Nat.one_le_iff_ne_zero.mpr h0)
      have htsum_le := tsum_le_tsum hbound
      refine ne_top_of_le_ne_top ?_ htsum_le
      have hsplit : (∑' N : ℕ, if N = 0 then (1 : ℝ≥0∞) else
          ENNReal.ofReal (2 * Real.exp (-c * (N : ℝ)))) ≤
          1 + ∑' N : ℕ, ENNReal.ofReal (2 * Real.exp (-c * (N : ℝ))) := by
        have h1 : ∀ N : ℕ, (if N = 0 then (1 : ℝ≥0∞) else
            ENNReal.ofReal (2 * Real.exp (-c * (N : ℝ)))) ≤
            (if N = 0 then (1 : ℝ≥0∞) else 0) +
              ENNReal.ofReal (2 * Real.exp (-c * (N : ℝ))) := fun N ↦ by
          split_ifs <;> simp
        calc ∑' N : ℕ, (if N = 0 then (1 : ℝ≥0∞) else
                ENNReal.ofReal (2 * Real.exp (-c * (N : ℝ))))
            ≤ ∑' N : ℕ, ((if N = 0 then (1 : ℝ≥0∞) else 0) +
                ENNReal.ofReal (2 * Real.exp (-c * (N : ℝ)))) := tsum_le_tsum h1
          _ = (∑' N : ℕ, if N = 0 then (1 : ℝ≥0∞) else 0) +
                ∑' N : ℕ, ENNReal.ofReal (2 * Real.exp (-c * (N : ℝ))) := tsum_add
          _ = 1 + ∑' N : ℕ, ENNReal.ofReal (2 * Real.exp (-c * (N : ℝ))) := by
              rw [tsum_ite_eq]
      refine ne_top_of_le_ne_top ?_ hsplit
      refine ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ?_⟩
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeo]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω
    filter_upwards [hω] with N hN
    exact lt_of_not_ge hN
  filter_upwards [ae_all_iff.mpr htail] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hω m)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact (hN₀ N hN).trans (by simpa [one_div] using hm)

/-- **Breiman's Ergodic Theorem**: for any i.i.d. continuous random dynamical system $\varphi$ on a
compact metric Borel space $M$ and any initial point $x_0 \in M$, for $P$-almost every
$\omega \in \Omega$, every weak-$*$ cluster point $\mu \in \mathcal{P}(M)$ of the empirical
probability measures `discreteEmpiricalProbMeasure (fun t ↦ φ t ω x₀) T` as $T \to \infty$ is a
stationary measure for `rdsTransitionKernel`. -/
theorem ae_invariant_of_mapClusterPt_discreteEmpirical {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : Ω → Ω} {φ : ℕ → Ω → M → M} (h : IsIIDContinuousRDS P θ φ) (x₀ : M) :
    ∀ᵐ ω ∂P, ∀ μ : ProbabilityMeasure M,
      MapClusterPt μ atTop (fun T ↦ discreteEmpiricalProbMeasure (fun t ↦ φ t ω x₀) T) →
      (rdsTransitionKernel P φ (h.isRandomCocycle.measurable 1)).Invariant (μ : Measure M) := by
  let K := rdsTransitionKernel P φ (h.isRandomCocycle.measurable 1)
  have hWF : IsWeakFellerKernel K :=
    isWeakFellerKernel_rdsTransitionKernel (h.isRandomCocycle.measurable 1) h.continuous_one
  -- Pick a countable dense subset of `C(M, ℝ)` and lift it to `BoundedContinuousFunction M ℝ`.
  obtain ⟨S, hSc, hSdense⟩ := TopologicalSpace.exists_countable_dense C(M, ℝ)
  have : Countable S := hSc.to_subtype
  have h_ae_S : ∀ᵐ ω ∂P, ∀ g : S,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
        (g.1 (φ (k + 1) ω x₀) - ∫ y, g.1 y ∂(K (φ k ω x₀)))) atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro g
    exact ae_tendsto_martingaleAvg_zero h x₀ (BoundedContinuousFunction.mkOfCompact g.1)
  filter_upwards [h_ae_S] with ω hω μ hμ
  rw [invariant_rdsTransitionKernel_iff_forall_integral_eq (h.isRandomCocycle.measurable 1)]
  have h_eq_S : ∀ g : S,
      ∫ x, ∫ y, BoundedContinuousFunction.mkOfCompact g.1 y ∂(K x) ∂(μ : Measure M) =
        ∫ x, BoundedContinuousFunction.mkOfCompact g.1 x ∂(μ : Measure M) := by
    intro g
    let gb : BoundedContinuousFunction M ℝ := BoundedContinuousFunction.mkOfCompact g.1
    let Kgb : BoundedContinuousFunction M ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun x ↦ ∫ y, gb y ∂(K x), hWF.continuous_integral gb⟩
    let emp : ℕ → ProbabilityMeasure M :=
      fun T ↦ discreteEmpiricalProbMeasure (fun t ↦ φ t ω x₀) T
    have hdiff_tend : Tendsto (fun T : ℕ ↦
        (∫ x, gb x ∂(emp T : Measure M)) - (∫ x, Kgb x ∂(emp T : Measure M))) atTop (𝓝 0) := by
      have hbd_end : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * (gb (φ 0 ω x₀) - gb (φ T ω x₀)))
          atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun T : ℕ ↦ (T : ℝ)⁻¹ * (2 * ‖gb‖)) (fun T ↦ ?_) ?_
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg T))
          calc |gb (φ 0 ω x₀) - gb (φ T ω x₀)|
              ≤ |gb (φ 0 ω x₀)| + |gb (φ T ω x₀)| := abs_sub _ _
            _ ≤ ‖gb‖ + ‖gb‖ := add_le_add (gb.norm_coe_le_norm _) (gb.norm_coe_le_norm _)
            _ = 2 * ‖gb‖ := by ring
        · simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2 * ‖gb‖)
      have hcomb : Tendsto (fun T : ℕ ↦
          (T : ℝ)⁻¹ * (gb (φ 0 ω x₀) - gb (φ T ω x₀)) +
            (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, (g.1 (φ (k + 1) ω x₀) - ∫ y, g.1 y ∂(K (φ k ω x₀))))
          atTop (𝓝 (0 + 0)) := hbd_end.add (hω g)
      rw [add_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with T hT
      simp only [emp, integral_bcf_discreteEmpiricalProbMeasure _ hT]
      have htele : ∑ k ∈ Finset.range T, gb (φ (k + 1) ω x₀) -
          ∑ k ∈ Finset.range T, gb (φ k ω x₀) = gb (φ T ω x₀) - gb (φ 0 ω x₀) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_range_sub (fun k ↦ gb (φ k ω x₀)) T
      have hsum_split : ∑ k ∈ Finset.range T,
          (g.1 (φ (k + 1) ω x₀) - ∫ y, g.1 y ∂(K (φ k ω x₀))) =
          (∑ k ∈ Finset.range T, gb (φ (k + 1) ω x₀)) -
            (∑ k ∈ Finset.range T, Kgb (φ k ω x₀)) := by
        rw [Finset.sum_sub_distrib]
        rfl
      rw [hsum_split]
      have hsum_id : (gb (φ 0 ω x₀) - gb (φ T ω x₀)) +
          ((∑ k ∈ Finset.range T, gb (φ (k + 1) ω x₀)) -
            ∑ k ∈ Finset.range T, Kgb (φ k ω x₀)) =
          (∑ k ∈ Finset.range T, gb (φ k ω x₀)) - ∑ k ∈ Finset.range T, Kgb (φ k ω x₀) := by
        linarith [htele]
      rw [← mul_add, hsum_id, mul_sub]
    have hcont_diff : Continuous fun ν : ProbabilityMeasure M ↦
        (∫ x, gb x ∂(ν : Measure M)) - (∫ x, Kgb x ∂(ν : Measure M)) :=
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction gb).sub
        (ProbabilityMeasure.continuous_integral_boundedContinuousFunction Kgb)
    have hcl : ClusterPt ((∫ x, gb x ∂(μ : Measure M)) - (∫ x, Kgb x ∂(μ : Measure M)))
        (map (fun T ↦ (∫ x, gb x ∂(emp T : Measure M)) - (∫ x, Kgb x ∂(emp T : Measure M)))
          atTop) := by
      have h1 := hμ.clusterPt.map hcont_diff.continuousAt tendsto_map
      rwa [Filter.map_map] at h1
    have hzero : (∫ x, gb x ∂(μ : Measure M)) - (∫ x, Kgb x ∂(μ : Measure M)) = 0 :=
      eq_of_nhds_neBot (hcl.mono hdiff_tend)
    have hKgb_eq : ∫ x, Kgb x ∂(μ : Measure M) =
        ∫ x, ∫ y, BoundedContinuousFunction.mkOfCompact g.1 y ∂(K x) ∂(μ : Measure M) := rfl
    have hgb_eq : ∫ x, gb x ∂(μ : Measure M) =
        ∫ x, BoundedContinuousFunction.mkOfCompact g.1 x ∂(μ : Measure M) := rfl
    linarith [hzero, hKgb_eq, hgb_eq]
  -- Step 3: Extend from the countable dense subset `S` to all `g : BoundedContinuousFunction M ℝ`.
  intro g
  have hdense_g : ∀ ε > 0, ∃ s : S, dist (BoundedContinuousFunction.mkOfCompact s.1) g < ε := by
    intro ε hε
    obtain ⟨f, hfd, hfS⟩ := Metric.dense_iff.mp hSdense g.toContinuousMap ε hε
    refine ⟨⟨f, hfS⟩, ?_⟩
    have h1 : dist f g.toContinuousMap < ε := by simpa [Metric.mem_ball] using hfd
    have h2 : BoundedContinuousFunction.mkOfCompact g.toContinuousMap = g := by
      ext x
      rfl
    rwa [← h2, BoundedContinuousFunction.dist_mkOfCompact]
  refine sub_eq_zero.mp ?_
  by_contra hne
  set δ := |(∫ x, ∫ y, g y ∂(K x) ∂(μ : Measure M)) - ∫ x, g x ∂(μ : Measure M)| with hδ_def
  have hδ : 0 < δ := abs_pos.mpr hne
  obtain ⟨s, hs⟩ := hdense_g (δ / 3) (by linarith)
  set sb : BoundedContinuousFunction M ℝ := BoundedContinuousFunction.mkOfCompact s.1
  have h1 : |(∫ x, g x ∂(μ : Measure M)) - (∫ x, sb x ∂(μ : Measure M))| ≤ dist sb g := by
    simpa [dist_comm] using abs_integral_bcf_sub_le_dist (μ := (μ : Measure M)) g sb
  have h2 : |(∫ x, ∫ y, g y ∂(K x) ∂(μ : Measure M)) -
      (∫ x, ∫ y, sb y ∂(K x) ∂(μ : Measure M))| ≤ dist sb g := by
    have hKg_int : Integrable (fun x ↦ ∫ y, g y ∂(K x)) (μ : Measure M) :=
      (BoundedContinuousFunction.mkOfCompact
        ⟨fun x ↦ ∫ y, g y ∂(K x), hWF.continuous_integral g⟩).integrable _
    have hKsb_int : Integrable (fun x ↦ ∫ y, sb y ∂(K x)) (μ : Measure M) :=
      (BoundedContinuousFunction.mkOfCompact
        ⟨fun x ↦ ∫ y, sb y ∂(K x), hWF.continuous_integral sb⟩).integrable _
    rw [← integral_sub hKg_int hKsb_int, ← Real.norm_eq_abs]
    calc ‖∫ x, ((∫ y, g y ∂(K x)) - ∫ y, sb y ∂(K x)) ∂(μ : Measure M)‖
        ≤ ∫ x, ‖(∫ y, g y ∂(K x)) - ∫ y, sb y ∂(K x)‖ ∂(μ : Measure M) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _, dist sb g ∂(μ : Measure M) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun x ↦ by
              simpa [Real.norm_eq_abs, dist_comm] using
                abs_integral_bcf_sub_le_dist (μ := K x) g sb)
      _ = dist sb g := by simp
  have h3 : δ ≤ 2 * dist sb g := by
    rw [hδ_def]
    have hsplit : (∫ x, ∫ y, g y ∂(K x) ∂(μ : Measure M)) - ∫ x, g x ∂(μ : Measure M) =
        ((∫ x, ∫ y, g y ∂(K x) ∂(μ : Measure M)) - ∫ x, ∫ y, sb y ∂(K x) ∂(μ : Measure M)) -
        ((∫ x, g x ∂(μ : Measure M)) - ∫ x, sb x ∂(μ : Measure M)) := by
      linarith [h_eq_S s]
    rw [hsplit]
    calc |_ - _|
        ≤ |(∫ x, ∫ y, g y ∂(K x) ∂(μ : Measure M)) - ∫ x, ∫ y, sb y ∂(K x) ∂(μ : Measure M)| +
            |(∫ x, g x ∂(μ : Measure M)) - ∫ x, sb x ∂(μ : Measure M)| := abs_sub _ _
      _ ≤ dist sb g + dist sb g := add_le_add h2 h1
      _ = 2 * dist sb g := by ring
  linarith

/-- **Unique stationary convergence**: if an i.i.d. continuous RDS $\varphi$ on a nonempty compact
metric Borel space $M$ has a unique stationary probability measure $m$, then for any initial point
$x_0 \in M$, the empirical probability measures converge weakly to $m$ almost surely under $P$. -/
theorem ae_tendsto_discreteEmpirical_of_unique_stationary {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : Ω → Ω} {φ : ℕ → Ω → M → M} (h : IsIIDContinuousRDS P θ φ) (x₀ : M)
    (m : ProbabilityMeasure M)
    (huniq : ∀ μ : ProbabilityMeasure M,
      (rdsTransitionKernel P φ (h.isRandomCocycle.measurable 1)).Invariant (μ : Measure M) →
      μ = m) :
    ∀ᵐ ω ∂P,
      Tendsto (fun T ↦ discreteEmpiricalProbMeasure (fun t ↦ φ t ω x₀) T) atTop (𝓝 m) := by
  filter_upwards [ae_invariant_of_mapClusterPt_discreteEmpirical h x₀] with ω hω
  by_contra hnt
  rw [tendsto_iff_forall_eventually_mem] at hnt
  push Not at hnt
  obtain ⟨U, hU, hfreq⟩ := hnt
  obtain ⟨V, hVU, hVopen, hmV⟩ := mem_nhds_iff.mp hU
  have hfreq_compl : ∃ᶠ T in atTop,
      discreteEmpiricalProbMeasure (fun t ↦ φ t ω x₀) T ∈ Vᶜ :=
    hfreq.mono fun T hT hTV ↦ hT (hVU hTV)
  have hne : NeBot (atTop ⊓ Filter.comap
      (fun T ↦ discreteEmpiricalProbMeasure (fun t ↦ φ t ω x₀) T) (𝓟 Vᶜ)) := by
    rw [Filter.comap_principal, ← Filter.frequently_iff_neBot]
    exact hfreq_compl
  let F : Filter (ProbabilityMeasure M) :=
    Filter.map (fun T ↦ discreteEmpiricalProbMeasure (fun t ↦ φ t ω x₀) T)
      (atTop ⊓ Filter.comap (fun T ↦ discreteEmpiricalProbMeasure (fun t ↦ φ t ω x₀) T) (𝓟 Vᶜ))
  have : NeBot F := Filter.map_neBot
  have hF_le : F ≤ 𝓟 Vᶜ := Filter.map_le_iff_le_comap.mpr inf_le_right
  obtain ⟨μ, hμVc, hμF⟩ := hVopen.isClosed_compl.isCompact.exists_clusterPt hF_le
  have hμ_cl : MapClusterPt μ atTop (fun T ↦ discreteEmpiricalProbMeasure (fun t ↦ φ t ω x₀) T) :=
    hμF.mono (Filter.map_mono inf_le_left)
  have hμ_eq : μ = m := huniq μ (hω μ hμ_cl)
  exact hμVc (hμ_eq ▸ hmV)

end BreimanErgodic

/-! ### 2. Uniform Typicality of Random Contraction Orbits -/

section UniformTypicality

variable {Ω M : Type*} [MeasurableSpace Ω] [MetricSpace M] [CompactSpace M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M]

/-- **Uniform typicality of random contraction orbits**: for any uniform contraction RDS $\varphi$
on a nonempty compact metric Borel space $M$ with rate $r \in [0, 1)$ and base point $p \in M$,
there exists a single measurable full-measure event $\Omega_* \subseteq \Omega$ ($P(\Omega_*) = 1$)
such that for every $\omega \in \Omega_*$ and every initial condition $x \in M$, the empirical
probability measures `discreteEmpiricalProbMeasure (fun t ↦ φ t ω x) T` converge weakly to the
unique stationary probability measure $P.\mathrm{map}(\pi_p)$. -/
theorem exists_ae_forall_tendsto_discreteEmpirical_of_isUniformContractionRDS
    {P : Measure Ω} [IsProbabilityMeasure P] {θ : Ω → Ω} {φ : ℕ → Ω → M → M} {r : ℝ}
    (h : IsUniformContractionRDS P θ φ r) (p : M) :
    ∃ Ω₀ : Set Ω, MeasurableSet Ω₀ ∧ P Ω₀ = 1 ∧
      ∀ ω ∈ Ω₀, ∀ x : M,
        Tendsto (fun T ↦ discreteEmpiricalProbMeasure (fun t ↦ φ t ω x) T) atTop
          (𝓝 ⟨P.map (rdsCodingMap θ φ p), inferInstance⟩) := by
  -- Step 1: Use Letac's principle + Breiman to obtain a measurable full-measure event for base `p`.
  let m₀ : ProbabilityMeasure M := ⟨P.map (rdsCodingMap θ φ p), inferInstance⟩
  have huniq : ∀ μ : ProbabilityMeasure M,
      (rdsTransitionKernel P φ (h.isIIDContinuousRDS.isRandomCocycle.measurable 1)).Invariant
        (μ : Measure M) → μ = m₀ := fun μ hμ ↦
    ProbabilityMeasure.toMeasure_injective (stationary_eq_map_rdsCodingMap h p hμ)
  have hae : ∀ᵐ ω ∂P,
      Tendsto (fun T ↦ discreteEmpiricalProbMeasure (fun t ↦ φ t ω p) T) atTop (𝓝 m₀) :=
    ae_tendsto_discreteEmpirical_of_unique_stationary h.isIIDContinuousRDS p m₀ huniq
  obtain ⟨N, hNsub, hNmeas, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
  refine ⟨Nᶜ, hNmeas.compl, ?_, ?_⟩
  · rw [measure_compl hNmeas (measure_ne_top P N), hNzero, measure_univ, tsub_zero]
  -- Step 2: Transfer weak convergence from `p` to every initial point `x` via uniform contraction.
  · intro ω hω x
    have hω_p : Tendsto (fun T ↦ discreteEmpiricalProbMeasure (fun t ↦ φ t ω p) T)
        atTop (𝓝 m₀) := by
      by_contra hnt
      exact hω (hNsub hnt)
    change Tendsto (fun T ↦ discreteEmpiricalProbMeasure (fun t ↦ φ t ω x) T) atTop (𝓝 m₀)
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hω_p ⊢
    intro g
    rw [Metric.tendsto_atTop]
    intro ε hε
    have huc : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
    obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.mp huc (ε / 3) (by linarith)
    let D : ℝ := Metric.diam (Set.univ : Set M)
    have hD : 0 ≤ D := Metric.diam_nonneg
    have hlim_r : Tendsto (fun t ↦ r ^ t * D) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.rate_nonneg h.rate_lt_one).mul_const D
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hlim_r δ hδ
    have hsmall : ∀ t ≥ T₁, |g (φ t ω x) - g (φ t ω p)| ≤ ε / 3 := by
      intro t ht
      have hrt : r ^ t * D < δ := by
        have h1 := hT₁ t ht
        rwa [Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg (pow_nonneg h.rate_nonneg t) hD)] at h1
      have hdist : dist (φ t ω x) (φ t ω p) < δ :=
        calc dist (φ t ω x) (φ t ω p)
            ≤ r ^ t * dist x p := h.dist_le t ω x p
          _ ≤ r ^ t * D := mul_le_mul_of_nonneg_left
              (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _)
                (Set.mem_univ _)) (pow_nonneg h.rate_nonneg t)
          _ < δ := hrt
      exact (hδg hdist).le
    obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp (hω_p g) (ε / 3) (by linarith)
    -- Choose `T₃` so that `(T₁ : ℝ) * (2 * ‖g‖) / T ≤ ε / 3` for `T ≥ T₃`.
    obtain ⟨T₃, hT₃⟩ := exists_nat_gt ((T₁ : ℝ) * (2 * ‖g‖) / (ε / 3))
    refine ⟨max 1 (max T₁ (max T₂ T₃)), fun T hT ↦ ?_⟩
    have hT_one : 1 ≤ T := by omega
    have hT_T₁ : T₁ ≤ T := by omega
    have hT_T₂ : T₂ ≤ T := by omega
    have hT_T₃ : T₃ ≤ T := by omega
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpart_p : |∫ y, g y ∂(discreteEmpiricalProbMeasure (fun t ↦ φ t ω p) T : Measure M) -
        ∫ y, g y ∂(m₀ : Measure M)| < ε / 3 := by
      simpa [Real.dist_eq] using hT₂ T hT_T₂
    have hpart_diff : |∫ y, g y ∂(discreteEmpiricalProbMeasure (fun t ↦ φ t ω x) T : Measure M) -
        ∫ y, g y ∂(discreteEmpiricalProbMeasure (fun t ↦ φ t ω p) T : Measure M)| ≤
        2 * (ε / 3) := by
      simp only [integral_bcf_discreteEmpiricalProbMeasure _ hT_one]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hTpos.le)]
      have hsplit_sum : ∑ t ∈ Finset.range T, (g (φ t ω x) - g (φ t ω p)) =
          (∑ t ∈ Finset.range T₁, (g (φ t ω x) - g (φ t ω p))) +
          (∑ t ∈ Finset.Ico T₁ T, (g (φ t ω x) - g (φ t ω p))) := by
        rw [← Finset.sum_range_add_sum_Ico _ hT_T₁]
      have h1 : |∑ t ∈ Finset.range T₁, (g (φ t ω x) - g (φ t ω p))| ≤ (T₁ : ℝ) * (2 * ‖g‖) := by
        calc |∑ t ∈ Finset.range T₁, (g (φ t ω x) - g (φ t ω p))|
            ≤ ∑ t ∈ Finset.range T₁, |g (φ t ω x) - g (φ t ω p)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _t ∈ Finset.range T₁, (2 * ‖g‖) := by
              refine Finset.sum_le_sum fun t _ ↦ ?_
              calc |g (φ t ω x) - g (φ t ω p)|
                  ≤ |g (φ t ω x)| + |g (φ t ω p)| := abs_sub _ _
                _ ≤ ‖g‖ + ‖g‖ := add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)
                _ = 2 * ‖g‖ := by ring
          _ = (T₁ : ℝ) * (2 * ‖g‖) := by simp
      have h2 : |∑ t ∈ Finset.Ico T₁ T, (g (φ t ω x) - g (φ t ω p))| ≤ (T : ℝ) * (ε / 3) := by
        calc |∑ t ∈ Finset.Ico T₁ T, (g (φ t ω x) - g (φ t ω p))|
            ≤ ∑ t ∈ Finset.Ico T₁ T, |g (φ t ω x) - g (φ t ω p)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _t ∈ Finset.Ico T₁ T, (ε / 3) :=
              Finset.sum_le_sum fun t ht ↦ hsmall t (Finset.mem_Ico.mp ht).1
          _ = ((T - T₁ : ℕ) : ℝ) * (ε / 3) := by simp
          _ ≤ (T : ℝ) * (ε / 3) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le T T₁)) (by linarith)
      have hhead : (T : ℝ)⁻¹ * ((T₁ : ℝ) * (2 * ‖g‖)) ≤ ε / 3 := by
        have hT_gt : (T₁ : ℝ) * (2 * ‖g‖) / (ε / 3) < (T : ℝ) :=
          lt_of_lt_of_le hT₃ (Nat.cast_le.mpr hT_T₃)
        have hmul : (T₁ : ℝ) * (2 * ‖g‖) ≤ (T : ℝ) * (ε / 3) := by
          have := (div_lt_iff₀ (show 0 < ε / 3 by linarith)).mp hT_gt
          linarith
        calc (T : ℝ)⁻¹ * ((T₁ : ℝ) * (2 * ‖g‖))
            ≤ (T : ℝ)⁻¹ * ((T : ℝ) * (ε / 3)) :=
              mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hTpos.le)
          _ = ε / 3 := by rw [← mul_assoc, inv_mul_cancel₀ hTpos.ne', one_mul]
      calc (T : ℝ)⁻¹ * |∑ t ∈ Finset.range T, (g (φ t ω x) - g (φ t ω p))|
          = (T : ℝ)⁻¹ * |(∑ t ∈ Finset.range T₁, (g (φ t ω x) - g (φ t ω p))) +
              (∑ t ∈ Finset.Ico T₁ T, (g (φ t ω x) - g (φ t ω p)))| := by rw [hsplit_sum]
        _ ≤ (T : ℝ)⁻¹ * (|∑ t ∈ Finset.range T₁, (g (φ t ω x) - g (φ t ω p))| +
              |∑ t ∈ Finset.Ico T₁ T, (g (φ t ω x) - g (φ t ω p))|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (inv_nonneg.mpr hTpos.le)
        _ ≤ (T : ℝ)⁻¹ * ((T₁ : ℝ) * (2 * ‖g‖) + (T : ℝ) * (ε / 3)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) (inv_nonneg.mpr hTpos.le)
        _ = (T : ℝ)⁻¹ * ((T₁ : ℝ) * (2 * ‖g‖)) + ε / 3 := by
            rw [mul_add]
            congr 1
            rw [← mul_assoc, inv_mul_cancel₀ hTpos.ne', one_mul]
        _ ≤ ε / 3 + ε / 3 := add_le_add_left hhead _
        _ = 2 * (ε / 3) := by ring
    rw [Real.dist_eq]
    calc |∫ y, g y ∂(discreteEmpiricalProbMeasure (fun t ↦ φ t ω x) T : Measure M) -
            ∫ y, g y ∂(m₀ : Measure M)|
        ≤ |∫ y, g y ∂(discreteEmpiricalProbMeasure (fun t ↦ φ t ω x) T : Measure M) -
              ∫ y, g y ∂(discreteEmpiricalProbMeasure (fun t ↦ φ t ω p) T : Measure M)| +
            |∫ y, g y ∂(discreteEmpiricalProbMeasure (fun t ↦ φ t ω p) T : Measure M) -
              ∫ y, g y ∂(m₀ : Measure M)| := abs_sub_le _ _ _
      _ < 2 * (ε / 3) + ε / 3 := add_lt_add_of_le_of_lt hpart_diff hpart_p
      _ = ε := by ring

end UniformTypicality

end Dynamics
