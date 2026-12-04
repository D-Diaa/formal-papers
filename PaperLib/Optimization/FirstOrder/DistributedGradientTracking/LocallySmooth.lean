/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.DistributedGradientTracking.BallSmoothness

import PaperLib.Optimization.FirstOrder.DistributedGradientTracking.BallInvariance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity

/-!
# Locally Smooth Distributed Gradient Tracking Convergence on Bounded Balls

Extends the quantized distributed gradient tracking convergence analysis from globally
`L`-Lipschitz gradients
(`PaperLib.Optimization.FirstOrder.DistributedGradientTracking.Convergence`) to smooth strongly
convex composite objectives whose gradients are only Lipschitz on bounded closed balls
`Metric.closedBall 0 R` (via uniform invariant-ball induction in
`PaperLib.Optimization.FirstOrder.DistributedGradientTracking.BallInvariance`), proved under
standard Lean axioms:

1. **Difference-quantized local convergence**:
   `PaperLib.Optimization.DistributedGradientTracking.dgt_diff_quantized_ball_convergence`: exact
   geometric convergence under odd `δ`-sector difference quantization for arbitrary
   initializations `x₀`.
2. **State-quantized local convergence (general weight-balanced and symmetric simple graphs)**:
   `dgt_state_quantized_weightBalanced_ball_convergence` and
   `PaperLib.Optimization.DistributedGradientTracking.dgt_state_quantized_ball_convergence`
   (in `PaperLib.Optimization.DistributedGradientTracking`): quantitative geometric convergence plus
   uniform `O(δ * ‖x_star‖)` steady-state residual bound independent of `(t, i)` under `δ`-sector
   state quantization.
3. **Logarithmic-quantized local convergence (weight-balanced and symmetric simple graphs)**:
   `dgt_state_logQuantize_weightBalanced_ball_convergence` and
   `PaperLib.Optimization.DistributedGradientTracking.dgt_state_logQuantize_ball_convergence`
   (in `PaperLib.Optimization.DistributedGradientTracking`): specialized componentwise logarithmic
   quantization convergence and `ρ → 0⁺` vanishing optimality gap on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

All declarations below live in `PaperLib.Optimization.DistributedGradientTracking`:

- `dgt_diff_quantized_ball_convergence`.
- `dgt_state_quantized_weightBalanced_ball_convergence`, `dgt_state_quantized_ball_convergence`.
- `dgt_state_logQuantize_weightBalanced_ball_convergence`,
  `dgt_state_logQuantize_ball_convergence`.
-/

public section

open Filter Metric Set TauCeti Topology
open scoped InnerProductSpace

namespace PaperLib.Optimization.DistributedGradientTracking

/-! ### Locally Smooth Quantized DGT Convergence Theorems -/

section LocallySmoothMain

private lemma norm_apply_le_sqrt_nodeNormSq_main {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    (u : V → E) (i : V) :
    ‖u i‖ ≤ Real.sqrt (nodeNormSq u) := by
  have hsingle : ‖u i‖ ^ 2 ≤ nodeNormSq u :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) (Finset.mem_univ i)
  exact Real.le_sqrt_of_sq_le hsingle

private lemma sqrt_nodeNormSq_add_le_main {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    (u v : V → E) :
    Real.sqrt (nodeNormSq (u + v)) ≤ Real.sqrt (nodeNormSq u) + Real.sqrt (nodeNormSq v) := by
  set su := Real.sqrt (nodeNormSq u)
  set sv := Real.sqrt (nodeNormSq v)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hcs : ∑ i : V, ‖u i‖ * ‖v i‖ ≤ su * sv := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖)
    have hrhs : (∑ i : V, ‖u i‖ ^ 2) * (∑ i : V, ‖v i‖ ^ 2) = (su * sv) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (nodeNormSq_nonneg u), Real.sq_sqrt (nodeNormSq_nonneg v)]
      rfl
    rw [hrhs] at hsq
    exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (by positivity)).mp hsq
  calc nodeNormSq (u + v)
        = ∑ i : V, ‖u i + v i‖ ^ 2 := rfl
    _ ≤ ∑ i : V, (‖u i‖ + ‖v i‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u i) (v i)) 2
    _ = nodeNormSq u + 2 * (∑ i : V, ‖u i‖ * ‖v i‖) + nodeNormSq v := by
          have hexp : ∀ i : V, (‖u i‖ + ‖v i‖) ^ 2 =
              ‖u i‖ ^ 2 + 2 * (‖u i‖ * ‖v i‖) + ‖v i‖ ^ 2 := fun i ↦ by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, nodeNormSq_apply]
    _ ≤ su ^ 2 + 2 * (su * sv) + sv ^ 2 := by
          rw [Real.sq_sqrt (nodeNormSq_nonneg u), Real.sq_sqrt (nodeNormSq_nonneg v)]
          linarith
    _ = (su + sv) ^ 2 := by ring

private lemma sqrt_nodeNormSq_sub_const_le_main {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : V → E) (c : E) :
    Real.sqrt (nodeNormSq (fun i ↦ u i - c)) ≤
      Real.sqrt (Fintype.card V : ℝ) * ‖nodeMean u - c‖ +
        Real.sqrt (nodeNormSq (fun i ↦ u i - nodeMean u)) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmean : nodeMean (fun i ↦ u i - c) = nodeMean u - c := by
    have hc : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
    have h1 : nodeMean (fun i ↦ u i - c) = nodeMean u - nodeMean (fun _ : V ↦ c) := by
      simp only [nodeMean_apply, Finset.sum_sub_distrib, smul_sub]
    have hmc : nodeMean (fun _ : V ↦ c) = c := by
      rw [nodeMean_apply, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, one_div_mul_cancel hc, one_smul]
    rwa [hmc] at h1
  have hdiff : (fun i : V ↦ (u i - c) - (nodeMean u - c)) = fun i : V ↦ u i - nodeMean u := by
    ext i
    abel
  have hpyth := nodeNormSq_eq_card_mul_norm_sq_add_nodeNormSq_sub_mean (fun i ↦ u i - c)
  rw [hmean, hdiff] at hpyth
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [hpyth]
  set s1 : ℝ := Real.sqrt (Fintype.card V : ℝ)
  set s2 : ℝ := Real.sqrt (nodeNormSq (fun i ↦ u i - nodeMean u))
  have hsq1 : (Fintype.card V : ℝ) = s1 ^ 2 := (Real.sq_sqrt hn_pos.le).symm
  have hsq2 : nodeNormSq (fun i ↦ u i - nodeMean u) = s2 ^ 2 :=
    (Real.sq_sqrt (nodeNormSq_nonneg _)).symm
  rw [hsq1, hsq2]
  have hnn : 0 ≤ Real.sqrt (Fintype.card V : ℝ) *
      (‖nodeMean u - c‖ * Real.sqrt (nodeNormSq (fun i ↦ u i - nodeMean u))) := by
    positivity
  nlinarith

private lemma norm_sum_sq_le_card_mul_nodeNormSq_main {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : V → E) :
    ‖∑ i : V, u i‖ ^ 2 ≤ (Fintype.card V : ℝ) * nodeNormSq u := by
  by_cases hne : Nonempty V
  · have hc_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hpyth := nodeNormSq_eq_card_mul_norm_sq_add_nodeNormSq_sub_mean u
    have hle : (Fintype.card V : ℝ) * ‖nodeMean u‖ ^ 2 ≤ nodeNormSq u := by
      linarith [nodeNormSq_nonneg (fun i ↦ u i - nodeMean u)]
    rw [nodeMean_apply, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hc_pos.le),
      mul_pow, one_div_pow] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hc_pos.le
    have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := hc_pos.ne'
    have hident :
        (Fintype.card V : ℝ) *
            ((Fintype.card V : ℝ) * ((1 / (Fintype.card V : ℝ) ^ 2) * ‖∑ i : V, u i‖ ^ 2)) =
          ‖∑ i : V, u i‖ ^ 2 := by
      field_simp
    rwa [hident] at hmul
  · have : IsEmpty V := not_nonempty_iff.mp hne
    simp

private lemma sqrt_card_mul_norm_nodeMean_grad_le_main {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L R : ℝ} (hL : 0 ≤ L)
    {g : V → E → E}
    (hg : ∀ i : V, ∀ ⦃u v : E⦄, u ∈ closedBall (0 : E) R → v ∈ closedBall (0 : E) R →
      ‖g i u - g i v‖ ≤ L * ‖u - v‖)
    {x_star : E} (hx_star : ∑ i : V, g i x_star = 0) (hx_ball : x_star ∈ closedBall (0 : E) R)
    (x z : V → E) (hx : ∀ i : V, x i ∈ closedBall (0 : E) R)
    (hz : ∑ i : V, z i = ∑ i : V, g i (x i)) :
    Real.sqrt (Fintype.card V : ℝ) * ‖nodeMean z‖ ≤
      L * Real.sqrt (Fintype.card V : ℝ) * ‖nodeMean x - x_star‖ +
        L * Real.sqrt (nodeNormSq (fun i ↦ x i - nodeMean x)) := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_sub : ∑ i : V, z i = ∑ i : V, (g i (x i) - g i x_star) := by
    rw [hz, Finset.sum_sub_distrib, hx_star, sub_zero]
  have hnorm_sum : ‖∑ i : V, z i‖ ^ 2 ≤ n * (L ^ 2 * nodeNormSq (fun i ↦ x i - x_star)) := by
    rw [hsum_sub]
    refine (norm_sum_sq_le_card_mul_nodeNormSq_main (fun i ↦ g i (x i) - g i x_star)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
    rw [nodeNormSq_apply, nodeNormSq_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hg i (hx i) hx_ball) 2
  have hmean_sq : (Real.sqrt n * ‖nodeMean z‖) ^ 2 ≤
      (L * Real.sqrt (nodeNormSq (fun i ↦ x i - x_star))) ^ 2 := by
    rw [nodeMean_apply, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hn_pos.le)]
    have hident :
        (Real.sqrt n * ((1 / n) * ‖∑ i : V, z i‖)) ^ 2 = (1 / n) * ‖∑ i : V, z i‖ ^ 2 := by
      have hn_ne : n ≠ 0 := hn_pos.ne'
      rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]
      field_simp
    rw [hident, mul_pow, Real.sq_sqrt (nodeNormSq_nonneg _)]
    have hdiv := mul_le_mul_of_nonneg_left hnorm_sum (one_div_nonneg.mpr hn_pos.le)
    have hident2 : (1 / n) * (n * (L ^ 2 * nodeNormSq (fun i ↦ x i - x_star))) =
        L ^ 2 * nodeNormSq (fun i ↦ x i - x_star) := by
      have hn_ne : n ≠ 0 := hn_pos.ne'
      field_simp
    rwa [hident2] at hdiv
  have hsqrt_le := (sq_le_sq₀ (by positivity) (by positivity)).mp hmean_sq
  calc Real.sqrt n * ‖nodeMean z‖
        ≤ L * Real.sqrt (nodeNormSq (fun i ↦ x i - x_star)) := hsqrt_le
    _ ≤ L * (Real.sqrt n * ‖nodeMean x - x_star‖ +
          Real.sqrt (nodeNormSq (fun i ↦ x i - nodeMean x))) :=
          mul_le_mul_of_nonneg_left (sqrt_nodeNormSq_sub_const_le_main x x_star) hL
    _ = L * Real.sqrt n * ‖nodeMean x - x_star‖ +
          L * Real.sqrt (nodeNormSq (fun i ↦ x i - nodeMean x)) := by ring

/-- **Locally Smooth Difference-Quantized DGT Convergence**:
For any connected simple graph `G` with balanced step `0 < w` (`w * G.maxLapEigenvalue < 2`),
globally `μ`-strongly convex sum `∑ i, f i` with minimizer `x_star`, and local objectives whose
gradients are Lipschitz on every bounded closed ball `closedBall 0 R` (`∀ R ≥ 0, ∃ L, ...`),
every initial state `x₀ : V → E` admits step-size and sector thresholds `α_max, δ_max > 0` under
which odd `δ`-sector difference quantization (`qgtDiffTrajectory`) keeps all iterates inside a
uniform bounded ball and converges geometrically to `x_star` at every node. -/
theorem dgt_diff_quantized_ball_convergence {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {w : ℝ} (hw0 : 0 < w) (hw2 : w * G.maxLapEigenvalue < 2)
    {f : V → E → ℝ} {g : V → E → E}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, ∀ i : V, HasLipschitzGradOnBall L R (f i) (g i))
    {μ : ℝ} (hμ : 0 < μ) (hF : StrongConvexOn Set.univ μ (fun u : E ↦ ∑ i : V, f i u))
    (x_star : E) (hx_star : ∑ i : V, g i x_star = 0) (x₀ : V → E) :
    ∃ α_max > 0, ∃ δ_max > 0,
      ∀ {α δ : ℝ} {q : E → E}, 0 < α → α ≤ α_max → IsSectorQuantizer δ q → δ ≤ δ_max →
        (∀ u : E, q (-u) = -q u) →
        ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
          ∀ t : ℕ,
            (∀ i : V,
              ‖(qgtDiffTrajectory (graphWeightMatrix G w) q α g x₀
                (fun j ↦ g j (x₀ j)) t).1 i - x_star‖ ≤ C * γ ^ t) ∧
            ∀ i : V,
              Tendsto (fun s : ℕ ↦
                (qgtDiffTrajectory (graphWeightMatrix G w) q α g x₀
                  (fun j ↦ g j (x₀ j)) s).1 i)
                atTop (nhds x_star) := by
  by_cases hsub : Subsingleton E
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun {α _ q} _ _ _ _ _ ↦
      ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, fun t ↦
        ⟨fun i ↦ by
          rw [Subsingleton.elim ((qgtDiffTrajectory (graphWeightMatrix G w) q α g x₀
            (fun j ↦ g j (x₀ j)) t).1 i) x_star, sub_self, norm_zero]
          positivity,
         fun i ↦ by
          have hx_eq : ∀ s : ℕ, (qgtDiffTrajectory (graphWeightMatrix G w) q α g x₀
              (fun j ↦ g j (x₀ j)) s).1 i = x_star := fun _ ↦ Subsingleton.elim _ _
          simp only [hx_eq, tendsto_const_nhds]⟩⟩⟩
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  set K_diff : ℝ := 2 * w * n
  have hK_nonneg : 0 ≤ K_diff := by positivity
  obtain ⟨R_inv, _hR_nn, L, _hL_ge_μn, hL_ge_one, hfL, hx_ball, α_ball, hα_ball, δ_ball,
      hδ_ball, hball_inv⟩ :=
    dgt_ball_invariant_induction G hG hw0 hw2 hf hμ hF x_star hx_star x₀ K_diff 0 hK_nonneg le_rfl
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge_one
  set σ : ℝ := if Fintype.card V = 1 then 0 else consensusRate G w
  have hσ_lt : σ < 1 := by
    by_cases h1 : Fintype.card V = 1
    · simp [σ, h1]
    · have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      simp only [σ, h1, ↓reduceIte]
      exact consensusRate_lt_one hG hw0 hw2
  obtain ⟨α_sg, hα_sg, δ_sg, hδ_sg, hsg⟩ :=
    three_error_lyapunov_geometric_bound (c_μ := μ / (2 * n)) (σ := σ)
      (a12 := L / Real.sqrt n) (a31 := L ^ 2 * Real.sqrt n) (a32 := 2 * L)
      (b32 := L ^ 2) (b33 := L)
      (k20 := 0) (k21 := 0) (k22 := K_diff) (k30 := 0) (k31 := 0)
      (k32 := L * K_diff) (k33 := K_diff)
      (div_pos hμ (mul_pos two_pos hn_pos)) hσ_lt (by positivity) (by positivity) (by positivity)
      (by positivity) hL_pos.le le_rfl hK_nonneg le_rfl (mul_nonneg hL_pos.le hK_nonneg) hK_nonneg
  set α_quad : ℝ := (μ / n) / (n * L) ^ 2
  set α_μ2 : ℝ := 2 / (μ / n)
  refine ⟨min α_ball (min α_sg (min α_quad α_μ2)), by positivity,
    min δ_ball δ_sg, by positivity, ?_⟩
  intro α δ q hα0 hα_max hq hδ_max hq_odd
  have hα_b : α ≤ α_ball := hα_max.trans (min_le_left _ _)
  have hα_s : α ≤ α_sg := (hα_max.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hα_q : α ≤ α_quad :=
    ((hα_max.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hα_m' : α ≤ α_μ2 :=
    ((hα_max.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hα_m : α * ((μ / n) / 2) ≤ 1 := by
    have hm := (le_div_iff₀ (div_pos hμ hn_pos)).mp hα_m'
    linarith
  have hδ_b : δ ≤ δ_ball := hδ_max.trans (min_le_left _ _)
  have hδ_s : δ ≤ δ_sg := hδ_max.trans (min_le_right _ _)
  set W := graphWeightMatrix G w
  have hmsg_sum : ∀ u : V → E, ∑ i : V, ∑ j : V, W i j • diffMsg q (u i) (u j) = 0 := fun u ↦ by
    simp_rw [diffMsg_apply]
    let S : E := ∑ i : V, ∑ j : V, W i j • q (u j - u i)
    have hS_neg : S = -S := by
      calc S = ∑ j : V, ∑ i : V, W i j • q (u j - u i) := Finset.sum_comm
        _ = ∑ i : V, ∑ j : V, W i j • (-q (u j - u i)) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
                rw [show W j i = W i j by simp [W, graphWeightMatrix_apply, G.adj_comm],
                  show u i - u j = -(u j - u i) by abel, hq_odd]
        _ = -S := by simp only [smul_neg, Finset.sum_neg_distrib, S]
    have h2 : (2 : ℝ) • S = 0 := by rw [two_smul]; nth_rw 2 [hS_neg]; exact add_neg_cancel S
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hmsg_bd : ∀ u : V → E, Real.sqrt (nodeNormSq (consensusPerturbation W (diffMsg q) u)) ≤
      K_diff * δ * Real.sqrt (nodeNormSq (fun i ↦ u i - nodeMean u)) +
      0 * δ * Real.sqrt (nodeNormSq u) := fun u ↦ by
    simpa only [zero_mul, add_zero] using
      sqrt_nodeNormSq_consensusPerturbation_diffMsg_le G hw0.le hq u
  have hmsg_ball : ∀ u : V → E, Real.sqrt (nodeNormSq (consensusPerturbation W (diffMsg q) u)) ≤
      2 * w * n * δ * Real.sqrt (nodeNormSq u) := fun u ↦ by
    have h1 := sqrt_nodeNormSq_consensusPerturbation_diffMsg_le G hw0.le hq u
    have h2 : Real.sqrt (nodeNormSq (fun i ↦ u i - nodeMean u)) ≤ Real.sqrt (nodeNormSq u) :=
      Real.sqrt_le_sqrt (nodeNormSq_sub_mean_le u)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hK_nonneg hq.1))
  have hball_all : ∀ t : ℕ, ∀ i : V,
      (qgtDiffTrajectory W q α g x₀ (fun j ↦ g j (x₀ j)) t).1 i ∈ closedBall (0 : E) R_inv :=
    fun t i ↦ hball_inv hα0 hα_b hq.1 hδ_b hmsg_sum hmsg_bd hmsg_ball t i
  obtain ⟨w1, hw1, w2, hw2_w, _, _, γ, hγ_mem, hlyap⟩ := hsg hα0 hα_s
  set traj := qgtDiffTrajectory W q α g x₀ (fun j ↦ g j (x₀ j))
  set e1 : ℕ → ℝ := fun t ↦ ‖nodeMean (traj t).1 - x_star‖
  set e2 : ℕ → ℝ := fun t ↦ Real.sqrt (nodeNormSq (fun i ↦ (traj t).1 i - nodeMean (traj t).1))
  set e3 : ℕ → ℝ := fun t ↦ Real.sqrt (nodeNormSq (fun i ↦ (traj t).2 i - nodeMean (traj t).2))
  have hstep1 : ∀ t : ℕ,
      e1 (t + 1) ≤ (1 - α * (μ / (2 * n))) * e1 t + α * (L / Real.sqrt n) * e2 t := fun t ↦
    (dgt_three_error_step_on_ball G hG hw0 hw2 hL_pos hfL hμ hF x_star hx_star hx_ball
      (diffMsg q) hmsg_sum hα0 hα_q hα_m x₀ t (hball_all t) (hball_all (t + 1))).1
  have hstep2 : ∀ t : ℕ,
      e2 (t + 1) ≤ δ * 0 * e1 t + (σ + δ * K_diff) * e2 t + α * e3 t + δ * 0 * 0 := fun t ↦ by
    have h2 := (dgt_three_error_step_on_ball G hG hw0 hw2 hL_pos hfL hμ hF x_star hx_star
      hx_ball (diffMsg q) hmsg_sum hα0 hα_q hα_m x₀ t (hball_all t) (hball_all (t + 1))).2.1
    have hp := sqrt_nodeNormSq_consensusPerturbation_diffMsg_le G hw0.le hq (traj t).1
    change e2 (t + 1) ≤ σ * e2 t + α * e3 t +
      Real.sqrt (nodeNormSq (consensusPerturbation W (diffMsg q) (traj t).1)) at h2
    change Real.sqrt (nodeNormSq (consensusPerturbation W (diffMsg q) (traj t).1)) ≤
      K_diff * δ * e2 t at hp
    linarith
  have hstep3 : ∀ t : ℕ, e3 (t + 1) ≤
      (α * (L ^ 2 * Real.sqrt n) + δ * 0) * e1 t + (2 * L + α * L ^ 2 + δ * (L * K_diff)) * e2 t +
        (σ + α * L + δ * K_diff) * e3 t + δ * 0 * 0 := fun t ↦ by
    have h3 := (dgt_three_error_step_on_ball G hG hw0 hw2 hL_pos hfL hμ hF x_star hx_star
      hx_ball (diffMsg q) hmsg_sum hα0 hα_q hα_m x₀ t (hball_all t) (hball_all (t + 1))).2.2
    have hpx := sqrt_nodeNormSq_consensusPerturbation_diffMsg_le G hw0.le hq (traj t).1
    have hpz := sqrt_nodeNormSq_consensusPerturbation_diffMsg_le G hw0.le hq (traj t).2
    change e3 (t + 1) ≤ α * (L ^ 2 * Real.sqrt n) * e1 t + (2 * L + α * L ^ 2) * e2 t +
      (σ + α * L) * e3 t + L * Real.sqrt (nodeNormSq (consensusPerturbation W (diffMsg q)
        (traj t).1)) +
      Real.sqrt (nodeNormSq (consensusPerturbation W (diffMsg q) (traj t).2)) at h3
    change Real.sqrt (nodeNormSq (consensusPerturbation W (diffMsg q) (traj t).1)) ≤
      K_diff * δ * e2 t at hpx
    change Real.sqrt (nodeNormSq (consensusPerturbation W (diffMsg q) (traj t).2)) ≤
      K_diff * δ * e3 t at hpz
    have hpxL := mul_le_mul_of_nonneg_left hpx hL_pos.le
    linarith
  have hV_bound := hlyap (e1 := e1) (e2 := e2) (e3 := e3) hq.1 hδ_s le_rfl
    (fun _ ↦ norm_nonneg _) (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _)
    hstep1 hstep2 hstep3
  set V0 : ℝ := w1 * e1 0 + w2 * e2 0 + e3 0
  set C : ℝ := (1 / w1 + 1 / w2) * V0 + 1
  refine ⟨C, by positivity, γ, hγ_mem, ?_⟩
  have hpt : ∀ (t : ℕ) (i : V), ‖(traj t).1 i - x_star‖ ≤ C * γ ^ t := fun t i ↦ by
    have hV := (hV_bound t).2
    have he1_le : e1 t ≤ (1 / w1) * (w1 * e1 t + w2 * e2 t + e3 t) := by
      have h1 : w1 * e1 t ≤ w1 * e1 t + w2 * e2 t + e3 t := by
        linarith [mul_nonneg hw2_w.le (Real.sqrt_nonneg
          (nodeNormSq (fun j ↦ (traj t).1 j - nodeMean (traj t).1))),
          Real.sqrt_nonneg (nodeNormSq (fun j ↦ (traj t).2 j - nodeMean (traj t).2))]
      rw [one_div, inv_mul_eq_div]
      exact (le_div_iff₀' hw1).mpr h1
    have he2_le : e2 t ≤ (1 / w2) * (w1 * e1 t + w2 * e2 t + e3 t) := by
      have h2 : w2 * e2 t ≤ w1 * e1 t + w2 * e2 t + e3 t := by
        linarith [mul_nonneg hw1.le (norm_nonneg (nodeMean (traj t).1 - x_star)),
          Real.sqrt_nonneg (nodeNormSq (fun j ↦ (traj t).2 j - nodeMean (traj t).2))]
      rw [one_div, inv_mul_eq_div]
      exact (le_div_iff₀' hw2_w).mpr h2
    have htri : ‖(traj t).1 i - x_star‖ ≤ e2 t + e1 t := by
      have h1 := norm_apply_le_sqrt_nodeNormSq_main (fun j ↦ (traj t).1 j - nodeMean (traj t).1) i
      have h2 : ‖(traj t).1 i - x_star‖ ≤
          ‖(traj t).1 i - nodeMean (traj t).1‖ + ‖nodeMean (traj t).1 - x_star‖ := by
        simpa only [sub_add_sub_cancel] using
          norm_add_le ((traj t).1 i - nodeMean (traj t).1) (nodeMean (traj t).1 - x_star)
      linarith
    have hmul := mul_le_mul_of_nonneg_left (by simpa only [mul_zero, add_zero] using hV)
      (by positivity : 0 ≤ 1 / w1 + 1 / w2)
    have hC_le : ((1 / w1 + 1 / w2) * V0) * γ ^ t ≤ C * γ ^ t :=
      mul_le_mul_of_nonneg_right (by simp only [C]; linarith) (pow_nonneg hγ_mem.1.le t)
    dsimp only [V0] at hC_le
    linarith
  intro t
  refine ⟨fun i ↦ hpt t i, fun i ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun s ↦ norm_nonneg _) (fun s ↦ hpt s i) ?_
  simpa only [mul_zero] using
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hγ_mem.1.le hγ_mem.2)

private lemma dgt_state_quantized_ball_convergence_of_contraction {V E : Type*} [Fintype V]
    [Nonempty V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : V → V → ℝ} (hW : IsWeightBalanced W) {w_max σ : ℝ}
    (hw_max : 0 < w_max) (hW_le : ∀ i j : V, W i j ≤ w_max)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hscalar : ∀ y : V → ℝ,
      ∑ i : V, (y i + ∑ j : V, W i j * (y j - y i) - (∑ k : V, y k) / Fintype.card V) ^ 2 ≤
        σ ^ 2 * ∑ i : V, (y i - (∑ k : V, y k) / Fintype.card V) ^ 2)
    {f : V → E → ℝ} {g : V → E → E}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, ∀ i : V, HasLipschitzGradOnBall L R (f i) (g i))
    {μ : ℝ} (hμ : 0 < μ) (hF : StrongConvexOn Set.univ μ (fun u : E ↦ ∑ i : V, f i u))
    (x_star : E) (hx_star : ∑ i : V, g i x_star = 0) (x₀ : V → E) :
    ∃ α_max > 0, ∃ δ_max > 0,
      ∀ {α : ℝ}, 0 < α → α ≤ α_max →
        ∃ C₀ > 0, ∃ B > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
          ∀ {δ : ℝ} {q : E → E}, IsSectorQuantizer δ q → δ ≤ δ_max →
            ∀ (t : ℕ) (i : V),
              ‖(qgtStateTrajectory W q α g x₀ (fun j ↦ g j (x₀ j)) t).1 i - x_star‖ ≤
                C₀ * γ ^ t + B * δ * ‖x_star‖ := by
  by_cases hsub : Subsingleton E
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun {α} _ _ ↦
      ⟨1, zero_lt_one, 1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩,
        fun {δ q} hq _ t i ↦ by
          have hδ0 : 0 ≤ δ := hq.1
          rw [Subsingleton.elim ((qgtStateTrajectory W q α g x₀
            (fun j ↦ g j (x₀ j)) t).1 i) x_star, sub_self, norm_zero]
          positivity⟩⟩
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  set K_diff : ℝ := 2 * w_max * n
  have hK_nonneg : 0 ≤ K_diff := by positivity
  obtain ⟨R_inv, _, L, _, hL_ge_one, hfL, hx_ball, α_ball, hα_ball, δ_ball, hδ_ball, hball_inv⟩ :=
    dgt_ball_invariant_induction_of_weightBalanced hW.1 hw_max hW_le hσ0 hσ1 hscalar
      hf hμ hF x_star hx_star x₀ 0 K_diff le_rfl hK_nonneg
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge_one
  obtain ⟨α_sg, hα_sg, δ_sg, hδ_sg, hsg⟩ :=
    three_error_lyapunov_geometric_bound (c_μ := μ / (2 * n)) (σ := σ)
      (a12 := L / Real.sqrt n) (a31 := L ^ 2 * Real.sqrt n) (a32 := 2 * L)
      (b32 := L ^ 2) (b33 := L)
      (k20 := 2 * K_diff * Real.sqrt n) (k21 := 2 * K_diff * Real.sqrt n) (k22 := 2 * K_diff)
      (k30 := 2 * L * K_diff * Real.sqrt n) (k31 := 3 * L * K_diff * Real.sqrt n)
      (k32 := 3 * L * K_diff) (k33 := K_diff)
      (div_pos hμ (mul_pos two_pos hn_pos)) hσ1 (by positivity) (by positivity) (by positivity)
      (by positivity) hL_pos.le (by positivity) (by positivity) (by positivity)
      (by positivity) hK_nonneg
  set α_quad : ℝ := (μ / n) / (n * L) ^ 2
  set α_μ2 : ℝ := 2 / (μ / n)
  refine ⟨min α_ball (min α_sg (min α_quad α_μ2)), by positivity,
    min δ_ball δ_sg, by positivity, ?_⟩
  intro α hα0 hα_max
  have hα_b : α ≤ α_ball := hα_max.trans (min_le_left _ _)
  have hα_s : α ≤ α_sg := (hα_max.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hα_q : α ≤ α_quad :=
    ((hα_max.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hα_m' : α ≤ α_μ2 :=
    ((hα_max.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hα_m : α * ((μ / n) / 2) ≤ 1 := by
    linarith [(le_div_iff₀ (div_pos hμ hn_pos)).mp hα_m']
  obtain ⟨w1, hw1, w2, hw2_w, B_sg, hB_sg, γ, hγ_mem, hlyap⟩ := hsg hα0 hα_s
  set V0 : ℝ := w1 * ‖nodeMean x₀ - x_star‖ +
    w2 * Real.sqrt (nodeNormSq (fun i ↦ x₀ i - nodeMean x₀)) +
    Real.sqrt (nodeNormSq (fun i ↦ g i (x₀ i) - nodeMean (fun j ↦ g j (x₀ j))))
  have _hV0_nn : 0 ≤ V0 := by positivity
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ_mem.2
  set C₀ : ℝ := (1 / w1 + 1 / w2) * V0 + 1
  set B : ℝ := (1 / w1 + 1 / w2) * (B_sg / (1 - γ)) + 1
  refine ⟨C₀, by positivity, B, by positivity, γ, hγ_mem, ?_⟩
  intro δ q hq hδ_max t i
  have hδ_b : δ ≤ δ_ball := hδ_max.trans (min_le_left _ _)
  have hδ_s : δ ≤ δ_sg := hδ_max.trans (min_le_right _ _)
  have hmsg_sum : ∀ u : V → E, ∑ j : V, ∑ k : V, W j k • stateMsg q (u j) (u k) = 0 := fun u ↦ by
    simpa only [stateMsg_apply] using sum_weighted_diff_eq_zero hW.2 (fun j ↦ q (u j))
  have hmsg_bd : ∀ u : V → E, Real.sqrt (nodeNormSq (consensusPerturbation W (stateMsg q) u)) ≤
      0 * δ * Real.sqrt (nodeNormSq (fun j ↦ u j - nodeMean u)) +
      K_diff * δ * Real.sqrt (nodeNormSq u) := fun u ↦ by
    simpa only [zero_mul, zero_add] using
      sqrt_nodeNormSq_consensusPerturbation_stateMsg_of_le hW.1 hw_max.le hW_le hq u
  have hmsg_ball : ∀ u : V → E, Real.sqrt (nodeNormSq (consensusPerturbation W (stateMsg q) u)) ≤
      2 * w_max * n * δ * Real.sqrt (nodeNormSq u) :=
    fun u ↦ sqrt_nodeNormSq_consensusPerturbation_stateMsg_of_le hW.1 hw_max.le hW_le hq u
  have hball_all : ∀ s : ℕ, ∀ j : V,
      (qgtStateTrajectory W q α g x₀ (fun k ↦ g k (x₀ k)) s).1 j ∈ closedBall (0 : E) R_inv :=
    fun s j ↦ hball_inv hα0 hα_b hq.1 hδ_b hmsg_sum hmsg_bd hmsg_ball s j
  set traj := qgtStateTrajectory W q α g x₀ (fun j ↦ g j (x₀ j))
  set e1 : ℕ → ℝ := fun s ↦ ‖nodeMean (traj s).1 - x_star‖
  set e2 : ℕ → ℝ := fun s ↦ Real.sqrt (nodeNormSq (fun j ↦ (traj s).1 j - nodeMean (traj s).1))
  set e3 : ℕ → ℝ := fun s ↦ Real.sqrt (nodeNormSq (fun j ↦ (traj s).2 j - nodeMean (traj s).2))
  have hx_norm_bound : ∀ s : ℕ, Real.sqrt (nodeNormSq (traj s).1) ≤
      2 * Real.sqrt n * e1 s + 2 * e2 s + 2 * Real.sqrt n * ‖x_star‖ := fun s ↦ by
    have h1 := sqrt_nodeNormSq_add_le_main (fun j : V ↦ (traj s).1 j - x_star) (fun _ : V ↦ x_star)
    have hconst : Real.sqrt (nodeNormSq (fun _ : V ↦ x_star)) = Real.sqrt n * ‖x_star‖ := by
      rw [nodeNormSq_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Real.sqrt_mul hn_pos.le, Real.sqrt_sq (norm_nonneg _)]
    have h2 := sqrt_nodeNormSq_sub_const_le_main (traj s).1 x_star
    rw [show (fun j : V ↦ (traj s).1 j - x_star) + (fun _ : V ↦ x_star) = (traj s).1 by
      ext j; simp, hconst] at h1
    linarith [show 0 ≤ Real.sqrt n * e1 s by positivity,
      show 0 ≤ Real.sqrt n * ‖x_star‖ by positivity, (Real.sqrt_nonneg _ : 0 ≤ e2 s)]
  have hz_norm_bound : ∀ s : ℕ, Real.sqrt (nodeNormSq (traj s).2) ≤
      L * Real.sqrt n * e1 s + L * e2 s + e3 s := fun s ↦ by
    have hz_sum : ∑ j : V, (traj s).2 j = ∑ j : V, g j ((traj s).1 j) := by
      have hinv := sum_qgtTrajectory_z_sub_grad W (stateMsg q) α g x₀ (fun j ↦ g j (x₀ j))
        hmsg_sum s
      rw [sub_self] at hinv; exact sub_eq_zero.mp hinv
    have hmean_le := sqrt_card_mul_norm_nodeMean_grad_le_main hL_pos.le
      (fun j u v hu hv ↦ (hfL j).2.2 hu hv) hx_star hx_ball (traj s).1 (traj s).2
      (hball_all s) hz_sum
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [nodeNormSq_eq_card_mul_norm_sq_add_nodeNormSq_sub_mean (traj s).2]
    have hsq_mean : n * ‖nodeMean (traj s).2‖ ^ 2 ≤ (L * Real.sqrt n * e1 s + L * e2 s) ^ 2 := by
      rw [show n * ‖nodeMean (traj s).2‖ ^ 2 = (Real.sqrt n * ‖nodeMean (traj s).2‖) ^ 2 by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]]
      exact pow_le_pow_left₀ (by positivity) hmean_le 2
    change n * ‖nodeMean (traj s).2‖ ^ 2 +
        nodeNormSq (fun j ↦ (traj s).2 j - nodeMean (traj s).2) ≤
      (L * Real.sqrt n * e1 s + L * e2 s + e3 s) ^ 2
    rw [(Real.sq_sqrt (nodeNormSq_nonneg _) : e3 s ^ 2 = _).symm]
    have hnn3 : 0 ≤ (L * Real.sqrt n * e1 s + L * e2 s) * e3 s := by positivity
    nlinarith
  have hstep1 : ∀ s : ℕ,
      e1 (s + 1) ≤ (1 - α * (μ / (2 * n))) * e1 s + α * (L / Real.sqrt n) * e2 s := fun s ↦
    (dgt_three_error_step_on_ball_of_weightBalanced hσ0 hσ1 hscalar hL_pos hfL hμ hF x_star
      hx_star hx_ball (stateMsg q) hmsg_sum hα0 hα_q hα_m x₀ s (hball_all s) (hball_all (s + 1))).1
  have hstep2 : ∀ s : ℕ, e2 (s + 1) ≤
      δ * (2 * K_diff * Real.sqrt n) * e1 s + (σ + δ * (2 * K_diff)) * e2 s +
        α * e3 s + δ * (2 * K_diff * Real.sqrt n) * ‖x_star‖ := fun s ↦ by
    have h2 := (dgt_three_error_step_on_ball_of_weightBalanced hσ0 hσ1 hscalar hL_pos hfL hμ hF
      x_star hx_star hx_ball (stateMsg q) hmsg_sum hα0 hα_q hα_m x₀ s
      (hball_all s) (hball_all (s + 1))).2.1
    have hp := sqrt_nodeNormSq_consensusPerturbation_stateMsg_of_le hW.1 hw_max.le hW_le hq
      (traj s).1
    have hx := hx_norm_bound s
    change e2 (s + 1) ≤ σ * e2 s + α * e3 s +
      Real.sqrt (nodeNormSq (consensusPerturbation W (stateMsg q) (traj s).1)) at h2
    change Real.sqrt (nodeNormSq (consensusPerturbation W (stateMsg q) (traj s).1)) ≤
      K_diff * δ * Real.sqrt (nodeNormSq (traj s).1) at hp
    have hp' := hp.trans (mul_le_mul_of_nonneg_left hx (mul_nonneg hK_nonneg hq.1))
    linarith
  have hstep3 : ∀ s : ℕ, e3 (s + 1) ≤
      (α * (L ^ 2 * Real.sqrt n) + δ * (3 * L * K_diff * Real.sqrt n)) * e1 s +
        (2 * L + α * L ^ 2 + δ * (3 * L * K_diff)) * e2 s +
        (σ + α * L + δ * K_diff) * e3 s +
        δ * (2 * L * K_diff * Real.sqrt n) * ‖x_star‖ := fun s ↦ by
    have h3 := (dgt_three_error_step_on_ball_of_weightBalanced hσ0 hσ1 hscalar hL_pos hfL hμ hF
      x_star hx_star hx_ball (stateMsg q) hmsg_sum hα0 hα_q hα_m x₀ s
      (hball_all s) (hball_all (s + 1))).2.2
    have hpx := sqrt_nodeNormSq_consensusPerturbation_stateMsg_of_le hW.1 hw_max.le hW_le hq
      (traj s).1
    have hpz := sqrt_nodeNormSq_consensusPerturbation_stateMsg_of_le hW.1 hw_max.le hW_le hq
      (traj s).2
    have hx := hx_norm_bound s
    have hz := hz_norm_bound s
    change e3 (s + 1) ≤ α * (L ^ 2 * Real.sqrt n) * e1 s + (2 * L + α * L ^ 2) * e2 s +
      (σ + α * L) * e3 s +
      L * Real.sqrt (nodeNormSq (consensusPerturbation W (stateMsg q) (traj s).1)) +
      Real.sqrt (nodeNormSq (consensusPerturbation W (stateMsg q) (traj s).2)) at h3
    change Real.sqrt (nodeNormSq (consensusPerturbation W (stateMsg q) (traj s).1)) ≤
      K_diff * δ * Real.sqrt (nodeNormSq (traj s).1) at hpx
    change Real.sqrt (nodeNormSq (consensusPerturbation W (stateMsg q) (traj s).2)) ≤
      K_diff * δ * Real.sqrt (nodeNormSq (traj s).2) at hpz
    have hpx' := mul_le_mul_of_nonneg_left
      (hpx.trans (mul_le_mul_of_nonneg_left hx (mul_nonneg hK_nonneg hq.1))) hL_pos.le
    have hpz' := hpz.trans (mul_le_mul_of_nonneg_left hz (mul_nonneg hK_nonneg hq.1))
    linarith
  have hVt := (hlyap (e1 := e1) (e2 := e2) (e3 := e3) hq.1 hδ_s (norm_nonneg x_star)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _)
    hstep1 hstep2 hstep3 t).2
  have he1_le : e1 t ≤ (1 / w1) * (w1 * e1 t + w2 * e2 t + e3 t) := by
    have h1 : w1 * e1 t ≤ w1 * e1 t + w2 * e2 t + e3 t := by
      linarith [mul_nonneg hw2_w.le (Real.sqrt_nonneg
        (nodeNormSq (fun j ↦ (traj t).1 j - nodeMean (traj t).1))),
        Real.sqrt_nonneg (nodeNormSq (fun j ↦ (traj t).2 j - nodeMean (traj t).2))]
    rw [one_div, inv_mul_eq_div]; exact (le_div_iff₀' hw1).mpr h1
  have he2_le : e2 t ≤ (1 / w2) * (w1 * e1 t + w2 * e2 t + e3 t) := by
    have h2 : w2 * e2 t ≤ w1 * e1 t + w2 * e2 t + e3 t := by
      linarith [mul_nonneg hw1.le (norm_nonneg (nodeMean (traj t).1 - x_star)),
        Real.sqrt_nonneg (nodeNormSq (fun j ↦ (traj t).2 j - nodeMean (traj t).2))]
    rw [one_div, inv_mul_eq_div]; exact (le_div_iff₀' hw2_w).mpr h2
  have htri : ‖(traj t).1 i - x_star‖ ≤ e2 t + e1 t := by
    have h1 := norm_apply_le_sqrt_nodeNormSq_main (fun j ↦ (traj t).1 j - nodeMean (traj t).1) i
    have h2 : ‖(traj t).1 i - x_star‖ ≤
        ‖(traj t).1 i - nodeMean (traj t).1‖ + ‖nodeMean (traj t).1 - x_star‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le ((traj t).1 i - nodeMean (traj t).1) (nodeMean (traj t).1 - x_star)
    linarith
  change w1 * e1 t + w2 * e2 t + e3 t ≤ γ ^ t * V0 + B_sg / (1 - γ) * δ * ‖x_star‖ at hVt
  have hmul := mul_le_mul_of_nonneg_left hVt (by positivity : 0 ≤ 1 / w1 + 1 / w2)
  have hC_le : ((1 / w1 + 1 / w2) * V0) * γ ^ t ≤ C₀ * γ ^ t :=
    mul_le_mul_of_nonneg_right (by simp only [C₀]; linarith) (pow_nonneg hγ_mem.1.le t)
  have hB_le : ((1 / w1 + 1 / w2) * (B_sg / (1 - γ))) * (δ * ‖x_star‖) ≤ B * δ * ‖x_star‖ := by
    rw [mul_assoc B δ ‖x_star‖]
    exact mul_le_mul_of_nonneg_right (by simp only [B]; linarith)
      (mul_nonneg hq.1 (norm_nonneg x_star))
  have _hid : (1 / w1 + 1 / w2) * (γ ^ t * V0 + B_sg / (1 - γ) * δ * ‖x_star‖) =
      ((1 / w1 + 1 / w2) * V0) * γ ^ t +
      ((1 / w1 + 1 / w2) * (B_sg / (1 - γ))) * (δ * ‖x_star‖) := by ring
  linarith

/-- **Locally Smooth Weight-Balanced State-Quantized DGT Convergence**:
For any weight-balanced matrix `W` whose row sums satisfy `∑ j, W i j ≤ d_max < 1` and whose
symmetrized weights satisfy `w_min ≤ (W i j + W j i) / 2` (`0 < w_min`) along every edge of a
connected simple graph `G`, state-quantized DGT (`qgtStateTrajectory W`) keeps all iterates
bounded and converges geometrically to an `O(δ * ‖x_star‖)` neighborhood of the global minimizer
`x_star`. -/
theorem dgt_state_quantized_weightBalanced_ball_convergence {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : SimpleGraph V)
    (hG : G.Connected) {W : V → V → ℝ} (hW : IsWeightBalanced W)
    {w_min d_max : ℝ} (hw_min : 0 < w_min) (hd_lt : d_max < 1)
    (hd : ∀ i : V, ∑ j : V, W i j ≤ d_max)
    (hsupp : ∀ i j : V, G.Adj i j → w_min ≤ (W i j + W j i) / 2)
    {f : V → E → ℝ} {g : V → E → E}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, ∀ i : V, HasLipschitzGradOnBall L R (f i) (g i))
    {μ : ℝ} (hμ : 0 < μ) (hF : StrongConvexOn Set.univ μ (fun u : E ↦ ∑ i : V, f i u))
    (x_star : E) (hx_star : ∑ i : V, g i x_star = 0) (x₀ : V → E) :
    ∃ α_max > 0, ∃ δ_max > 0,
      ∀ {α : ℝ}, 0 < α → α ≤ α_max →
        ∃ C₀ > 0, ∃ B > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
          ∀ {δ : ℝ} {q : E → E}, IsSectorQuantizer δ q → δ ≤ δ_max →
            ∀ (t : ℕ) (i : V),
              ‖(qgtStateTrajectory W q α g x₀ (fun j ↦ g j (x₀ j)) t).1 i - x_star‖ ≤
                C₀ * γ ^ t + B * δ * ‖x_star‖ := by
  set σ : ℝ := if Fintype.card V = 1 then 0 else wbConsensusRate G w_min d_max
  have hσ0 : 0 ≤ σ := by
    by_cases h1 : Fintype.card V = 1
    · simp [σ, h1]
    · simp only [σ, h1, ↓reduceIte]; exact wbConsensusRate_nonneg G w_min d_max
  have hσ1 : σ < 1 := by
    by_cases h1 : Fintype.card V = 1
    · simp [σ, h1]
    · have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp
        (by have := Fintype.card_pos (α := V); omega)
      simp only [σ, h1, ↓reduceIte]
      exact wbConsensusRate_lt_one hG hw_min hd_lt
  have hscalar : ∀ y : V → ℝ,
      ∑ i : V, (y i + ∑ j : V, W i j * (y j - y i) - (∑ k : V, y k) / Fintype.card V) ^ 2 ≤
        σ ^ 2 * ∑ i : V, (y i - (∑ k : V, y k) / Fintype.card V) ^ 2 := fun y ↦ by
    by_cases h1 : Fintype.card V = 1
    · have hzero : ∀ i : V,
          y i + ∑ j : V, W i j * (y j - y i) - (∑ k : V, y k) / Fintype.card V = 0 := fun i ↦ by
        have huniq : ∀ j : V, j = i := fun j ↦ Fintype.card_le_one_iff.mp h1.le j i
        have hdiff : ∑ j : V, W i j * (y j - y i) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [huniq j, sub_self, mul_zero]
        have hsum : ∑ k : V, y k = y i :=
          Finset.sum_eq_single i (fun j _ hj ↦ absurd (huniq j) hj)
            (fun hi ↦ absurd (Finset.mem_univ i) hi)
        rw [hdiff, hsum, h1]; norm_num
      simp_rw [hzero]
      simp [σ, h1]
    · simp only [σ, h1, ↓reduceIte]
      exact sum_sq_wbConsensusStep_sub_mean_le G hW hw_min.le hd_lt.le hd hsupp y
  have hW_le_one : ∀ i j : V, W i j ≤ 1 := fun i j ↦
    (Finset.single_le_sum (fun k _ ↦ hW.1 i k) (Finset.mem_univ j)).trans ((hd i).trans hd_lt.le)
  exact dgt_state_quantized_ball_convergence_of_contraction hW zero_lt_one hW_le_one hσ0 hσ1
    hscalar hf hμ hF x_star hx_star x₀

/-- **Locally Smooth Weight-Balanced Logarithmic-Quantized DGT Convergence**:
Specialization of `dgt_state_quantized_weightBalanced_ball_convergence` to componentwise
logarithmic quantization `vecLogQuantize d ρ` (`0 < ρ ≤ ρ_max`) on `EuclideanSpace ℝ (Fin d)`. -/
theorem dgt_state_logQuantize_weightBalanced_ball_convergence {V : Type*} [Fintype V] [Nonempty V]
    (d : ℕ) (G : SimpleGraph V)
    (hG : G.Connected) {W : V → V → ℝ} (hW : IsWeightBalanced W)
    {w_min d_max : ℝ} (hw_min : 0 < w_min) (hd_lt : d_max < 1)
    (hd : ∀ i : V, ∑ j : V, W i j ≤ d_max)
    (hsupp : ∀ i j : V, G.Adj i j → w_min ≤ (W i j + W j i) / 2)
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, ∀ i : V, HasLipschitzGradOnBall L R (f i) (g i))
    {μ : ℝ} (hμ : 0 < μ)
    (hF : StrongConvexOn Set.univ μ (fun u : EuclideanSpace ℝ (Fin d) ↦ ∑ i : V, f i u))
    (x_star : EuclideanSpace ℝ (Fin d)) (hx_star : ∑ i : V, g i x_star = 0)
    (x₀ : V → EuclideanSpace ℝ (Fin d)) :
    ∃ α_max > 0, ∃ ρ_max > 0,
      ∀ {α : ℝ}, 0 < α → α ≤ α_max →
        ∃ C₀ > 0, ∃ B > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
          (∀ {ρ : ℝ}, 0 < ρ → ρ ≤ ρ_max →
            ∀ (t : ℕ) (i : V),
              ‖(qgtStateTrajectory W (vecLogQuantize d ρ) α g x₀
                (fun j ↦ g j (x₀ j)) t).1 i - x_star‖ ≤
                C₀ * γ ^ t + B * (Real.exp (ρ / 2) - 1) * ‖x_star‖) ∧
          Tendsto (fun ρ : ℝ ↦ B * (Real.exp (ρ / 2) - 1) * ‖x_star‖)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨α_max, hα_max, δ_max, hδ_max, hconv⟩ :=
    dgt_state_quantized_weightBalanced_ball_convergence G hG hW hw_min hd_lt hd hsupp
      hf hμ hF x_star hx_star x₀
  refine ⟨α_max, hα_max, 2 * Real.log (1 + δ_max),
    mul_pos two_pos (Real.log_pos (by linarith)), fun {α} hα0 hα ↦ ?_⟩
  obtain ⟨C₀, hC₀, B, hB, γ, hγ, hbound⟩ := hconv hα0 hα
  refine ⟨C₀, hC₀, B, hB, γ, hγ, fun {ρ} hρ0 hρ_le t i ↦ ?_, ?_⟩
  · have hexp : Real.exp (ρ / 2) ≤ 1 + δ_max :=
      (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log (by linarith))
    exact hbound (isSectorQuantizer_vecLogQuantize d hρ0) (by linarith) t i
  · simpa using ((by fun_prop : Continuous
      (fun ρ : ℝ ↦ B * (Real.exp (ρ / 2) - 1) * ‖x_star‖)).tendsto 0).mono_left
      nhdsWithin_le_nhds

/-- **Locally Smooth State-Quantized DGT Convergence**:
For any connected simple graph `G` with balanced step `0 < w` (`w * G.maxLapEigenvalue < 2`),
globally `μ`-strongly convex sum `∑ i, f i` with minimizer `x_star`, and local objectives whose
gradients are Lipschitz on every bounded closed ball `closedBall 0 R` (`∀ R ≥ 0, ∃ L, ...`),
every fixed `(x_star, x₀)` admits step-size and sector thresholds `α_max, δ_max > 0` such that
for every `0 < α ≤ α_max`, there exist `C₀, B > 0` and `γ ∈ Set.Ioo 0 1` (independent of `δ`,
`q`, `t`, and `i`) under which state-quantized DGT satisfies
`‖x_t i - x_star‖ ≤ C₀ * γ ^ t + B * δ * ‖x_star‖` for all `IsSectorQuantizer δ q` (`δ ≤ δ_max`),
`t : ℕ`, and `i : V`. -/
theorem dgt_state_quantized_ball_convergence {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {w : ℝ} (hw0 : 0 < w) (hw2 : w * G.maxLapEigenvalue < 2)
    {f : V → E → ℝ} {g : V → E → E}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, ∀ i : V, HasLipschitzGradOnBall L R (f i) (g i))
    {μ : ℝ} (hμ : 0 < μ) (hF : StrongConvexOn Set.univ μ (fun u : E ↦ ∑ i : V, f i u))
    (x_star : E) (hx_star : ∑ i : V, g i x_star = 0) (x₀ : V → E) :
    ∃ α_max > 0, ∃ δ_max > 0,
      ∀ {α : ℝ}, 0 < α → α ≤ α_max →
        ∃ C₀ > 0, ∃ B > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
          ∀ {δ : ℝ} {q : E → E}, IsSectorQuantizer δ q → δ ≤ δ_max →
            ∀ (t : ℕ) (i : V),
              ‖(qgtStateTrajectory (graphWeightMatrix G w) q α g x₀
                (fun j ↦ g j (x₀ j)) t).1 i - x_star‖ ≤
                C₀ * γ ^ t + B * δ * ‖x_star‖ := by
  set σ : ℝ := if Fintype.card V = 1 then 0 else consensusRate G w
  have hσ0 : 0 ≤ σ := by
    by_cases h1 : Fintype.card V = 1
    · simp [σ, h1]
    · simp only [σ, h1, ↓reduceIte]; exact consensusRate_nonneg G w
  have hσ1 : σ < 1 := by
    by_cases h1 : Fintype.card V = 1
    · simp [σ, h1]
    · have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp
        (by have := Fintype.card_pos (α := V); omega)
      simp only [σ, h1, ↓reduceIte]; exact consensusRate_lt_one hG hw0 hw2
  have hscalar : ∀ y : V → ℝ,
      ∑ i : V, (y i + ∑ j : V, graphWeightMatrix G w i j * (y j - y i) -
          (∑ k : V, y k) / Fintype.card V) ^ 2 ≤
        σ ^ 2 * ∑ i : V, (y i - (∑ k : V, y k) / Fintype.card V) ^ 2 := fun y ↦ by
    have hstep : ∀ i : V,
        y i + ∑ j : V, graphWeightMatrix G w i j * (y j - y i) =
          y i - w * (Finset.univ.filter (G.Adj i)).sum (fun j ↦ y i - y j) := fun i ↦ by
      rw [Finset.mul_sum, Finset.sum_filter, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [graphWeightMatrix_apply]; split_ifs <;> ring
    simp_rw [hstep]
    by_cases h1 : Fintype.card V = 1
    · have hzero : ∀ i : V,
          y i - w * (Finset.univ.filter (G.Adj i)).sum (fun j ↦ y i - y j) -
            (∑ k : V, y k) / Fintype.card V = 0 := fun i ↦ by
        have huniq : ∀ j : V, j = i := fun j ↦ Fintype.card_le_one_iff.mp h1.le j i
        have hfilt : Finset.univ.filter (G.Adj i) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          rw [huniq j]; exact G.loopless.irrefl i
        have hsum : ∑ k : V, y k = y i :=
          Finset.sum_eq_single i (fun j _ hj ↦ absurd (huniq j) hj)
            (fun hi ↦ absurd (Finset.mem_univ i) hi)
        rw [hfilt, Finset.sum_empty, hsum, h1]; norm_num
      simp_rw [hzero]
      simp [σ, h1]
    · have hrate : consensusRate G w ^ 2 =
          max ((1 - w * G.algebraicConnectivity) ^ 2) ((1 - w * G.maxLapEigenvalue) ^ 2) := by
        rw [consensusRate_def, ← sq_abs (1 - w * G.algebraicConnectivity),
          ← sq_abs (1 - w * G.maxLapEigenvalue)]
        rcases le_total |1 - w * G.algebraicConnectivity| |1 - w * G.maxLapEigenvalue| with h | h
        · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (abs_nonneg _) h 2)]
        · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (abs_nonneg _) h 2)]
      simp only [σ, h1, ↓reduceIte, hrate]
      exact sum_sq_consensusStep_sub_mean_le G w hw0.le y
  exact dgt_state_quantized_ball_convergence_of_contraction
    (isWeightBalanced_graphWeightMatrix G hw0.le) hw0
    (fun i j ↦ by rw [graphWeightMatrix_apply]; split_ifs <;> [exact le_rfl; exact hw0.le])
    hσ0 hσ1 hscalar hf hμ hF x_star hx_star x₀

/-- **Locally Smooth Logarithmic-Quantized DGT Convergence**:
Specialization of `dgt_state_quantized_ball_convergence` to componentwise logarithmic quantization
`vecLogQuantize d ρ` (`0 < ρ ≤ ρ_max`) on `EuclideanSpace ℝ (Fin d)`: the iterates remain bounded
and satisfy `‖x_t i - x_star‖ ≤ C₀ * γ ^ t + B * (Real.exp (ρ / 2) - 1) * ‖x_star‖` with the
steady-state optimality gap vanishing as `ρ → 0⁺`. -/
theorem dgt_state_logQuantize_ball_convergence {V : Type*} [Fintype V] [Nonempty V]
    (d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {w : ℝ} (hw0 : 0 < w) (hw2 : w * G.maxLapEigenvalue < 2)
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, ∀ i : V, HasLipschitzGradOnBall L R (f i) (g i))
    {μ : ℝ} (hμ : 0 < μ)
    (hF : StrongConvexOn Set.univ μ (fun u : EuclideanSpace ℝ (Fin d) ↦ ∑ i : V, f i u))
    (x_star : EuclideanSpace ℝ (Fin d)) (hx_star : ∑ i : V, g i x_star = 0)
    (x₀ : V → EuclideanSpace ℝ (Fin d)) :
    ∃ α_max > 0, ∃ ρ_max > 0,
      ∀ {α : ℝ}, 0 < α → α ≤ α_max →
        ∃ C₀ > 0, ∃ B > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
          (∀ {ρ : ℝ}, 0 < ρ → ρ ≤ ρ_max →
            ∀ (t : ℕ) (i : V),
              ‖(qgtStateTrajectory (graphWeightMatrix G w) (vecLogQuantize d ρ) α g x₀
                (fun j ↦ g j (x₀ j)) t).1 i - x_star‖ ≤
                C₀ * γ ^ t + B * (Real.exp (ρ / 2) - 1) * ‖x_star‖) ∧
          Tendsto (fun ρ : ℝ ↦ B * (Real.exp (ρ / 2) - 1) * ‖x_star‖)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨α_max, hα_max, δ_max, hδ_max, hconv⟩ :=
    dgt_state_quantized_ball_convergence G hG hw0 hw2 hf hμ hF x_star hx_star x₀
  refine ⟨α_max, hα_max, 2 * Real.log (1 + δ_max),
    mul_pos two_pos (Real.log_pos (by linarith)), fun {α} hα0 hα ↦ ?_⟩
  obtain ⟨C₀, hC₀, B, hB, γ, hγ, hbound⟩ := hconv hα0 hα
  refine ⟨C₀, hC₀, B, hB, γ, hγ, fun {ρ} hρ0 hρ_le t i ↦ ?_, ?_⟩
  · have hexp : Real.exp (ρ / 2) ≤ 1 + δ_max :=
      (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log (by linarith))
    exact hbound (isSectorQuantizer_vecLogQuantize d hρ0) (by linarith) t i
  · simpa using ((by fun_prop : Continuous
      (fun ρ : ℝ ↦ B * (Real.exp (ρ / 2) - 1) * ‖x_star‖)).tendsto 0).mono_left
      nhdsWithin_le_nhds

end LocallySmoothMain

end PaperLib.Optimization.DistributedGradientTracking
