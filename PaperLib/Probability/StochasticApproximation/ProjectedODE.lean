/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.StochasticApproximation.ProjectedBoxFlow

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Box-Constrained Projected Stochastic Approximation and the Kushner–Clark Theorem

Skorokhod reflection oscillation bounds, subsequential compact convergence to Carathéodory
projected box ODE solutions, Benaïm–Kushner–Clark asymptotic pseudotrajectory tracking, and
global attractor convergence (both deterministic and almost-sure formulations) for projected
stochastic approximation iterations
$X_{n+1} = \Pi_{[a, b]}\bigl(X_n + a_n (h(X_n) + \xi_n + \beta_n)\bigr)$ on compact
coordinate hyperrectangles $[a, b] \subset \mathbb{R}^d$.

## Main declarations

* `ProbabilityTheory.abs_clamp_iter_sub_le`: Skorokhod reflection oscillation inequality for
  one-dimensional clamped recurrences on `[a, b]`.
* `ProbabilityTheory.exists_subseq_tendsto_isProjectedBoxSol`: Kushner–Clark subsequential
  uniform convergence on compact intervals to a Carathéodory projected box solution
  `ProbabilityTheory.IsProjectedBoxSol`.
* `ProbabilityTheory.isAsymptoticPseudotrajectory_projectedBoxSA`: Benaïm–Kushner–Clark
  asymptotic pseudotrajectory theorem for interpolated box-projected iterations with respect to
  `ProbabilityTheory.projectedBoxFlow`.
* `ProbabilityTheory.IsGloballyAsymptoticallyStableBoxSet`,
  `ProbabilityTheory.isGloballyAsymptoticallyStableBoxSet_def`,
  `ProbabilityTheory.isGloballyAsymptoticallyStableBoxSet_iff`: globally asymptotically stable
  compact attractor predicate for `ProbabilityTheory.projectedBoxFlow` on `boxSet a b`.
* `ProbabilityTheory.tendsto_infDist_of_projectedBoxSA_attractor`: deterministic Kushner–Clark
  attractor convergence (`Metric.infDist` decay for continuous and discrete trajectories and
  `aptOmegaLimit ⊆ A`).
* `ProbabilityTheory.ae_tendsto_infDist_of_projectedBoxSA_attractor`: almost-sure Kushner–Clark
  attractor convergence on a measure space `(Ω, μ)`.
-/

namespace ProbabilityTheory

public section

open Filter Finset intervalIntegral MeasureTheory Metric Set Topology
open scoped NNReal ENNReal

/-! ### 1. Skorokhod Reflection Inequality and Subsequential Carathéodory Limits -/

section SkorokhodAndSubseq

private lemma sum_Ico_succ_sub {x : ℕ → ℝ} {m n : ℕ} (hmn : m ≤ n) :
    ∑ j ∈ Finset.Ico m n, (x (j + 1) - x j) = x n - x m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih => rw [Finset.sum_Ico_succ_top hmk, ih]; ring

private lemma clamp_iter_sub_le {x δ : ℕ → ℝ} {a b B : ℝ}
    (hx_mem : ∀ k, x k ∈ Set.Icc a b)
    (hrec : ∀ k, x (k + 1) = min b (max a (x k + δ k)))
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hbound : ∀ m n, k₁ ≤ m → m ≤ n → n ≤ k₂ → ∑ j ∈ Finset.Ico m n, δ j ≤ B) :
    x k₂ - x k₁ ≤ B := by
  have hstep : ∀ j, a < x (j + 1) → x (j + 1) - x j ≤ δ j := fun j hj ↦ by
    have h1 : x (j + 1) ≤ max a (x j + δ j) := hrec j ▸ min_le_right b _
    have hlt : a < max a (x j + δ j) := hj.trans_le h1
    have hxj : a < x j + δ j := by
      by_contra! hle; rw [max_eq_left hle] at hlt; exact lt_irrefl a hlt
    rw [max_eq_right hxj.le] at h1; linarith
  classical
  let S : Finset ℕ := (Finset.Icc k₁ k₂).filter fun m ↦ x m = a
  by_cases hS : S.Nonempty
  · obtain ⟨hm₀_Icc, hm₀_eq⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS)
    obtain ⟨hm₀_ge, hm₀_le⟩ := Finset.mem_Icc.mp hm₀_Icc
    have hsum_le : x k₂ - x (S.max' hS) ≤ ∑ j ∈ Finset.Ico (S.max' hS) k₂, δ j := by
      rw [← sum_Ico_succ_sub hm₀_le]
      refine Finset.sum_le_sum fun j hj ↦ hstep j ?_
      obtain ⟨hm₀j, hjk₂⟩ := Finset.mem_Ico.mp hj
      exact lt_of_le_of_ne (hx_mem (j + 1)).1 (Ne.symm fun heq ↦
        not_lt_of_ge (Finset.le_max' S (j + 1) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨hm₀_ge.trans (Nat.le_succ_of_le hm₀j), hjk₂⟩, heq⟩)) (Nat.lt_succ_of_le hm₀j))
    have hxk₁_ge : x (S.max' hS) ≤ x k₁ := hm₀_eq ▸ (hx_mem k₁).1
    linarith [hbound (S.max' hS) k₂ hm₀_ge hm₀_le le_rfl]
  · have hsum_le : x k₂ - x k₁ ≤ ∑ j ∈ Finset.Ico k₁ k₂, δ j := by
      rw [← sum_Ico_succ_sub hk]
      refine Finset.sum_le_sum fun j hj ↦ hstep j ?_
      obtain ⟨hk₁j, hjk₂⟩ := Finset.mem_Ico.mp hj
      exact lt_of_le_of_ne (hx_mem (j + 1)).1 (Ne.symm fun heq ↦
        hS ⟨j + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨hk₁j.trans (Nat.le_succ j), hjk₂⟩, heq⟩⟩)
    exact hsum_le.trans (hbound k₁ k₂ le_rfl hk le_rfl)

/-- **Skorokhod reflection oscillation inequality**: for a clamped iteration
`x (k + 1) = min b (max a (x k + δ k))` remaining in `[a, b]`, if every sub-window sum of `δ`
inside `[k₁, k₂]` (`k₁ ≤ k₂`) has absolute value at most `B`, then `|x k₂ - x k₁| ≤ B`. -/
theorem abs_clamp_iter_sub_le {x δ : ℕ → ℝ} {a b B : ℝ}
    (hx_mem : ∀ k, x k ∈ Set.Icc a b)
    (hrec : ∀ k, x (k + 1) = min b (max a (x k + δ k)))
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hbound : ∀ m n, k₁ ≤ m → m ≤ n → n ≤ k₂ → |∑ j ∈ Finset.Ico m n, δ j| ≤ B) :
    |x k₂ - x k₁| ≤ B := by
  have hup := clamp_iter_sub_le hx_mem hrec hk fun m n hm hmn hn ↦
    (le_abs_self _).trans (hbound m n hm hmn hn)
  have hab : a ≤ b := (hx_mem 0).1.trans (hx_mem 0).2
  have hrec_neg : ∀ k, (-x (k + 1)) = min (-a) (max (-b) (-x k + -δ k)) := fun k ↦ by
    rw [hrec k]
    have hneg_add : -x k + -δ k = -(x k + δ k) := by ring
    rw [hneg_add]
    rcases le_total (x k + δ k) a with h1 | h1 <;> rcases le_total (x k + δ k) b with h2 | h2
    · rw [max_eq_left h1, min_eq_right hab, max_comm (-b), max_eq_left (neg_le_neg h2),
        min_eq_left (neg_le_neg h1)]
    · rw [le_antisymm hab (h2.trans h1)]; simp
    · rw [max_eq_right h1, min_eq_right h2, max_eq_right (neg_le_neg h2),
        min_eq_right (neg_le_neg h1)]
    · rw [max_eq_right h1, min_eq_left h2, max_eq_left (neg_le_neg h2),
        min_eq_right (neg_le_neg hab)]
  have hdn := clamp_iter_sub_le (x := fun k ↦ -x k) (δ := fun k ↦ -δ k) (a := -b) (b := -a)
    (fun k ↦ ⟨neg_le_neg (hx_mem k).2, neg_le_neg (hx_mem k).1⟩) hrec_neg hk
    fun m n hm hmn hn ↦ by
      rw [Finset.sum_neg_distrib]; exact (neg_le_abs _).trans (hbound m n hm hmn hn)
  exact abs_le.mpr ⟨by linarith, hup⟩

private lemma boxSA_mem {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {aStep : ℕ → ℝ}
    (ha_pos : ∀ n, 0 < aStep n) (ha_div : ¬ Summable aStep)
    {X ξ β : ℕ → EuclideanSpace ℝ (Fin d)} (hX0 : X 0 ∈ boxSet a b)
    (hrec : ∀ n, X (n + 1) = boxProj a b (X n + aStep n • (h (X n) + ξ n + β n))) :
    (∀ n, X n ∈ boxSet a b) ∧ ∀ t : ℝ, interpolatedPath aStep X t ∈ boxSet a b := by
  have hab : ∀ i, a i ≤ b i := nonempty_boxSet_iff.mp ⟨X 0, hX0⟩
  have hX : ∀ n, X n ∈ boxSet a b := by
    intro n; induction n with
    | zero => exact hX0
    | succ k _ => rw [hrec k]; exact boxProj_mem hab _
  exact ⟨hX, interpolatedPath_mem_of_convex ha_pos ha_div (convex_boxSet a b) hX⟩

private lemma boxSA_step_tendsto_zero {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContinuousOn h (boxSet a b))
    {aStep : ℕ → ℝ} (ha_pos : ∀ n, 0 < aStep n) (ha_zero : Tendsto aStep atTop (𝓝 0))
    {X ξ β : ℕ → EuclideanSpace ℝ (Fin d)} (hX : ∀ n, X n ∈ boxSet a b)
    (hrec : ∀ n, X (n + 1) = boxProj a b (X n + aStep n • (h (X n) + ξ n + β n)))
    (hξ : IsKushnerClarkNoise aStep ξ) (hβ : Tendsto β atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖aStep k • ξ k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖X (k + 1) - X k‖) atTop (𝓝 0) := by
  have hξ_step : Tendsto (fun k ↦ ‖aStep k • ξ k‖) atTop (𝓝 0) := by
    rw [isKushnerClarkNoise_iff] at hξ
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (ha_zero.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)))
    obtain ⟨N₂, hN₂⟩ := hξ 1 zero_lt_one ε hε
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hle : stepClock aStep (k + 1) ≤ stepClock aStep k + 1 := by
      rw [stepClock_succ]; linarith [hN₁ k ((le_max_left _ _).trans hk)]
    simpa using hN₂ k ((le_max_right _ _).trans hk) (k + 1) (Nat.le_succ k) hle
  obtain ⟨M₀, hM₀⟩ := ((isCompact_boxSet a b).image_of_continuousOn hh).isBounded.exists_norm_le
  let M_h : ℝ := max 0 M₀
  have hstep_le : ∀ k, ‖X (k + 1) - X k‖ ≤ aStep k * (M_h + ‖β k‖) + ‖aStep k • ξ k‖ := by
    intro k
    have hproj : boxProj a b (X k) = X k := boxProj_eq_self (hX k)
    calc ‖X (k + 1) - X k‖
        = ‖boxProj a b (X k + aStep k • (h (X k) + ξ k + β k)) - boxProj a b (X k)‖ := by
          rw [hrec k, hproj]
      _ ≤ ‖(X k + aStep k • (h (X k) + ξ k + β k)) - X k‖ := norm_boxProj_sub_le a b _ _
      _ = ‖aStep k • h (X k) + aStep k • β k + aStep k • ξ k‖ := by
          rw [add_sub_cancel_left, smul_add, smul_add]; abel_nf
      _ ≤ ‖aStep k • h (X k)‖ + ‖aStep k • β k‖ + ‖aStep k • ξ k‖ := by
          refine (norm_add_le _ _).trans ?_; gcongr; exact norm_add_le _ _
      _ ≤ aStep k * M_h + aStep k * ‖β k‖ + ‖aStep k • ξ k‖ := by
          simp only [norm_smul, Real.norm_of_nonneg (ha_pos k).le]
          have h1 : aStep k * ‖h (X k)‖ ≤ aStep k * M_h :=
            mul_le_mul_of_nonneg_left ((hM₀ (h (X k)) ⟨X k, hX k, rfl⟩).trans
              (le_max_right 0 M₀)) (ha_pos k).le
          linarith
      _ = aStep k * (M_h + ‖β k‖) + ‖aStep k • ξ k‖ := by ring
  have hzero_rhs : Tendsto (fun k ↦ aStep k * (M_h + ‖β k‖) + ‖aStep k • ξ k‖) atTop (𝓝 0) := by
    simpa using (ha_zero.mul (tendsto_const_nhds.add hβ.norm)).add hξ_step
  exact ⟨hξ_step, squeeze_zero (fun _ ↦ norm_nonneg _) hstep_le hzero_rhs⟩

private lemma boxSA_iter_oscillation {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {aStep : ℕ → ℝ} (ha_pos : ∀ n, 0 < aStep n)
    {X ξ β : ℕ → EuclideanSpace ℝ (Fin d)} (hX : ∀ n, X n ∈ boxSet a b)
    (hrec : ∀ n, X (n + 1) = boxProj a b (X n + aStep n • (h (X n) + ξ n + β n)))
    (hξ : IsKushnerClarkNoise aStep ξ) (hβ : Tendsto β atTop (𝓝 0))
    {M_h : ℝ} (hM_h_nn : 0 ≤ M_h) (hM_h : ∀ y ∈ boxSet a b, ‖h y‖ ≤ M_h)
    {W η : ℝ} (hW : 0 < W) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n₁ ≥ N, ∀ n₂ ≥ n₁, stepClock aStep n₂ ≤ stepClock aStep n₁ + W →
      ‖X n₂ - X n₁‖ ≤
        √(d : ℝ) * ((stepClock aStep n₂ - stepClock aStep n₁) * (M_h + η) + η) := by
  rw [isKushnerClarkNoise_iff] at hξ
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hβ η hη
  obtain ⟨N₂, hN₂⟩ := hξ W hW (η / 2) (half_pos hη)
  refine ⟨max N₁ N₂, fun n₁ hn₁ n₂ hn₁₂ hwin ↦ ?_⟩
  have hB_nn : 0 ≤ (stepClock aStep n₂ - stepClock aStep n₁) * (M_h + η) + η := by
    have h1 := stepClock_mono (fun k ↦ (ha_pos k).le) hn₁₂; positivity
  have hcoord : ∀ i : Fin d, |X n₂ i - X n₁ i| ≤
      (stepClock aStep n₂ - stepClock aStep n₁) * (M_h + η) + η := fun i ↦ by
    refine abs_clamp_iter_sub_le (x := fun k ↦ X k i)
      (δ := fun k ↦ aStep k * (h (X k) i + ξ k i + β k i))
      (fun k ↦ mem_boxSet_iff.mp (hX k) i)
      (fun k ↦ by
        have hab_i := (mem_boxSet_iff.mp (hX 0) i).1.trans (mem_boxSet_iff.mp (hX 0) i).2
        simp only [hrec k, boxProj_apply_of_le hab_i, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          mul_add, add_assoc]) hn₁₂ fun m n hm hmn hn ↦ ?_
    have hn_win := (stepClock_mono (fun k ↦ (ha_pos k).le) hn).trans hwin
    have hm_win := (stepClock_mono (fun k ↦ (ha_pos k).le) (hmn.trans hn)).trans hwin
    have hξ_sum : ‖∑ j ∈ Finset.Ico m n, aStep j • ξ j‖ ≤ η := by
      rw [show ∑ j ∈ Finset.Ico m n, aStep j • ξ j =
          (∑ j ∈ Finset.Ico n₁ n, aStep j • ξ j) -
            (∑ j ∈ Finset.Ico n₁ m, aStep j • ξ j) from by
        rw [← Finset.sum_Ico_consecutive (fun j ↦ aStep j • ξ j) hm hmn, add_sub_cancel_left]]
      linarith [norm_sub_le (∑ j ∈ Finset.Ico n₁ n, aStep j • ξ j)
          (∑ j ∈ Finset.Ico n₁ m, aStep j • ξ j),
        (hN₂ n₁ ((le_max_right _ _).trans hn₁) n (hm.trans hmn) hn_win).le,
        (hN₂ n₁ ((le_max_right _ _).trans hn₁) m hm hm_win).le]
    have hdrift_sum : ‖∑ j ∈ Finset.Ico m n, aStep j • (h (X j) + β j)‖ ≤
        (stepClock aStep n₂ - stepClock aStep n₁) * (M_h + η) := by
      calc ‖∑ j ∈ Finset.Ico m n, aStep j • (h (X j) + β j)‖
          ≤ ∑ j ∈ Finset.Ico m n, ‖aStep j • (h (X j) + β j)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Ico m n, aStep j * (M_h + η) := Finset.sum_le_sum fun j hj ↦ by
            rw [norm_smul, Real.norm_of_nonneg (ha_pos j).le]
            have hj_ge : N₁ ≤ j :=
              (le_max_left _ _).trans (hn₁.trans (hm.trans (Finset.mem_Ico.mp hj).1))
            refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
              (add_le_add (hM_h _ (hX j))
                (by simpa [dist_zero_right] using (hN₁ j hj_ge).le))) (ha_pos j).le
        _ = (stepClock aStep n - stepClock aStep m) * (M_h + η) := by
            rw [← Finset.sum_mul, stepClock_sub_of_le hmn]
        _ ≤ (stepClock aStep n₂ - stepClock aStep n₁) * (M_h + η) := by
            have hle1 := stepClock_mono (fun k ↦ (ha_pos k).le) hn
            have hle2 := stepClock_mono (fun k ↦ (ha_pos k).le) hm; gcongr
    have hs1 : (∑ j ∈ Finset.Ico m n, aStep j • (h (X j) + β j)) i =
        ∑ j ∈ Finset.Ico m n, aStep j * (h (X j) i + β j i) := by
      change (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
        (∑ j ∈ Finset.Ico m n, aStep j • (h (X j) + β j))) i = _
      rw [map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp; ring
    have hs2 : (∑ j ∈ Finset.Ico m n, aStep j • ξ j) i =
        ∑ j ∈ Finset.Ico m n, aStep j * ξ j i := by
      change (WithLp.linearEquiv 2 ℝ (Fin d → ℝ) (∑ j ∈ Finset.Ico m n, aStep j • ξ j)) i = _
      rw [map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp
    have hvec_eq : (∑ j ∈ Finset.Ico m n, aStep j * (h (X j) i + ξ j i + β j i)) =
        (∑ j ∈ Finset.Ico m n, aStep j • (h (X j) + β j)) i +
          (∑ j ∈ Finset.Ico m n, aStep j • ξ j) i := by
      rw [hs1, hs2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hvec_eq]
    have hcomp1 := PiLp.norm_apply_le (∑ j ∈ Finset.Ico m n, aStep j • (h (X j) + β j)) i
    have hcomp2 := PiLp.norm_apply_le (∑ j ∈ Finset.Ico m n, aStep j • ξ j) i
    rw [Real.norm_eq_abs] at hcomp1 hcomp2
    linarith [abs_add_le
      ((∑ j ∈ Finset.Ico m n, aStep j • (h (X j) + β j)) i)
      ((∑ j ∈ Finset.Ico m n, aStep j • ξ j) i)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  calc ∑ i : Fin d, (X n₂ i - X n₁ i) ^ 2
      ≤ ∑ _i : Fin d, ((stepClock aStep n₂ - stepClock aStep n₁) * (M_h + η) + η) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
    _ = (d : ℝ) * ((stepClock aStep n₂ - stepClock aStep n₁) * (M_h + η) + η) ^ 2 := by simp

private lemma stepClockIndex_mono_of_pos {aStep : ℕ → ℝ} (ha_pos : ∀ n, 0 < aStep n)
    (ha_div : ¬ Summable aStep) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) :
    stepClockIndex aStep t₁ ≤ stepClockIndex aStep t₂ := by
  by_contra! hlt
  have h1 := stepClock_mono (fun k ↦ (ha_pos k).le) (Nat.succ_le_of_lt hlt)
  linarith [(stepClockIndex_spec ha_pos ha_div ht₁).1,
    (stepClockIndex_spec ha_pos ha_div (ht₁.trans_le ht₁₂)).2]

private lemma le_stepClockIndex_of_stepClock_le {aStep : ℕ → ℝ} (ha_pos : ∀ n, 0 < aStep n)
    (ha_div : ¬ Summable aStep) {N : ℕ} {t : ℝ} (ht : 0 < t)
    (hclk : stepClock aStep (N + 1) ≤ t) : N ≤ stepClockIndex aStep t := by
  by_contra! hlt
  have h1 := stepClock_mono (fun k ↦ (ha_pos k).le) (Nat.succ_le_of_lt hlt)
  have h2 := stepClock_mono (fun k ↦ (ha_pos k).le) (Nat.le_succ N)
  linarith [(stepClockIndex_spec ha_pos ha_div ht).2]

private lemma boxSA_interpolatedPath_osc {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {aStep : ℕ → ℝ} (ha_pos : ∀ n, 0 < aStep n) (ha_div : ¬ Summable aStep)
    (ha_zero : Tendsto aStep atTop (𝓝 0))
    {X ξ β : ℕ → EuclideanSpace ℝ (Fin d)} (hX : ∀ n, X n ∈ boxSet a b)
    (hrec : ∀ n, X (n + 1) = boxProj a b (X n + aStep n • (h (X n) + ξ n + β n)))
    (hξ : IsKushnerClarkNoise aStep ξ) (hβ : Tendsto β atTop (𝓝 0))
    (hstep_zero : Tendsto (fun k ↦ ‖X (k + 1) - X k‖) atTop (𝓝 0))
    {M_h : ℝ} (hM_h_nn : 0 ≤ M_h) (hM_h : ∀ y ∈ boxSet a b, ‖h y‖ ≤ M_h)
    {W η : ℝ} (hW : 0 < W) (hη : 0 < η) :
    ∃ T₀ ≥ (1 : ℝ), ∀ t ≥ T₀, ∀ s ∈ Set.Icc 0 W,
      ‖interpolatedPath aStep X (t + s) - interpolatedPath aStep X t‖ ≤
        √(d : ℝ) * ((s + min 1 η) * (M_h + min 1 η) + min 1 η) + 2 * η := by
  let η₁ := min 1 η
  have hη₁ : 0 < η₁ := lt_min zero_lt_one hη
  obtain ⟨N_osc, hN_osc⟩ := boxSA_iter_oscillation ha_pos hX hrec hξ hβ hM_h_nn hM_h
    (by linarith : 0 < W + 2) hη₁
  obtain ⟨N_a, hN_a⟩ := eventually_atTop.mp
    ((ha_zero.eventually (gt_mem_nhds hη₁)).mono fun _ hj ↦ hj.le)
  obtain ⟨N_s, hN_s⟩ := Metric.tendsto_atTop.mp hstep_zero η hη
  refine ⟨max 1 (stepClock aStep (max N_osc (max N_a N_s) + 1)),
    le_max_left _ _, fun t ht s hs ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  have hspec₁ := stepClockIndex_spec ha_pos ha_div ht_pos
  have hspec₂ := stepClockIndex_spec ha_pos ha_div (by linarith [hs.1] : 0 < t + s)
  let n₁ := stepClockIndex aStep t; let n₂ := stepClockIndex aStep (t + s)
  have hn₁_ge : max N_osc (max N_a N_s) ≤ n₁ :=
    le_stepClockIndex_of_stepClock_le ha_pos ha_div ht_pos ((le_max_right (1 : ℝ) _).trans ht)
  have hn₁₂ : n₁ ≤ n₂ := stepClockIndex_mono_of_pos ha_pos ha_div ht_pos (by linarith [hs.1])
  have ha_n₁ : aStep n₁ ≤ η₁ := hN_a n₁ ((le_max_left _ _).trans ((le_max_right _ _).trans hn₁_ge))
  have hwin : stepClock aStep n₂ ≤ stepClock aStep n₁ + (W + 2) := by
    have h2 := hspec₁.2; rw [stepClock_succ] at h2
    have h3 : η₁ ≤ 1 := min_le_left _ _; linarith [hspec₂.1, hs.2]
  have hXn := hN_osc n₁ ((le_max_left _ _).trans hn₁_ge) n₂ hn₁₂ hwin
  have hclk : stepClock aStep n₂ - stepClock aStep n₁ ≤ s + η₁ := by
    have h2 := hspec₁.2; rw [stepClock_succ] at h2; linarith [hspec₂.1]
  have hpath_le : ∀ u m, stepClock aStep m ≤ u → u ≤ stepClock aStep (m + 1) →
      max N_a N_s ≤ m → dist (interpolatedPath aStep X u) (X m) ≤ η := fun u m h1 h2 hm ↦ by
    rw [dist_eq_norm]
    have hs1 := norm_interpolatedPath_sub_le ha_pos X ⟨h1, h2⟩
    have hs2 := hN_s m ((le_max_right _ _).trans hm)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hs2; exact hs1.trans hs2.le
  have hp₁ := hpath_le t n₁ hspec₁.1 hspec₁.2.le ((le_max_right _ _).trans hn₁_ge)
  have hp₂ := hpath_le (t + s) n₂ hspec₂.1 hspec₂.2.le
    ((le_max_right _ _).trans (hn₁_ge.trans hn₁₂))
  have htri : ‖interpolatedPath aStep X (t + s) - interpolatedPath aStep X t‖ ≤
      ‖X n₂ - X n₁‖ + 2 * η := by
    rw [← dist_eq_norm, ← dist_eq_norm (X n₂)]
    have h4 := dist_triangle4 (interpolatedPath aStep X (t + s)) (X n₂) (X n₁)
      (interpolatedPath aStep X t)
    rw [dist_comm (X n₁)] at h4; linarith
  have h1 : (stepClock aStep n₂ - stepClock aStep n₁) * (M_h + η₁) + η₁ ≤
      (s + η₁) * (M_h + η₁) + η₁ := by
    have hnn := sub_nonneg.mpr (stepClock_mono (fun k ↦ (ha_pos k).le) hn₁₂); gcongr
  linarith [mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg d)]

private lemma uniformContinuous_interpolatedPath_boxSA {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContinuousOn h (boxSet a b))
    {aStep : ℕ → ℝ} (ha_pos : ∀ n, 0 < aStep n) (ha_div : ¬ Summable aStep)
    (ha_zero : Tendsto aStep atTop (𝓝 0))
    {X ξ β : ℕ → EuclideanSpace ℝ (Fin d)} (hX : ∀ n, X n ∈ boxSet a b)
    (hrec : ∀ n, X (n + 1) = boxProj a b (X n + aStep n • (h (X n) + ξ n + β n)))
    (hξ : IsKushnerClarkNoise aStep ξ) (hβ : Tendsto β atTop (𝓝 0)) :
    UniformContinuous (interpolatedPath aStep X) := by
  obtain ⟨M₀, hM₀⟩ := ((isCompact_boxSet a b).image_of_continuousOn hh).isBounded.exists_norm_le
  let M_h : ℝ := max 0 M₀
  have hM_h_nn : 0 ≤ M_h := le_max_left 0 M₀
  have hM_h : ∀ y ∈ boxSet a b, ‖h y‖ ≤ M_h := fun y hy ↦
    (hM₀ (h y) ⟨y, hy, rfl⟩).trans (le_max_right 0 M₀)
  have hstep_zero := (boxSA_step_tendsto_zero hh ha_pos ha_zero hX hrec hξ hβ).2
  rw [Metric.uniformContinuous_iff]; intro ε hε
  let D : ℝ := √(d : ℝ) * (2 * M_h + 4) + 2; let η : ℝ := min 1 (ε / (2 * D))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  obtain ⟨T₀, _, hosc⟩ := boxSA_interpolatedPath_osc ha_pos ha_div ha_zero hX hrec hξ hβ
    hstep_zero hM_h_nn hM_h zero_lt_one hη
  obtain ⟨δ₂, hδ₂, hicc_bd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (continuous_interpolatedPath ha_pos ha_div X).continuousOn :
      UniformContinuousOn (interpolatedPath aStep X) (Set.Icc (-1) (T₀ + 1))) (ε / 2) (half_pos hε)
  refine ⟨min (1 / 2) (min η δ₂), lt_min (by norm_num) (lt_min hη hδ₂), fun t₁ t₂ hdist ↦ ?_⟩
  have hsymm : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → dist s₁ s₂ < min (1 / 2) (min η δ₂) →
      dist (interpolatedPath aStep X s₁) (interpolatedPath aStep X s₂) < ε := by
    intro s₁ s₂ hs₁₂ hsdist
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs₁₂), neg_sub] at hsdist
    have hs_half : s₂ - s₁ < 1 / 2 := hsdist.trans_le (min_le_left _ _)
    have hs_η : s₂ - s₁ < η := hsdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hs_δ₂ : s₂ - s₁ < δ₂ := hsdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rcases le_or_gt s₂ 0 with hs₂ | hs₂
    · rw [interpolatedPath_of_nonpos (hs₁₂.trans hs₂), interpolatedPath_of_nonpos hs₂, dist_self]
      exact hε
    · rcases le_or_gt s₁ T₀ with hs₁ | hs₁
      · have heq₁ : interpolatedPath aStep X s₁ = interpolatedPath aStep X (max s₁ 0) := by
          rcases le_or_gt s₁ 0 with h0 | h0
          · rw [interpolatedPath_of_nonpos h0, max_eq_right h0, interpolatedPath_zero]
          · rw [max_eq_left h0.le]
        have hu_dist : dist (max s₁ 0) (max s₂ 0) < δ₂ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (max_le_max hs₁₂ le_rfl)), neg_sub]
          rcases le_or_gt s₁ 0 with h0 | h0
          · rw [max_eq_right h0, max_eq_left hs₂.le, sub_zero]; linarith
          · rw [max_eq_left h0.le, max_eq_left hs₂.le]; exact hs_δ₂
        have hu₁_mem : max s₁ 0 ∈ Set.Icc (-1) (T₀ + 1) :=
          ⟨by linarith [le_max_right s₁ (0 : ℝ)], max_le (by linarith) (by linarith)⟩
        have hu₂_mem : max s₂ 0 ∈ Set.Icc (-1) (T₀ + 1) :=
          ⟨by linarith [le_max_right s₂ (0 : ℝ)], max_le (by linarith) (by linarith)⟩
        rw [heq₁, show interpolatedPath aStep X s₂ = interpolatedPath aStep X (max s₂ 0) by
          rw [max_eq_left hs₂.le]]
        exact (hicc_bd _ hu₁_mem _ hu₂_mem hu_dist).trans (half_lt_self hε)
      · have h1 := hosc s₁ hs₁.le (s₂ - s₁) ⟨sub_nonneg.mpr hs₁₂, by linarith⟩
        rw [add_sub_cancel] at h1
        have h2 : (s₂ - s₁ + min 1 η) * (M_h + min 1 η) + min 1 η ≤ η * (2 * M_h + 4) := by
          rw [min_eq_right (min_le_left _ _)]; have hη1 : η ≤ 1 := min_le_left _ _
          calc (s₂ - s₁ + η) * (M_h + η) + η ≤ (η + η) * (M_h + 1) + η := by gcongr
            _ ≤ η * (2 * M_h + 4) := by linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg d)
        have herr : η * D < ε :=
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity : 0 ≤ D)).trans_lt
            (by rw [show ε / (2 * D) * D = ε / 2 by field_simp [(by positivity : D ≠ 0)]]
                exact half_lt_self hε)
        rw [dist_comm, dist_eq_norm]; dsimp [D] at herr; linarith
  rcases le_total t₁ t₂ with hle | hle
  · exact hsymm t₁ t₂ hle hdist
  · rw [dist_comm] at hdist ⊢; exact hsymm t₂ t₁ hle hdist

private lemma exists_subseq_tendsto_uniform_boxSA {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContinuousOn h (boxSet a b))
    {aStep : ℕ → ℝ} (ha_pos : ∀ n, 0 < aStep n) (ha_div : ¬ Summable aStep)
    (ha_zero : Tendsto aStep atTop (𝓝 0))
    {X ξ β : ℕ → EuclideanSpace ℝ (Fin d)} (hX0 : X 0 ∈ boxSet a b)
    (hrec : ∀ n, X (n + 1) = boxProj a b (X n + aStep n • (h (X n) + ξ n + β n)))
    (hξ : IsKushnerClarkNoise aStep ξ) (hβ : Tendsto β atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop) :
    ∃ (φ : ℕ → ℕ) (z : ℝ → EuclideanSpace ℝ (Fin d)) (M_h : ℝ),
      0 ≤ M_h ∧ (∀ y ∈ boxSet a b, ‖h y‖ ≤ M_h) ∧
      StrictMono φ ∧ (∀ s : ℝ, z s ∈ boxSet a b) ∧ Continuous z ∧
      (∀ s : ℝ, Tendsto (fun k ↦ interpolatedPath aStep X (τ (φ k) + s)) atTop (𝓝 (z s))) ∧
      (∀ T > 0, Tendsto (fun k ↦ sSup ((fun s ↦
        ‖interpolatedPath aStep X (τ (φ k) + s) - z s‖) '' Set.Icc 0 T)) atTop (𝓝 0)) ∧
      (∀ s₁ ≥ 0, ∀ s₂ ≥ 0, ‖z s₂ - z s₁‖ ≤ (√(d : ℝ) * (M_h + 1)) * |s₂ - s₁|) := by
  obtain ⟨hX, h_path⟩ := boxSA_mem ha_pos ha_div hX0 hrec
  obtain ⟨M₀, hM₀⟩ := ((isCompact_boxSet a b).image_of_continuousOn hh).isBounded.exists_norm_le
  let M_h : ℝ := max 0 M₀
  have hM_h_nn : 0 ≤ M_h := le_max_left 0 M₀
  have hM_h : ∀ y ∈ boxSet a b, ‖h y‖ ≤ M_h := fun y hy ↦
    (hM₀ (h y) ⟨y, hy, rfl⟩).trans (le_max_right 0 M₀)
  have hunif := uniformContinuous_interpolatedPath_boxSA hh ha_pos ha_div ha_zero hX hrec hξ hβ
  have hK_comp : IsCompact (boxSet a b) := isCompact_boxSet a b
  have : CompactSpace (boxSet a b) := isCompact_iff_compactSpace.mp hK_comp
  obtain ⟨L, φ, hφ, hφ_lim⟩ := CompactSpace.tendsto_subseq
    (fun k : ℕ ↦ fun q : ℚ ↦ (⟨interpolatedPath aStep X (τ k + (q : ℝ)), h_path _⟩ : boxSet a b))
  have hconv : ∀ s : ℝ, ∃ y ∈ boxSet a b,
      Tendsto (fun k ↦ interpolatedPath aStep X (τ (φ k) + s)) atTop (𝓝 y) := fun s ↦ by
    refine cauchySeq_tendsto_of_isComplete hK_comp.isComplete (fun k ↦ h_path _)
      (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuous_iff.mp hunif (ε / 3) (by positivity)
    obtain ⟨q, hsq, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right s hδ)
    have hq_dist : ∀ k, dist (interpolatedPath aStep X (τ (φ k) + s))
        (interpolatedPath aStep X (τ (φ k) + (q : ℝ))) < ε / 3 := fun k ↦ hδ_unif (by
      rw [Real.dist_eq, show (τ (φ k) + s) - (τ (φ k) + (q : ℝ)) = s - (q : ℝ) by ring,
        abs_sub_comm, abs_of_pos (sub_pos.mpr hsq)]; linarith)
    have hq_cauchy : CauchySeq (fun k ↦ interpolatedPath aStep X (τ (φ k) + (q : ℝ))) :=
      (continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hφ_lim) q)).cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hq_cauchy (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    linarith [hq_dist m, hN m hm n hn, (dist_comm _ _).trans_lt (hq_dist n),
      dist_triangle4 (interpolatedPath aStep X (τ (φ m) + s))
        (interpolatedPath aStep X (τ (φ m) + (q : ℝ)))
        (interpolatedPath aStep X (τ (φ n) + (q : ℝ))) (interpolatedPath aStep X (τ (φ n) + s))]
  let z : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun s ↦ limUnder atTop (fun k ↦ interpolatedPath aStep X (τ (φ k) + s))
  have hz_lim : ∀ s : ℝ, Tendsto (fun k ↦ interpolatedPath aStep X (τ (φ k) + s)) atTop (𝓝 (z s)) :=
    fun s ↦ by obtain ⟨_, _, hy⟩ := hconv s; simpa only [z, hy.limUnder_eq] using hy
  have hz_box : ∀ s : ℝ, z s ∈ boxSet a b := fun s ↦
    hK_comp.isClosed.mem_of_tendsto (hz_lim s) (Eventually.of_forall fun k ↦ h_path _)
  have hz_cont : Continuous z := Metric.continuous_iff.mpr fun s₀ ε hε ↦ by
    obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuous_iff.mp hunif (ε / 2) (half_pos hε)
    exact ⟨δ, hδ, fun s hs ↦ (le_of_tendsto_of_tendsto' ((hz_lim s).dist (hz_lim s₀))
      tendsto_const_nhds fun k ↦ (hδ_unif (by simpa [Real.dist_eq] using hs)).le).trans_lt
      (half_lt_self hε)⟩
  have hz_unif : ∀ T > 0, Tendsto (fun k ↦ sSup ((fun s ↦
      ‖interpolatedPath aStep X (τ (φ k) + s) - z s‖) '' Set.Icc 0 T)) atTop (𝓝 0) := by
    intro T hT; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuous_iff.mp hunif (ε / 6) (by positivity)
    obtain ⟨pts, _, hcover⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).elim_nhds_subcover
      (fun s : ℝ ↦ Metric.ball s δ) (fun s _ ↦ Metric.ball_mem_nhds s hδ)
    have h_ev : ∀ᶠ k in atTop, ∀ p ∈ pts,
        dist (interpolatedPath aStep X (τ (φ k) + p)) (z p) < ε / 6 :=
      (eventually_all_finset pts).mpr fun p _ ↦
        eventually_atTop.mpr (Metric.tendsto_atTop.mp (hz_lim p) (ε / 6) (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev
    refine ⟨N, fun k hk ↦ ?_⟩
    let S_k : Set ℝ := (fun s ↦ ‖interpolatedPath aStep X (τ (φ k) + s) - z s‖) '' Set.Icc 0 T
    have hS_bdd : BddAbove S_k := (isCompact_Icc.image_of_continuousOn
      (((continuous_interpolatedPath ha_pos ha_div X).comp
        (continuous_const.add continuous_id)).sub hz_cont).norm.continuousOn).bddAbove
    have hsup_nn : 0 ≤ sSup S_k :=
      le_csSup_of_le hS_bdd ⟨(0 : ℝ), ⟨le_rfl, hT.le⟩, rfl⟩ (norm_nonneg _)
    have hsup_le : sSup S_k ≤ ε / 2 := csSup_le ⟨_, ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩⟩ fun _ hy ↦ by
      obtain ⟨s, hs, rfl⟩ := hy
      obtain ⟨p, hp, hsp⟩ := mem_iUnion₂.mp (hcover hs); rw [Metric.mem_ball] at hsp
      have h1 := hδ_unif (by simpa [Real.dist_eq] using hsp : dist (τ (φ k) + s) (τ (φ k) + p) < δ)
      have h3 : dist (z p) (z s) ≤ ε / 6 :=
        le_of_tendsto_of_tendsto' ((hz_lim p).dist (hz_lim s)) tendsto_const_nhds
          fun _ ↦ (hδ_unif (by rw [dist_comm]; simpa [Real.dist_eq] using hsp)).le
      dsimp only; rw [← dist_eq_norm]
      linarith [hN k hk p hp, dist_triangle4 (interpolatedPath aStep X (τ (φ k) + s))
        (interpolatedPath aStep X (τ (φ k) + p)) (z p) (z s)]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]; exact hsup_le.trans_lt (half_lt_self hε)
  have hstep_zero := (boxSA_step_tendsto_zero hh ha_pos ha_zero hX hrec hξ hβ).2
  have hz_lip : ∀ s₁ ≥ 0, ∀ s₂ ≥ 0, ‖z s₂ - z s₁‖ ≤ (√(d : ℝ) * (M_h + 1)) * |s₂ - s₁| := by
    have h_ordered : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ →
        ‖z s₂ - z s₁‖ ≤ (√(d : ℝ) * (M_h + 1)) * (s₂ - s₁) := fun s₁ s₂ hs₁ hs₁₂ ↦
      le_of_forall_pos_lt_add fun ε hε ↦ by
        let D : ℝ := √(d : ℝ) * (M_h + 2) + 4; let η : ℝ := min 1 (ε / (2 * D))
        have hη : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
        obtain ⟨T₀, _, hosc⟩ := boxSA_interpolatedPath_osc ha_pos ha_div ha_zero hX hrec hξ hβ
          hstep_zero hM_h_nn hM_h (by linarith : 0 < (s₂ - s₁) + 1) hη
        obtain ⟨N_k, hN_k⟩ := eventually_atTop.mp
          ((hτ.comp hφ.tendsto_atTop).eventually_ge_atTop T₀)
        obtain ⟨N_z₁, hN_z₁⟩ := Metric.tendsto_atTop.mp (hz_lim s₁) η hη
        obtain ⟨N_z₂, hN_z₂⟩ := Metric.tendsto_atTop.mp (hz_lim s₂) η hη
        let k := max N_k (max N_z₁ N_z₂)
        have hτk : T₀ ≤ τ (φ k) := hN_k k (le_max_left _ _)
        have h1 := hosc (τ (φ k) + s₁) (by linarith) (s₂ - s₁) ⟨sub_nonneg.mpr hs₁₂, by linarith⟩
        rw [show τ (φ k) + s₁ + (s₂ - s₁) = τ (φ k) + s₂ by ring, ← dist_eq_norm] at h1
        have hk_z₁ := hN_z₁ k ((le_max_left _ _).trans (le_max_right _ _))
        have hk_z₂ := hN_z₂ k ((le_max_right _ _).trans (le_max_right _ _))
        have htri : ‖z s₂ - z s₁‖ ≤
            dist (interpolatedPath aStep X (τ (φ k) + s₂))
              (interpolatedPath aStep X (τ (φ k) + s₁)) + 2 * η := by
          rw [← dist_eq_norm]
          linarith [dist_triangle4 (z s₂) (interpolatedPath aStep X (τ (φ k) + s₂))
            (interpolatedPath aStep X (τ (φ k) + s₁)) (z s₁),
            dist_comm (interpolatedPath aStep X (τ (φ k) + s₂)) (z s₂)]
        have h2 : (s₂ - s₁ + min 1 η) * (M_h + min 1 η) + min 1 η ≤
            (M_h + 1) * (s₂ - s₁) + η * (M_h + 2) := by
          rw [min_eq_right (min_le_left _ _)]; have hη1 : η ≤ 1 := min_le_left _ _
          have hdiff := sub_nonneg.mpr hs₁₂
          calc (s₂ - s₁ + η) * (M_h + η) + η ≤ (s₂ - s₁ + η) * (M_h + 1) + η := by gcongr
            _ = (M_h + 1) * (s₂ - s₁) + η * (M_h + 2) := by ring
        have h3 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg d)
        have herr : η * D < ε :=
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity : 0 ≤ D)).trans_lt
            (by rw [show ε / (2 * D) * D = ε / 2 by field_simp [(by positivity : D ≠ 0)]]
                exact half_lt_self hε)
        dsimp [D] at herr; linarith
    intro s₁ hs₁ s₂ hs₂
    rcases le_total s₁ s₂ with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact h_ordered s₁ s₂ hs₁ hle
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h_ordered s₂ s₁ hs₂ hle
  exact ⟨φ, z, M_h, hM_h_nn, hM_h, hφ, hz_box, hz_cont, hz_lim, hz_unif, hz_lip⟩

private lemma tendsto_riemannSum_stepClock {d : ℕ} {a b : Fin d → ℝ}
    {aStep : ℕ → ℝ} (ha_pos : ∀ n, 0 < aStep n) (ha_div : ¬ Summable aStep)
    (ha_zero : Tendsto aStep atTop (𝓝 0))
    {X : ℕ → EuclideanSpace ℝ (Fin d)} (hX : ∀ n, X n ∈ boxSet a b)
    (hstep_zero : Tendsto (fun k ↦ ‖X (k + 1) - X k‖) atTop (𝓝 0))
    {τ : ℕ → ℝ} {φ : ℕ → ℕ} (hτφ : Tendsto (fun k ↦ τ (φ k)) atTop atTop)
    {z : ℝ → EuclideanSpace ℝ (Fin d)} (hz_box : ∀ s : ℝ, z s ∈ boxSet a b) (hz_cont : Continuous z)
    (hz_unif : ∀ T > 0, Tendsto (fun k ↦ sSup ((fun s ↦
      ‖interpolatedPath aStep X (τ (φ k) + s) - z s‖) '' Set.Icc 0 T)) atTop (𝓝 0))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (boxSet a b))
    {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) :
    Tendsto (fun k ↦ ∑ j ∈ Finset.Ico
        (stepClockIndex aStep (τ (φ k) + t)) (stepClockIndex aStep (τ (φ k) + t + δ)),
        aStep j * f (X j))
      atTop (𝓝 (∫ s in t..(t + δ), f (z s))) := by
  have hunif_f := (isCompact_boxSet a b).uniformContinuousOn_of_continuous hf
  obtain ⟨M₀, hM₀⟩ := ((isCompact_boxSet a b).image_of_continuousOn hf).isBounded.exists_norm_le
  let M_f : ℝ := max 0 M₀
  have hMf_nn : 0 ≤ M_f := le_max_left 0 M₀
  have hMf : ∀ y ∈ boxSet a b, |f y| ≤ M_f := fun y hy ↦
    (Real.norm_eq_abs (f y) ▸ hM₀ (f y) ⟨y, hy, rfl⟩).trans (le_max_right 0 M₀)
  have hfz_cont : Continuous (fun s ↦ f (z s)) := continuous_iff_continuousAt.mpr fun s ↦
    (hf.continuousWithinAt (hz_box s)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hz_cont.continuousAt (Eventually.of_forall hz_box))
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨η, hη, hη_unif⟩ :=
    Metric.uniformContinuousOn_iff.mp hunif_f (ε / (3 * (δ + 2))) (by positivity)
  obtain ⟨N_s, hN_s⟩ := Metric.tendsto_atTop.mp hstep_zero (η / 2) (half_pos hη)
  obtain ⟨N_u, hN_u⟩ :=
    Metric.tendsto_atTop.mp (hz_unif (t + δ) (by positivity)) (η / 2) (half_pos hη)
  obtain ⟨N_a, hN_a⟩ := eventually_atTop.mp
    (ha_zero.eventually (gt_mem_nhds (by positivity : 0 < min (min 1 t) (ε / (6 * (M_f + 1))))))
  obtain ⟨N_k, hN_k⟩ := eventually_atTop.mp
    (hτφ.eventually_ge_atTop (max 1 (stepClock aStep (max N_s N_a + 1))))
  refine ⟨max N_u N_k, fun k hk ↦ ?_⟩
  have hτk_ge := hN_k k ((le_max_right _ _).trans hk)
  have hu₁_pos : 0 < τ (φ k) + t := by
    linarith [le_max_left (1 : ℝ) (stepClock aStep (max N_s N_a + 1)), hτk_ge]
  have hspec₁ := stepClockIndex_spec ha_pos ha_div hu₁_pos
  have hspec₂ := stepClockIndex_spec ha_pos ha_div (by linarith : 0 < τ (φ k) + t + δ)
  let m : ℕ := stepClockIndex aStep (τ (φ k) + t)
  let n : ℕ := stepClockIndex aStep (τ (φ k) + t + δ)
  have hm_ge : max N_s N_a ≤ m := le_stepClockIndex_of_stepClock_le ha_pos ha_div hu₁_pos
    (by linarith [le_max_right (1 : ℝ) (stepClock aStep (max N_s N_a + 1)), hτk_ge])
  have hmn : m ≤ n := stepClockIndex_mono_of_pos ha_pos ha_div hu₁_pos (by linarith)
  have ha_m_lt := hN_a m ((le_max_right _ _).trans hm_ge)
  have ha_n_lt := hN_a n ((le_max_right _ _).trans (hm_ge.trans hmn))
  have hsup_lt : sSup ((fun s ↦ ‖interpolatedPath aStep X (τ (φ k) + s) - z s‖) ''
      Set.Icc 0 (t + δ)) < η / 2 := by
    have h1 := hN_u k ((le_max_left _ _).trans hk)
    rw [Real.dist_eq, sub_zero, abs_lt] at h1; exact h1.2
  have h_cell : ∀ j ∈ Finset.Ico m n,
      |aStep j * f (X j) - ∫ u in (stepClock aStep j)..(stepClock aStep (j + 1)),
        f (z (u - τ (φ k)))| ≤ (ε / (3 * (δ + 2))) * aStep j := fun j hj ↦ by
    obtain ⟨hmj, hjn⟩ := Finset.mem_Ico.mp hj
    have hclk_j : stepClock aStep j ≤ stepClock aStep (j + 1) := by
      rw [stepClock_succ]; linarith [ha_pos j]
    have hconst : aStep j * f (X j) =
        ∫ _u in (stepClock aStep j)..(stepClock aStep (j + 1)), f (X j) := by
      rw [intervalIntegral.integral_const, stepClock_succ, add_sub_cancel_left, smul_eq_mul]
    have hint_sub : (∫ _u in (stepClock aStep j)..(stepClock aStep (j + 1)), f (X j)) -
        (∫ u in (stepClock aStep j)..(stepClock aStep (j + 1)), f (z (u - τ (φ k)))) =
        ∫ u in (stepClock aStep j)..(stepClock aStep (j + 1)), (f (X j) - f (z (u - τ (φ k)))) :=
      (intervalIntegral.integral_sub intervalIntegrable_const
        ((hfz_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable
          (stepClock aStep j) (stepClock aStep (j + 1)))).symm
    rw [hconst, hint_sub]
    have hle : ‖∫ u in (stepClock aStep j)..(stepClock aStep (j + 1)),
        (f (X j) - f (z (u - τ (φ k))))‖ ≤
        (ε / (3 * (δ + 2))) * |(stepClock aStep (j + 1)) - (stepClock aStep j)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
    · simpa only [Real.norm_eq_abs, stepClock_succ, add_sub_cancel_left,
        abs_of_pos (ha_pos j), mul_comm] using hle
    · rw [Set.uIoc_of_le hclk_j] at hu
      have hu_Icc : u ∈ Set.Icc (stepClock aStep j) (stepClock aStep (j + 1)) := ⟨hu.1.le, hu.2⟩
      have hu_ge_m := (stepClock_mono (fun l ↦ (ha_pos l).le) hmj).trans hu_Icc.1
      have hu_le_n := hu_Icc.2.trans (stepClock_mono (fun l ↦ (ha_pos l).le) hjn)
      have hs_mem : u - τ (φ k) ∈ Set.Icc 0 (t + δ) := ⟨by
        have := hspec₁.2; rw [stepClock_succ] at this
        have ha_m_t : aStep m ≤ t := (ha_m_lt.le.trans (min_le_left _ _)).trans (min_le_right _ _)
        linarith, by linarith [hspec₂.1]⟩
      have hXj_path : ‖X j - interpolatedPath aStep X u‖ ≤ η / 2 := by
        have h1 := norm_interpolatedPath_sub_le ha_pos X hu_Icc
        have h2 := hN_s j ((le_max_left _ _).trans (hm_ge.trans hmj))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h2
        rw [norm_sub_rev]; exact h1.trans h2.le
      have hpath_z : ‖interpolatedPath aStep X u - z (u - τ (φ k))‖ < η / 2 := by
        rw [show interpolatedPath aStep X u =
          interpolatedPath aStep X (τ (φ k) + (u - τ (φ k))) by ring_nf]
        have hS_bdd : BddAbove ((fun s ↦ ‖interpolatedPath aStep X (τ (φ k) + s) - z s‖) ''
            Set.Icc 0 (t + δ)) :=
          (isCompact_Icc.image_of_continuousOn
            (((continuous_interpolatedPath ha_pos ha_div X).comp
              (continuous_const.add continuous_id)).sub hz_cont).norm.continuousOn).bddAbove
        exact (le_csSup hS_bdd ⟨u - τ (φ k), hs_mem, rfl⟩).trans_lt hsup_lt
      have hdist_Xz : dist (X j) (z (u - τ (φ k))) < η := by
        have h1 : dist (X j) (interpolatedPath aStep X u) ≤ η / 2 := by
          rw [dist_eq_norm]; exact hXj_path
        have h2 : dist (interpolatedPath aStep X u) (z (u - τ (φ k))) < η / 2 := by
          rw [dist_eq_norm]; exact hpath_z
        linarith [dist_triangle (X j) (interpolatedPath aStep X u) (z (u - τ (φ k)))]
      exact (Real.norm_eq_abs _ ▸ Real.dist_eq (f (X j)) _ ▸
        hη_unif (X j) (hX j) (z (u - τ (φ k))) (hz_box _) hdist_Xz).le
  have hsum_int : ∑ j ∈ Finset.Ico m n, ∫ u in (stepClock aStep j)..(stepClock aStep (j + 1)),
      f (z (u - τ (φ k))) = ∫ u in (stepClock aStep m)..(stepClock aStep n), f (z (u - τ (φ k))) :=
    intervalIntegral.sum_integral_adjacent_intervals_Ico hmn fun j _ ↦
      (hfz_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable
        (stepClock aStep j) (stepClock aStep (j + 1))
  have hpart1 : |∑ j ∈ Finset.Ico m n, aStep j * f (X j) -
      ∫ u in (stepClock aStep m)..(stepClock aStep n), f (z (u - τ (φ k)))| ≤ ε / 3 := by
    rw [← hsum_int, ← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.Ico m n, (aStep j * f (X j) -
            ∫ u in (stepClock aStep j)..(stepClock aStep (j + 1)), f (z (u - τ (φ k))))|
        ≤ ∑ j ∈ Finset.Ico m n, |aStep j * f (X j) -
            ∫ u in (stepClock aStep j)..(stepClock aStep (j + 1)), f (z (u - τ (φ k)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Ico m n, (ε / (3 * (δ + 2))) * aStep j := Finset.sum_le_sum h_cell
      _ = (ε / (3 * (δ + 2))) * (stepClock aStep n - stepClock aStep m) := by
          rw [← Finset.mul_sum, stepClock_sub_of_le hmn]
      _ ≤ (ε / (3 * (δ + 2))) * (δ + 2) := by
          have := hspec₁.2; rw [stepClock_succ] at this
          have ha_m_1 : aStep m ≤ 1 := (ha_m_lt.le.trans (min_le_left _ _)).trans (min_le_left _ _)
          have hclk_bd : stepClock aStep n - stepClock aStep m ≤ δ + 2 := by linarith [hspec₂.1]
          gcongr
      _ = ε / 3 := by field_simp [(by positivity : (0 : ℝ) < δ + 2).ne']
  have hpart2 : |(∫ u in (stepClock aStep m)..(stepClock aStep n), f (z (u - τ (φ k)))) -
      ∫ s in t..(t + δ), f (z s)| < ε / 3 := by
    let G : ℝ → ℝ := fun u ↦ f (z (u - τ (φ k)))
    have hG_int : ∀ a₁ b₁ : ℝ, IntervalIntegrable G volume a₁ b₁ := fun a₁ b₁ ↦
      (hfz_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable a₁ b₁
    have hshift : ∫ u in (τ (φ k) + t)..(τ (φ k) + t + δ), G u = ∫ s in t..(t + δ), f (z s) := by
      have hcomp := intervalIntegral.integral_comp_sub_right
        (fun s ↦ f (z s)) (τ (φ k)) (a := τ (φ k) + t) (b := τ (φ k) + t + δ)
      dsimp only [G]; convert hcomp using 2 <;> ring
    have h1' : ∫ u in (stepClock aStep m)..(τ (φ k) + t + δ), G u =
        (∫ u in (stepClock aStep m)..(τ (φ k) + t), G u) + ∫ s in t..(t + δ), f (z s) := by
      rw [← hshift]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hG_int (stepClock aStep m) (τ (φ k) + t))
        (hG_int (τ (φ k) + t) (τ (φ k) + t + δ))).symm
    have h2 : ∫ u in (stepClock aStep m)..(τ (φ k) + t + δ), G u =
        (∫ u in (stepClock aStep m)..(stepClock aStep n), G u) +
          ∫ u in (stepClock aStep n)..(τ (φ k) + t + δ), G u :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hG_int (stepClock aStep m) (stepClock aStep n))
        (hG_int (stepClock aStep n) (τ (φ k) + t + δ))).symm
    have heq_int : (∫ u in (stepClock aStep m)..(stepClock aStep n), G u) -
        ∫ s in t..(t + δ), f (z s) =
        (∫ u in (stepClock aStep m)..(τ (φ k) + t), G u) -
          ∫ u in (stepClock aStep n)..(τ (φ k) + t + δ), G u := by
      linarith [h1', h2]
    have hbd_tail : ∀ j u, stepClock aStep j ≤ u → u < stepClock aStep (j + 1) →
        aStep j < min (min 1 t) (ε / (6 * (M_f + 1))) →
        |∫ v in (stepClock aStep j)..u, G v| < ε / 6 := by
      intro j u hj1 hj2 hj_lt
      have hle : ‖∫ v in (stepClock aStep j)..u, G v‖ ≤ M_f * |u - stepClock aStep j| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun v _ ↦
          Real.norm_eq_abs _ ▸ hMf _ (hz_box _)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hj1)] at hle
      rw [stepClock_succ] at hj2
      have hstep_bd : M_f * (u - stepClock aStep j) ≤ M_f * aStep j :=
        mul_le_mul_of_nonneg_left (by linarith) hMf_nn
      have ha_eps : M_f * aStep j < ε / 6 :=
        (mul_le_mul_of_nonneg_right (by linarith : M_f ≤ M_f + 1) (ha_pos j).le).trans_lt
          ((mul_lt_mul_of_pos_left (hj_lt.trans_le (min_le_right _ _)) (by positivity)).trans_eq
            (by field_simp [(by positivity : (0 : ℝ) < M_f + 1).ne']))
      linarith
    have htri := abs_sub_le (∫ u in (stepClock aStep m)..(τ (φ k) + t), G u) (0 : ℝ)
      (∫ u in (stepClock aStep n)..(τ (φ k) + t + δ), G u)
    rw [sub_zero, zero_sub, abs_neg] at htri
    have hA := hbd_tail m (τ (φ k) + t) hspec₁.1 hspec₁.2 ha_m_lt
    have hB := hbd_tail n (τ (φ k) + t + δ) hspec₂.1 hspec₂.2 ha_n_lt
    change |(∫ u in (stepClock aStep m)..(stepClock aStep n), G u) -
      ∫ s in t..(t + δ), f (z s)| < ε / 3
    rw [heq_int]; linarith
  have htri_main := abs_sub_le (∑ j ∈ Finset.Ico m n, aStep j * f (X j))
    (∫ u in (stepClock aStep m)..(stepClock aStep n), f (z (u - τ (φ k))))
    (∫ s in t..(t + δ), f (z s))
  rw [Real.dist_eq]
  change |(∑ j ∈ Finset.Ico m n, aStep j * f (X j)) - ∫ s in t..(t + δ), f (z s)| < ε
  linarith

private lemma tendsto_inv_mul_integral_nhdsGT_zero_of_continuous {f : ℝ → ℝ}
    (hf : Continuous f) (t : ℝ) :
    Tendsto (fun δ : ℝ ↦ δ⁻¹ * ∫ s in t..(t + δ), f s) (𝓝[>] 0) (𝓝 (f t)) := by
  have hderiv : HasDerivAt (fun x ↦ ∫ s in t..x, f s) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable t t)
      (hf.stronglyMeasurableAtFilter (μ := volume) (𝓝 t)) hf.continuousAt
  have hadd : Tendsto (fun δ : ℝ ↦ t + δ) (𝓝[>] 0) (𝓝[≠] t) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using
        (tendsto_const_nhds.add (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).mono_left
          nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ by simp [hδ.ne']⟩
  refine Tendsto.congr' (f₁ := fun δ : ℝ ↦ slope (fun x ↦ ∫ s in t..x, f s) t (t + δ))
    (f₂ := fun δ : ℝ ↦ δ⁻¹ * ∫ s in t..(t + δ), f s)
    (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ ?_)
    ((hasDerivAt_iff_tendsto_slope.mp hderiv).comp hadd)
  simp only [slope_def_field, add_sub_cancel_left, intervalIntegral.integral_same, sub_zero]
  field_simp [hδ.ne']

private lemma boxSA_coord_step_approx {d : ℕ}
    {aStep : ℕ → ℝ} (ha_pos : ∀ n, 0 < aStep n) (ha_div : ¬ Summable aStep)
    {X : ℕ → EuclideanSpace ℝ (Fin d)}
    {τ : ℕ → ℝ} {φ : ℕ → ℕ} (hτφ : Tendsto (fun k ↦ τ (φ k)) atTop atTop)
    {z : ℝ → EuclideanSpace ℝ (Fin d)} (hz_cont : Continuous z)
    (hz_unif : ∀ T > 0, Tendsto (fun k ↦ sSup ((fun s ↦
      ‖interpolatedPath aStep X (τ (φ k) + s) - z s‖) '' Set.Icc 0 T)) atTop (𝓝 0))
    (i : Fin d) {t η δ : ℝ} (ht : 0 < t) (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ k in atTop,
      let m := stepClockIndex aStep (τ (φ k) + t)
      let n := stepClockIndex aStep (τ (φ k) + t + δ)
      m ≤ n ∧ ∀ j ∈ Finset.Ico m n,
        ∃ s_j ∈ Set.Icc t (t + δ), |X (j + 1) i - z s_j i| < η := by
  obtain ⟨N_u, hN_u⟩ := Metric.tendsto_atTop.mp (hz_unif (t + δ) (by positivity)) η hη
  obtain ⟨N_k, hN_k⟩ := eventually_atTop.mp (hτφ.eventually_ge_atTop 1)
  refine eventually_atTop.mpr ⟨max N_u N_k, fun k hk ↦ ?_⟩
  have hu₁_pos : 0 < τ (φ k) + t := by linarith [hN_k k ((le_max_right _ _).trans hk)]
  have hspec₁ := stepClockIndex_spec ha_pos ha_div hu₁_pos
  have hspec₂ := stepClockIndex_spec ha_pos ha_div (by linarith : 0 < τ (φ k) + t + δ)
  let m := stepClockIndex aStep (τ (φ k) + t)
  let n := stepClockIndex aStep (τ (φ k) + t + δ)
  refine ⟨stepClockIndex_mono_of_pos ha_pos ha_div hu₁_pos (by linarith), fun j hj ↦ ?_⟩
  obtain ⟨hmj, hjn⟩ := Finset.mem_Ico.mp hj
  let s_j : ℝ := stepClock aStep (j + 1) - τ (φ k)
  have hs_mem : s_j ∈ Set.Icc t (t + δ) := ⟨by
    have h1 := hspec₁.2
    have h2 := stepClock_mono (fun l ↦ (ha_pos l).le) (Nat.succ_le_succ hmj); linarith, by
    have h3 := stepClock_mono (fun l ↦ (ha_pos l).le) hjn; linarith [hspec₂.1]⟩
  have hsup_lt : sSup ((fun s ↦ ‖interpolatedPath aStep X (τ (φ k) + s) - z s‖) ''
      Set.Icc 0 (t + δ)) < η := by
    have h1 := hN_u k ((le_max_left _ _).trans hk)
    rw [Real.dist_eq, sub_zero, abs_lt] at h1; exact h1.2
  have hS_bdd : BddAbove ((fun s ↦ ‖interpolatedPath aStep X (τ (φ k) + s) - z s‖) ''
      Set.Icc 0 (t + δ)) :=
    (isCompact_Icc.image_of_continuousOn
      (((continuous_interpolatedPath ha_pos ha_div X).comp
        (continuous_const.add continuous_id)).sub hz_cont).norm.continuousOn).bddAbove
  have hcomp : |X (j + 1) i - z s_j i| ≤
      ‖interpolatedPath aStep X (τ (φ k) + s_j) - z s_j‖ := by
    have heq_path : interpolatedPath aStep X (τ (φ k) + s_j) = X (j + 1) := by
      rw [show τ (φ k) + s_j = stepClock aStep (j + 1) by dsimp [s_j]; ring,
        interpolatedPath_stepClock ha_pos]
    simpa [heq_path, PiLp.sub_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (interpolatedPath aStep X (τ (φ k) + s_j) - z s_j) i
  exact ⟨s_j, hs_mem, hcomp.trans_lt
    ((le_csSup hS_bdd ⟨s_j, ⟨by linarith [hs_mem.1], hs_mem.2⟩, rfl⟩).trans_lt hsup_lt)⟩

private lemma tendsto_noiseSum_stepClock {d : ℕ}
    {aStep : ℕ → ℝ} (ha_pos : ∀ n, 0 < aStep n) (ha_div : ¬ Summable aStep)
    (ha_zero : Tendsto aStep atTop (𝓝 0))
    {ξ β : ℕ → EuclideanSpace ℝ (Fin d)} (hξ : IsKushnerClarkNoise aStep ξ)
    (hβ : Tendsto β atTop (𝓝 0))
    {τ : ℕ → ℝ} {φ : ℕ → ℕ} (hτφ : Tendsto (fun k ↦ τ (φ k)) atTop atTop)
    (i : Fin d) {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) :
    Tendsto (fun k ↦ ∑ j ∈ Finset.Ico
        (stepClockIndex aStep (τ (φ k) + t)) (stepClockIndex aStep (τ (φ k) + t + δ)),
        aStep j * (ξ j i + β j i))
      atTop (𝓝 0) := by
  rw [isKushnerClarkNoise_iff] at hξ
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hβ (ε / (4 * (δ + 2))) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hξ (δ + 2) (by positivity) (ε / 2) (half_pos hε)
  obtain ⟨N_a, hN_a⟩ := eventually_atTop.mp
    (ha_zero.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)))
  obtain ⟨N_k, hN_k⟩ := eventually_atTop.mp
    (hτφ.eventually_ge_atTop (max 1 (stepClock aStep (max N₁ (max N₂ N_a) + 1))))
  refine ⟨N_k, fun k hk ↦ ?_⟩
  have hu₁_pos : 0 < τ (φ k) + t := by
    linarith [hN_k k hk, le_max_left (1 : ℝ) (stepClock aStep (max N₁ (max N₂ N_a) + 1))]
  have hspec₁ := stepClockIndex_spec ha_pos ha_div hu₁_pos
  have hspec₂ := stepClockIndex_spec ha_pos ha_div (by linarith : 0 < τ (φ k) + t + δ)
  let m := stepClockIndex aStep (τ (φ k) + t)
  let n := stepClockIndex aStep (τ (φ k) + t + δ)
  have hm_ge : max N₁ (max N₂ N_a) ≤ m := le_stepClockIndex_of_stepClock_le ha_pos ha_div hu₁_pos
    (by linarith [le_max_right (1 : ℝ) (stepClock aStep (max N₁ (max N₂ N_a) + 1)), hN_k k hk])
  have hmn : m ≤ n := stepClockIndex_mono_of_pos ha_pos ha_div hu₁_pos (by linarith)
  have ha_m_le : aStep m ≤ 1 :=
    (hN_a m ((le_max_right _ _).trans ((le_max_right _ _).trans hm_ge))).le
  have hwin : stepClock aStep n ≤ stepClock aStep m + (δ + 2) := by
    have := hspec₁.2; rw [stepClock_succ] at this; linarith [hspec₂.1]
  have hξ_lt : |∑ j ∈ Finset.Ico m n, aStep j * ξ j i| < ε / 2 := by
    rw [show ∑ j ∈ Finset.Ico m n, aStep j * ξ j i = (∑ j ∈ Finset.Ico m n, aStep j • ξ j) i by
      simp [Finset.sum_apply]]
    have h1 := PiLp.norm_apply_le (∑ j ∈ Finset.Ico m n, aStep j • ξ j) i
    rw [Real.norm_eq_abs] at h1
    exact h1.trans_lt (hN₂ m ((le_max_left _ _).trans ((le_max_right _ _).trans hm_ge)) n hmn hwin)
  have hβ_le : |∑ j ∈ Finset.Ico m n, aStep j * β j i| ≤ ε / 4 := by
    calc |∑ j ∈ Finset.Ico m n, aStep j * β j i|
        ≤ ∑ j ∈ Finset.Ico m n, |aStep j * β j i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Ico m n, aStep j * (ε / (4 * (δ + 2))) := Finset.sum_le_sum fun j hj ↦ by
          rw [abs_mul, abs_of_nonneg (ha_pos j).le]
          refine mul_le_mul_of_nonneg_left ?_ (ha_pos j).le
          have h1 := PiLp.norm_apply_le (β j) i
          rw [Real.norm_eq_abs] at h1
          exact h1.trans (by simpa [dist_zero_right] using
            (hN₁ j ((le_max_left _ _).trans (hm_ge.trans (Finset.mem_Ico.mp hj).1))).le)
      _ = (stepClock aStep n - stepClock aStep m) * (ε / (4 * (δ + 2))) := by
          rw [← Finset.sum_mul, stepClock_sub_of_le hmn]
      _ ≤ (δ + 2) * (ε / (4 * (δ + 2))) := by gcongr; linarith
      _ = ε / 4 := by field_simp [(by positivity : (0 : ℝ) < δ + 2).ne']
  rw [Real.dist_eq, sub_zero, show ∑ j ∈ Finset.Ico m n, aStep j * (ξ j i + β j i) =
    (∑ j ∈ Finset.Ico m n, aStep j * ξ j i) + (∑ j ∈ Finset.Ico m n, aStep j * β j i) from by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  linarith [abs_add_le (∑ j ∈ Finset.Ico m n, aStep j * ξ j i)
    (∑ j ∈ Finset.Ico m n, aStep j * β j i)]

private lemma tendsto_iter_stepClockIndex {d : ℕ}
    {aStep : ℕ → ℝ} (ha_pos : ∀ n, 0 < aStep n) (ha_div : ¬ Summable aStep)
    {X : ℕ → EuclideanSpace ℝ (Fin d)}
    (hstep_zero : Tendsto (fun k ↦ ‖X (k + 1) - X k‖) atTop (𝓝 0))
    {τ : ℕ → ℝ} {φ : ℕ → ℕ} (hτφ : Tendsto (fun k ↦ τ (φ k)) atTop atTop)
    {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz_lim : ∀ s : ℝ, Tendsto (fun k ↦ interpolatedPath aStep X (τ (φ k) + s)) atTop (𝓝 (z s)))
    (i : Fin d) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun k ↦ X (stepClockIndex aStep (τ (φ k) + s)) i) atTop (𝓝 (z s i)) := by
  refine (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).continuousAt.tendsto.comp ?_
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N_s, hN_s⟩ := Metric.tendsto_atTop.mp hstep_zero (ε / 2) (half_pos hε)
  obtain ⟨N_z, hN_z⟩ := Metric.tendsto_atTop.mp (hz_lim s) (ε / 2) (half_pos hε)
  obtain ⟨N_k, hN_k⟩ := eventually_atTop.mp
    (hτφ.eventually_ge_atTop (max 1 (stepClock aStep (N_s + 1))))
  refine ⟨max N_z N_k, fun k hk ↦ ?_⟩
  have hτk := hN_k k ((le_max_right _ _).trans hk)
  have hu_pos : 0 < τ (φ k) + s := by linarith [le_max_left (1 : ℝ) (stepClock aStep (N_s + 1))]
  have hspec := stepClockIndex_spec ha_pos ha_div hu_pos
  let j := stepClockIndex aStep (τ (φ k) + s)
  have hj_ge : N_s ≤ j := le_stepClockIndex_of_stepClock_le ha_pos ha_div hu_pos
    (by linarith [le_max_right (1 : ℝ) (stepClock aStep (N_s + 1))])
  have h1 := norm_interpolatedPath_sub_le ha_pos X ⟨hspec.1, hspec.2.le⟩
  rw [norm_sub_rev] at h1
  have h2 := hN_s j hj_ge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h2
  have h3 := hN_z k ((le_max_left _ _).trans hk)
  rw [← dist_eq_norm] at h1
  exact (dist_triangle (X j) (interpolatedPath aStep X (τ (φ k) + s)) (z s)).trans_lt
    (by linarith)

private lemma interpolatedPath_neg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (aStep : ℕ → ℝ) (X : ℕ → E) (t : ℝ) :
    interpolatedPath aStep (fun k ↦ -X k) t = -interpolatedPath aStep X t := by
  simpa only [neg_one_smul] using interpolatedPath_smul aStep (-1 : ℝ) X t

private lemma boxSA_deriv_le_of_lt_upper {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContinuousOn h (boxSet a b))
    {aStep : ℕ → ℝ} (ha_pos : ∀ n, 0 < aStep n) (ha_div : ¬ Summable aStep)
    (ha_zero : Tendsto aStep atTop (𝓝 0))
    {X ξ β : ℕ → EuclideanSpace ℝ (Fin d)} (hX : ∀ n, X n ∈ boxSet a b)
    (hrec : ∀ n, X (n + 1) = boxProj a b (X n + aStep n • (h (X n) + ξ n + β n)))
    (hξ : IsKushnerClarkNoise aStep ξ) (hβ : Tendsto β atTop (𝓝 0))
    (hstep_zero : Tendsto (fun k ↦ ‖X (k + 1) - X k‖) atTop (𝓝 0))
    {τ : ℕ → ℝ} {φ : ℕ → ℕ} (hτφ : Tendsto (fun k ↦ τ (φ k)) atTop atTop)
    {z : ℝ → EuclideanSpace ℝ (Fin d)} (hz_box : ∀ s : ℝ, z s ∈ boxSet a b) (hz_cont : Continuous z)
    (hz_lim : ∀ s : ℝ, Tendsto (fun k ↦ interpolatedPath aStep X (τ (φ k) + s)) atTop (𝓝 (z s)))
    (hz_unif : ∀ T > 0, Tendsto (fun k ↦ sSup ((fun s ↦
      ‖interpolatedPath aStep X (τ (φ k) + s) - z s‖) '' Set.Icc 0 T)) atTop (𝓝 0))
    (i : Fin d) {t v η : ℝ} (ht : 0 < t) (hη : 0 < η) (hlt_b : z t i < b i - η)
    (hdt_i : HasDerivAt (fun s ↦ z s i) v t) : h (z t) i ≤ v := by
  have hsum_lim : ∀ δ > 0, Tendsto (fun k ↦ ∑ j ∈ Finset.Ico
      (stepClockIndex aStep (τ (φ k) + t)) (stepClockIndex aStep (τ (φ k) + t + δ)),
      (aStep j * h (X j) i + aStep j * (ξ j i + β j i)))
      atTop (𝓝 (∫ s in t..(t + δ), h (z s) i)) := fun δ hδ ↦ by
    simp_rw [Finset.sum_add_distrib]
    simpa using (tendsto_riemannSum_stepClock ha_pos ha_div ha_zero hX hstep_zero hτφ hz_box
      hz_cont hz_unif ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_continuousOn hh)
      ht hδ).add (tendsto_noiseSum_stepClock ha_pos ha_div ha_zero hξ hβ hτφ i ht hδ)
  have hdiff_lim : ∀ δ > 0, Tendsto (fun k ↦ X (stepClockIndex aStep (τ (φ k) + t + δ)) i -
      X (stepClockIndex aStep (τ (φ k) + t)) i) atTop (𝓝 (z (t + δ) i - z t i)) := fun δ hδ ↦ by
    simpa only [add_assoc] using
      (tendsto_iter_stepClockIndex ha_pos ha_div hstep_zero hτφ hz_lim i (by positivity)).sub
        (tendsto_iter_stepClockIndex ha_pos ha_div hstep_zero hτφ hz_lim i ht.le)
  have hint_le : ∀ {δ : ℝ}, 0 < δ → (∀ s ∈ Set.Icc t (t + δ), z s i < b i - η) →
      ∫ s in t..(t + δ), h (z s) i ≤ z (t + δ) i - z t i := fun {δ} hδ hz_lt ↦
    le_of_tendsto_of_tendsto (hsum_lim δ hδ) (hdiff_lim δ hδ) (by
      filter_upwards [boxSA_coord_step_approx ha_pos ha_div hτφ hz_cont hz_unif i ht hη hδ]
        with k ⟨hmn, happ⟩
      rw [← sum_Ico_succ_sub (x := fun j ↦ X j i) hmn]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      obtain ⟨s_j, hs_mem, hle_sup⟩ := happ j hj
      have hXj1_lt : X (j + 1) i < b i := by linarith [(abs_lt.mp hle_sup).2, hz_lt s_j hs_mem]
      have hab_i : a i ≤ b i :=
        (mem_boxSet_iff.mp (hz_box 0) i).1.trans (mem_boxSet_iff.mp (hz_box 0) i).2
      have hrec_j : X (j + 1) i =
          min (b i) (max (a i) (X j i + aStep j * h (X j) i + aStep j * (ξ j i + β j i))) := by
        simp only [hrec j, boxProj_apply_of_le hab_i, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring_nf
      rw [hrec_j] at hXj1_lt ⊢
      have hmax_lt :
          max (a i) (X j i + aStep j * h (X j) i + aStep j * (ξ j i + β j i)) < b i := by
        by_contra! hge; rw [min_eq_left hge] at hXj1_lt; exact lt_irrefl _ hXj1_lt
      rw [min_eq_right hmax_lt.le]
      linarith [le_max_right (a i) (X j i + aStep j * h (X j) i + aStep j * (ξ j i + β j i))])
  have hhz_cont_i : Continuous (fun s ↦ h (z s) i) := continuous_iff_continuousAt.mpr fun s ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_continuousOn hh).continuousWithinAt
      (hz_box s) |>.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ hz_cont.continuousAt (Eventually.of_forall hz_box))
  have hzi_cont : Continuous (fun s ↦ z s i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hz_cont
  have hadd : Tendsto (fun δ : ℝ ↦ t + δ) (𝓝[>] 0) (𝓝[≠] t) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_nhdsWithin_of_tendsto_nhds (by
        simpa using (tendsto_const_nhds.add tendsto_id : Tendsto (fun δ : ℝ ↦ t + δ) (𝓝 0) _)),
      eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ by simp [hδ.ne']⟩
  have hz_rslope : Tendsto (fun δ : ℝ ↦ δ⁻¹ * (z (t + δ) i - z t i)) (𝓝[>] 0) (𝓝 v) :=
    ((hasDerivAt_iff_tendsto_slope.mp hdt_i).comp hadd).congr'
      (eventually_nhdsWithin_of_forall fun δ _ ↦ by
        simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left]; ring)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp hzi_cont.continuousAt
    ((b i - η - z t i) / 2) (by linarith)
  refine le_of_tendsto_of_tendsto
    (tendsto_inv_mul_integral_nhdsGT_zero_of_continuous hhz_cont_i t) hz_rslope ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ ⟨hδ_pos, _⟩
  refine mul_le_mul_of_nonneg_left (hint_le hδ_pos fun s hs ↦ ?_) (inv_nonneg.mpr hδ_pos.le)
  have hbd := hball (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2])
  rw [Real.dist_eq] at hbd; linarith [(abs_lt.mp hbd).2]

private lemma boxProj_neg_neg {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i)
    (u : EuclideanSpace ℝ (Fin d)) :
    -boxProj a b u = boxProj (-b) (-a) (-u) := by
  ext j
  have hneg_hab : (-b) j ≤ (-a) j := neg_le_neg (hab j)
  rw [PiLp.neg_apply, boxProj_apply_of_le (hab j), boxProj_apply_of_le hneg_hab,
    PiLp.neg_apply, Pi.neg_apply, Pi.neg_apply]
  have hab_j := hab j
  rcases le_total (u j) (a j) with h1 | h1 <;> rcases le_total (u j) (b j) with h2 | h2
  · rw [max_eq_left h1, min_eq_right hab_j, max_eq_right (neg_le_neg h2),
      min_eq_left (neg_le_neg h1)]
  · have h_eq : a j = b j := le_antisymm hab_j (h2.trans h1)
    have h_u : u j = b j := le_antisymm (h_eq ▸ h1) h2
    simp [h_eq, h_u]
  · rw [max_eq_right h1, min_eq_right h2, max_eq_right (neg_le_neg h2),
      min_eq_right (neg_le_neg h1)]
  · rw [max_eq_right h1, min_eq_left h2, max_eq_left (neg_le_neg h2),
      min_eq_right (neg_le_neg hab_j)]

private lemma boxSA_deriv_le_of_gt_lower {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContinuousOn h (boxSet a b))
    {aStep : ℕ → ℝ} (ha_pos : ∀ n, 0 < aStep n) (ha_div : ¬ Summable aStep)
    (ha_zero : Tendsto aStep atTop (𝓝 0))
    {X ξ β : ℕ → EuclideanSpace ℝ (Fin d)} (hX : ∀ n, X n ∈ boxSet a b)
    (hrec : ∀ n, X (n + 1) = boxProj a b (X n + aStep n • (h (X n) + ξ n + β n)))
    (hξ : IsKushnerClarkNoise aStep ξ) (hβ : Tendsto β atTop (𝓝 0))
    (hstep_zero : Tendsto (fun k ↦ ‖X (k + 1) - X k‖) atTop (𝓝 0))
    {τ : ℕ → ℝ} {φ : ℕ → ℕ} (hτφ : Tendsto (fun k ↦ τ (φ k)) atTop atTop)
    {z : ℝ → EuclideanSpace ℝ (Fin d)} (hz_box : ∀ s : ℝ, z s ∈ boxSet a b)
    (hz_cont : Continuous z)
    (hz_lim : ∀ s : ℝ, Tendsto (fun k ↦ interpolatedPath aStep X (τ (φ k) + s)) atTop (𝓝 (z s)))
    (hz_unif : ∀ T > 0, Tendsto (fun k ↦ sSup ((fun s ↦
      ‖interpolatedPath aStep X (τ (φ k) + s) - z s‖) '' Set.Icc 0 T)) atTop (𝓝 0))
    (i : Fin d) {t v η : ℝ} (ht : 0 < t) (hη : 0 < η) (hgt_a : a i + η < z t i)
    (hdt_i : HasDerivAt (fun s ↦ z s i) v t) : v ≤ h (z t) i := by
  have hab : ∀ j, a j ≤ b j := nonempty_boxSet_iff.mp ⟨X 0, hX 0⟩
  have hneg_mem : ∀ {y : EuclideanSpace ℝ (Fin d)},
      y ∈ boxSet (-b) (-a) → -y ∈ boxSet a b := fun {y} hy ↦ by
    rw [mem_boxSet_iff] at hy ⊢
    intro j
    have hj := hy j
    simp only [Pi.neg_apply, PiLp.neg_apply] at hj ⊢
    exact ⟨by linarith, by linarith⟩
  have hmem_neg : ∀ {y : EuclideanSpace ℝ (Fin d)},
      y ∈ boxSet a b → -y ∈ boxSet (-b) (-a) := fun {y} hy ↦ by
    rw [mem_boxSet_iff] at hy ⊢
    intro j
    have hj := hy j
    simp only [Pi.neg_apply, PiLp.neg_apply] at hj ⊢
    exact ⟨by linarith, by linarith⟩
  have hh' : ContinuousOn (fun y ↦ -h (-y)) (boxSet (-b) (-a)) :=
    hh.neg.comp continuous_neg.continuousOn fun _ hy ↦ hneg_mem hy
  have hX' : ∀ n, -X n ∈ boxSet (-b) (-a) := fun n ↦ hmem_neg (hX n)
  have hrec' : ∀ n, -X (n + 1) =
      boxProj (-b) (-a) (-X n + aStep n • (-h (-(-X n)) + (-ξ n) + (-β n))) := fun n ↦ by
    rw [hrec n, boxProj_neg_neg hab]
    congr 1
    simp only [neg_neg, smul_add, smul_neg]
    abel
  have hξ' : IsKushnerClarkNoise aStep (fun n ↦ -ξ n) := by
    rw [isKushnerClarkNoise_iff] at hξ ⊢
    intro T hT ε hε
    obtain ⟨N, hN⟩ := hξ T hT ε hε
    refine ⟨N, fun n hn m hmn hw ↦ ?_⟩
    simpa only [smul_neg, Finset.sum_neg_distrib, norm_neg] using hN n hn m hmn hw
  have hβ' : Tendsto (fun n ↦ -β n) atTop (𝓝 0) := by simpa using hβ.neg
  have hstep' : Tendsto (fun k ↦ ‖(-X (k + 1)) - (-X k)‖) atTop (𝓝 0) := by
    simpa only [show ∀ k, -X (k + 1) - -X k = -(X (k + 1) - X k) from fun _ ↦ by abel,
      norm_neg] using hstep_zero
  have hz_box' : ∀ s : ℝ, -z s ∈ boxSet (-b) (-a) := fun s ↦ hmem_neg (hz_box s)
  have hz_lim' : ∀ s : ℝ,
      Tendsto (fun k ↦ interpolatedPath aStep (fun n ↦ -X n) (τ (φ k) + s)) atTop (𝓝 (-z s)) :=
    fun s ↦ by simpa only [interpolatedPath_neg] using (hz_lim s).neg
  have hz_unif' : ∀ T > 0, Tendsto (fun k ↦ sSup ((fun s ↦
      ‖interpolatedPath aStep (fun n ↦ -X n) (τ (φ k) + s) - (-z s)‖) ''
        Set.Icc 0 T)) atTop (𝓝 0) := fun T hT ↦ by
    simpa only [interpolatedPath_neg, show ∀ u v : EuclideanSpace ℝ (Fin d),
      -u - -v = -(u - v) from fun _ _ ↦ by abel, norm_neg] using hz_unif T hT
  have hlt_neg : (-z t) i < (-a) i - η := by
    rw [PiLp.neg_apply, Pi.neg_apply]; linarith
  have hdt_i' : HasDerivAt (fun s ↦ (-z s) i) (-v) t := by
    refine ((hdt_i.const_mul (-1 : ℝ)).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ ?_)
    simp [PiLp.neg_apply]
  have hres := boxSA_deriv_le_of_lt_upper hh' ha_pos ha_div ha_zero hX' hrec' hξ' hβ' hstep'
    hτφ hz_box' hz_cont.neg hz_lim' hz_unif' i ht hη hlt_neg hdt_i'
  simp only [neg_neg, PiLp.neg_apply, neg_le_neg_iff] at hres
  exact hres

private lemma hasDerivAt_boxSA_limit {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContinuousOn h (boxSet a b))
    {aStep : ℕ → ℝ} (ha_pos : ∀ n, 0 < aStep n) (ha_div : ¬ Summable aStep)
    (ha_zero : Tendsto aStep atTop (𝓝 0))
    {X ξ β : ℕ → EuclideanSpace ℝ (Fin d)} (hX : ∀ n, X n ∈ boxSet a b)
    (hrec : ∀ n, X (n + 1) = boxProj a b (X n + aStep n • (h (X n) + ξ n + β n)))
    (hξ : IsKushnerClarkNoise aStep ξ) (hβ : Tendsto β atTop (𝓝 0))
    (hstep_zero : Tendsto (fun k ↦ ‖X (k + 1) - X k‖) atTop (𝓝 0))
    {τ : ℕ → ℝ} {φ : ℕ → ℕ} (hτφ : Tendsto (fun k ↦ τ (φ k)) atTop atTop)
    {z : ℝ → EuclideanSpace ℝ (Fin d)} (hz_box : ∀ s : ℝ, z s ∈ boxSet a b) (hz_cont : Continuous z)
    (hz_lim : ∀ s : ℝ, Tendsto (fun k ↦ interpolatedPath aStep X (τ (φ k) + s)) atTop (𝓝 (z s)))
    (hz_unif : ∀ T > 0, Tendsto (fun k ↦ sSup ((fun s ↦
      ‖interpolatedPath aStep X (τ (φ k) + s) - z s‖) '' Set.Icc 0 T)) atTop (𝓝 0))
    {t : ℝ} (ht : 0 < t) (hdt : HasDerivAt z (deriv z t) t) :
    deriv z t = boxTangentProj a b (z t) (h (z t)) := by
  ext i
  have hdt_i : HasDerivAt (fun s ↦ z s i) ((deriv z t) i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hdt
  obtain ⟨hax, hxb⟩ := mem_boxSet_iff.mp (hz_box t) i
  have hadd : Tendsto (fun δ : ℝ ↦ t + δ) (𝓝[>] 0) (𝓝[≠] t) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_nhdsWithin_of_tendsto_nhds (by
        simpa using (tendsto_const_nhds.add tendsto_id : Tendsto (fun δ : ℝ ↦ t + δ) (𝓝 0) _)),
      eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ by simp [hδ.ne']⟩
  have hsub : Tendsto (fun δ : ℝ ↦ t - δ) (𝓝[>] 0) (𝓝[≠] t) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_nhdsWithin_of_tendsto_nhds (by
        simpa using (tendsto_const_nhds.sub tendsto_id : Tendsto (fun δ : ℝ ↦ t - δ) (𝓝 0) _)),
      eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ by simp [hδ.ne']⟩
  have hz_rslope : Tendsto (fun δ : ℝ ↦ δ⁻¹ * (z (t + δ) i - z t i))
      (𝓝[>] 0) (𝓝 ((deriv z t) i)) :=
    ((hasDerivAt_iff_tendsto_slope.mp hdt_i).comp hadd).congr'
      (eventually_nhdsWithin_of_forall fun δ _ ↦ by
        simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left]; ring)
  have hz_lslope : Tendsto (fun δ : ℝ ↦ (-δ)⁻¹ * (z (t - δ) i - z t i))
      (𝓝[>] 0) (𝓝 ((deriv z t) i)) :=
    ((hasDerivAt_iff_tendsto_slope.mp hdt_i).comp hsub).congr'
      (eventually_nhdsWithin_of_forall fun δ _ ↦ by
        simp only [Function.comp_apply, slope_def_field]; ring)
  have h_deriv_zero_of_side :
      ((∀ s ≥ 0, z t i ≤ z s i) ∨ (∀ s ≥ 0, z s i ≤ z t i)) → (deriv z t) i = 0 := by
    rintro (hge | hle)
    · exact le_antisymm
        (le_of_tendsto hz_lslope (by
          filter_upwards [Ioo_mem_nhdsGT ht] with δ ⟨hδ_pos, _⟩; rw [inv_neg]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr hδ_pos.le))
            (sub_nonneg.mpr (hge (t - δ) (by linarith)))))
        (ge_of_tendsto hz_rslope (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦
          mul_nonneg (inv_nonneg.mpr hδ.le) (sub_nonneg.mpr (hge (t + δ) (by linarith)))))
    · exact le_antisymm
        (le_of_tendsto hz_rslope (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦
          mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hδ.le)
            (sub_nonpos.mpr (hle (t + δ) (by linarith)))))
        (ge_of_tendsto hz_lslope (by
          filter_upwards [Ioo_mem_nhdsGT ht] with δ ⟨hδ_pos, _⟩; rw [inv_neg]
          exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr hδ_pos.le))
            (sub_nonpos.mpr (hle (t - δ) (by linarith)))))
  rcases eq_or_lt_of_le (hax.trans hxb) with hab_eq | hab_lt
  · have h0 := h_deriv_zero_of_side (Or.inl fun s _ ↦
      (le_antisymm hax (hab_eq ▸ hxb)) ▸ (mem_boxSet_iff.mp (hz_box s) i).1)
    simp [h0, boxTangentProj_apply, hab_eq]
  · rcases le_or_gt (z t i) (a i) with hxa | hxa
    · have hxi : z t i = a i := le_antisymm hxa hax
      have h0 := h_deriv_zero_of_side (Or.inl fun s _ ↦ hxi ▸ (mem_boxSet_iff.mp (hz_box s) i).1)
      have hhz : h (z t) i ≤ 0 := h0 ▸ boxSA_deriv_le_of_lt_upper hh ha_pos ha_div ha_zero hX hrec
        hξ hβ hstep_zero hτφ hz_box hz_cont hz_lim hz_unif i (η := (b i - a i) / 2)
        ht (by linarith) (by linarith) hdt_i
      simp [boxTangentProj_apply, hab_lt, hxa, h0, hhz]
    · rcases le_or_gt (b i) (z t i) with hbx | hbx
      · have hxi : z t i = b i := le_antisymm hxb hbx
        have h0 := h_deriv_zero_of_side (Or.inr fun s _ ↦ hxi ▸ (mem_boxSet_iff.mp (hz_box s) i).2)
        have hhz : 0 ≤ h (z t) i := h0 ▸ boxSA_deriv_le_of_gt_lower hh ha_pos ha_div ha_zero hX
          hrec hξ hβ hstep_zero hτφ hz_box hz_cont hz_lim hz_unif i (η := (b i - a i) / 2)
          ht (by linarith) (by linarith) hdt_i
        simp [boxTangentProj_apply, hab_lt, not_le.mpr hxa, hbx, h0, hhz]
      · let η : ℝ := min (z t i - a i) (b i - z t i) / 2
        have hη : 0 < η := half_pos (lt_min (sub_pos.mpr hxa) (sub_pos.mpr hbx))
        have h2η : 2 * η = min (z t i - a i) (b i - z t i) := by dsimp [η]; ring
        have hle1 := boxSA_deriv_le_of_lt_upper hh ha_pos ha_div ha_zero hX hrec hξ hβ
          hstep_zero hτφ hz_box hz_cont hz_lim hz_unif i (η := η) ht hη
          (by linarith [h2η, min_le_right (z t i - a i) (b i - z t i)]) hdt_i
        have hle2 := boxSA_deriv_le_of_gt_lower hh ha_pos ha_div ha_zero hX hrec hξ hβ
          hstep_zero hτφ hz_box hz_cont hz_lim hz_unif i (η := η) ht hη
          (by linarith [h2η, min_le_left (z t i - a i) (b i - z t i)]) hdt_i
        simp [boxTangentProj_apply, hab_lt, not_le.mpr hxa, not_le.mpr hbx, le_antisymm hle2 hle1]

/-- **Kushner–Clark subsequential Carathéodory ODE limit theorem**: for a continuous drift `h`
on `boxSet a b`, Kushner–Clark noise `ξ`, vanishing bias `β → 0`, and positive non-summable
vanishing step sizes `aStep`, any divergent time shift sequence `τ k → +∞` admits a subsequence
`τ (φ k)` along which `s ↦ interpolatedPath aStep X (τ (φ k) + s)` converges uniformly on every
compact interval `[0, T]` (`T > 0`) to a Carathéodory projected box solution
`IsProjectedBoxSol a b h z`. -/
theorem exists_subseq_tendsto_isProjectedBoxSol {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hh : ContinuousOn h (boxSet a b))
    {aStep : ℕ → ℝ} (ha_pos : ∀ n, 0 < aStep n) (ha_div : ¬ Summable aStep)
    (ha_zero : Tendsto aStep atTop (𝓝 0))
    {X ξ β : ℕ → EuclideanSpace ℝ (Fin d)}
    (hX0 : X 0 ∈ boxSet a b)
    (hrec : ∀ n, X (n + 1) = boxProj a b (X n + aStep n • (h (X n) + ξ n + β n)))
    (hξ : IsKushnerClarkNoise aStep ξ) (hβ : Tendsto β atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop) :
    ∃ (φ : ℕ → ℕ) (z : ℝ → EuclideanSpace ℝ (Fin d)),
      StrictMono φ ∧ IsProjectedBoxSol a b h z ∧
      ∀ T > 0, Tendsto (fun k ↦ sSup ((fun s ↦
        ‖interpolatedPath aStep X (τ (φ k) + s) - z s‖) '' Set.Icc 0 T)) atTop (𝓝 0) := by
  obtain ⟨hX, _⟩ := boxSA_mem ha_pos ha_div hX0 hrec
  have hstep_zero := (boxSA_step_tendsto_zero hh ha_pos ha_zero hX hrec hξ hβ).2
  obtain ⟨φ, z, M_h, hM_h_nn, _, hφ, hz_box, hz_cont, hz_lim, hz_unif, hz_lip⟩ :=
    exists_subseq_tendsto_uniform_boxSA hh ha_pos ha_div ha_zero hX0 hrec hξ hβ hτ
  have hτφ : Tendsto (fun k ↦ τ (φ k)) atTop atTop := hτ.comp hφ.tendsto_atTop
  have hsol : IsProjectedBoxSol a b h z := by
    rw [isProjectedBoxSol_iff]
    refine ⟨fun t _ ↦ hz_box t, hz_cont.continuousOn, fun t ht ↦ ?_⟩
    have hz_lipOn : LipschitzOnWith ⟨√(d : ℝ) * (M_h + 1), by positivity⟩ z (Set.Icc 0 t) :=
      LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ by
        rw [dist_eq_norm, Real.dist_eq]; exact hz_lip s₂ hs₂.1 s₁ hs₁.1
    obtain ⟨u, _, hu_rep, hu_ae⟩ := ODE.lipschitzOnWith_isAbsolutelyContinuousOn ht hz_lipOn
    have hae_eq : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)),
        u s = boxTangentProj a b (z s) (h (z s)) := by
      have hne0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
      filter_upwards [hu_ae, ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae hne0] with s hus hs_Icc hs0
      have hs_pos : 0 < s := lt_of_le_of_ne hs_Icc.1 (Ne.symm hs0)
      have hds : HasDerivAt z (deriv z s) s := hus.1.deriv ▸ hus.1
      rw [← hus.1.deriv]
      exact hasDerivAt_boxSA_limit hh ha_pos ha_div ha_zero hX hrec hξ hβ hstep_zero
        hτφ hz_box hz_cont hz_lim hz_unif hs_pos hds
    have hint_eq : ∫ s in (0 : ℝ)..t, u s =
        ∫ s in (0 : ℝ)..t, boxTangentProj a b (z s) (h (z s)) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [← ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le ht]
      exact ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hae_eq
    rw [← hint_eq]; exact hu_rep t ⟨ht, le_rfl⟩
  exact ⟨φ, z, hφ, hsol, hz_unif⟩

end SkorokhodAndSubseq

/-! ### 2. Kushner–Clark Asymptotic Pseudotrajectory Tracking and Attractor Convergence -/

section KushnerClarkPseudotrajectoryAndAttractor

/-- **Benaïm–Kushner–Clark asymptotic pseudotrajectory theorem for box-projected stochastic
approximation**: for an `L`-Lipschitz drift `h` on `boxSet a b`, positive non-summable vanishing
step sizes `aStep`, Kushner–Clark noise `ξ`, and vanishing bias `β → 0`, the piecewise-linear
interpolation `interpolatedPath aStep X` of
`X (n + 1) = boxProj a b (X n + aStep n • (h (X n) + ξ n + β n))` starting in `boxSet a b` is
an asymptotic pseudotrajectory of `projectedBoxFlow a b h`. -/
theorem isAsymptoticPseudotrajectory_projectedBoxSA {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ≥0} (hh_lip : LipschitzOnWith L h (boxSet a b))
    {aStep : ℕ → ℝ} (ha_pos : ∀ n, 0 < aStep n) (ha_div : ¬ Summable aStep)
    (ha_zero : Tendsto aStep atTop (𝓝 0))
    {X ξ β : ℕ → EuclideanSpace ℝ (Fin d)} (hX0 : X 0 ∈ boxSet a b)
    (hrec : ∀ n, X (n + 1) = boxProj a b (X n + aStep n • (h (X n) + ξ n + β n)))
    (hξ : IsKushnerClarkNoise aStep ξ) (hβ : Tendsto β atTop (𝓝 0)) :
    IsAsymptoticPseudotrajectory (projectedBoxFlow a b h) (interpolatedPath aStep X) := by
  by_contra hnot
  rw [isAsymptoticPseudotrajectory_iff] at hnot
  push Not at hnot
  obtain ⟨T, hT, ε, hε, hbad⟩ := hnot
  choose τ hτ using fun k : ℕ ↦ hbad (k : ℝ)
  choose σ hσ using fun k : ℕ ↦ (hτ k).2
  have hτ_top : Tendsto τ atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (hτ k).1) tendsto_natCast_atTop_atTop
  obtain ⟨φ, z, _, hz_sol, hz_unif⟩ := exists_subseq_tendsto_isProjectedBoxSol
    hh_lip.continuousOn ha_pos ha_div ha_zero hX0 hrec hξ hβ hτ_top
  obtain ⟨sStar, hsStar_mem, ψ, hψ_mono, hσ_lim⟩ :=
    isCompact_Icc.tendsto_subseq fun k ↦ (hσ (φ k)).1
  obtain ⟨_, hpath_mem⟩ := boxSA_mem ha_pos ha_div hX0 hrec
  obtain ⟨hz_box, hz_cont, _⟩ := isProjectedBoxSol_iff.mp hz_sol
  have hS_bdd : ∀ k : ℕ, BddAbove ((fun s ↦
      ‖interpolatedPath aStep X (τ (φ k) + s) - z s‖) '' Set.Icc 0 T) := fun k ↦
    (isCompact_Icc.image_of_continuousOn
      ((((continuous_interpolatedPath ha_pos ha_div X).comp
        (continuous_const.add continuous_id)).continuousOn).sub
        (hz_cont.mono Set.Icc_subset_Ici_self)).norm).bddAbove
  have hsup_sub : Tendsto (fun k ↦ sSup ((fun s ↦
      ‖interpolatedPath aStep X (τ (φ (ψ k)) + s) - z s‖) '' Set.Icc 0 T)) atTop (𝓝 0) :=
    (hz_unif T hT).comp hψ_mono.tendsto_atTop
  have hx_lim : Tendsto (fun k ↦ interpolatedPath aStep X (τ (φ (ψ k))))
      atTop (𝓝 (z 0)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsup_sub
    simpa only [add_zero] using
      le_csSup (hS_bdd (ψ k)) ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩
  have hxs_diff : Tendsto (fun k ↦
      interpolatedPath aStep X (τ (φ (ψ k)) + σ (φ (ψ k))) - z (σ (φ (ψ k))))
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ le_csSup (hS_bdd (ψ k)) ⟨σ (φ (ψ k)), (hσ (φ (ψ k))).1, rfl⟩)
        hsup_sub
  have hz_s_lim : Tendsto (fun k ↦ z (σ (φ (ψ k)))) atTop (𝓝 (z sStar)) :=
    (hz_cont.continuousWithinAt hsStar_mem.1).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hσ_lim
        (Eventually.of_forall fun k ↦ (hσ (φ (ψ k))).1.1))
  have hxs_lim : Tendsto (fun k ↦ interpolatedPath aStep X (τ (φ (ψ k)) + σ (φ (ψ k))))
      atTop (𝓝 (z sStar)) := by
    simpa only [sub_add_cancel, zero_add] using hxs_diff.add hz_s_lim
  have hflow_lim : Tendsto (fun k ↦
      projectedBoxFlow a b h (σ (φ (ψ k))) (interpolatedPath aStep X (τ (φ (ψ k)))))
      atTop (𝓝 (projectedBoxFlow a b h sStar (z 0))) := by
    have hcont_at : ContinuousWithinAt (Function.uncurry (projectedBoxFlow a b h))
        (Set.Ici 0 ×ˢ boxSet a b) (sStar, z 0) :=
      (continuousOn_uncurry_projectedBoxFlow hh_lip).continuousWithinAt
        ⟨hsStar_mem.1, hz_box 0 le_rfl⟩
    exact hcont_at.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hσ_lim.prodMk_nhds hx_lim,
        Eventually.of_forall fun k ↦ ⟨Set.mem_Ici.mpr (hσ (φ (ψ k))).1.1, hpath_mem _⟩⟩)
  have hdist_lim : Tendsto (fun k ↦ dist
      (interpolatedPath aStep X (τ (φ (ψ k)) + σ (φ (ψ k))))
      (projectedBoxFlow a b h (σ (φ (ψ k))) (interpolatedPath aStep X (τ (φ (ψ k))))))
      atTop (𝓝 (dist (z sStar) (projectedBoxFlow a b h sStar (z 0)))) :=
    hxs_lim.dist hflow_lim
  rw [eq_projectedBoxFlow_of_isProjectedBoxSol hh_lip hz_sol hsStar_mem.1, dist_self] at hdist_lim
  linarith [ge_of_tendsto hdist_lim (Eventually.of_forall fun k ↦ (hσ (φ (ψ k))).2)]

/-- A set `A ⊆ boxSet a b` is **globally asymptotically stable** on `boxSet a b` for the
projected box semiflow `projectedBoxFlow a b h` if `A` is compact, `A ⊆ boxSet a b`, some open
`δ`-thickening `Metric.thickening δ A` (`δ > 0`) is uniformly attracted by `A`, and the entire
box `boxSet a b` lies in `Dynamics.Semigroup.basinOfAttraction (projectedBoxFlow a b h) A`. -/
def IsGloballyAsymptoticallyStableBoxSet {d : ℕ} (a b : Fin d → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCompact A ∧ A ⊆ boxSet a b ∧
    (∃ δ > 0, PaperLib.Dynamics.Semigroup.UniformlyAttracts (projectedBoxFlow a b h) A
      (Metric.thickening δ A)) ∧
    boxSet a b ⊆ Dynamics.Semigroup.basinOfAttraction (projectedBoxFlow a b h) A

/-- Definitional equality for `ProbabilityTheory.IsGloballyAsymptoticallyStableBoxSet`. -/
lemma isGloballyAsymptoticallyStableBoxSet_def {d : ℕ} (a b : Fin d → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsGloballyAsymptoticallyStableBoxSet a b h A =
      (IsCompact A ∧ A ⊆ boxSet a b ∧
        (∃ δ > 0, PaperLib.Dynamics.Semigroup.UniformlyAttracts (projectedBoxFlow a b h) A
          (Metric.thickening δ A)) ∧
        boxSet a b ⊆ Dynamics.Semigroup.basinOfAttraction (projectedBoxFlow a b h) A) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsGloballyAsymptoticallyStableBoxSet`. -/
@[simp, grind =]
lemma isGloballyAsymptoticallyStableBoxSet_iff {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {A : Set (EuclideanSpace ℝ (Fin d))} :
    IsGloballyAsymptoticallyStableBoxSet a b h A ↔
      IsCompact A ∧ A ⊆ boxSet a b ∧
        (∃ δ > 0, PaperLib.Dynamics.Semigroup.UniformlyAttracts (projectedBoxFlow a b h) A
          (Metric.thickening δ A)) ∧
        boxSet a b ⊆ Dynamics.Semigroup.basinOfAttraction (projectedBoxFlow a b h) A := by
  rfl

/-- **Kushner–Clark theorem (deterministic formulation)**: under the hypotheses of
`isAsymptoticPseudotrajectory_projectedBoxSA`, if `A` is globally asymptotically stable on
`boxSet a b` for `projectedBoxFlow a b h`, then `A` is nonempty, both the continuous-time
interpolation `interpolatedPath aStep X` and the discrete iterates `X` converge to `A` in
`Metric.infDist`, and `aptOmegaLimit (interpolatedPath aStep X) ⊆ A`. -/
theorem tendsto_infDist_of_projectedBoxSA_attractor {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ≥0} (hh_lip : LipschitzOnWith L h (boxSet a b))
    {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsGloballyAsymptoticallyStableBoxSet a b h A)
    {aStep : ℕ → ℝ} (ha_pos : ∀ n, 0 < aStep n) (ha_div : ¬ Summable aStep)
    (ha_zero : Tendsto aStep atTop (𝓝 0))
    {X ξ β : ℕ → EuclideanSpace ℝ (Fin d)} (hX0 : X 0 ∈ boxSet a b)
    (hrec : ∀ n, X (n + 1) = boxProj a b (X n + aStep n • (h (X n) + ξ n + β n)))
    (hξ : IsKushnerClarkNoise aStep ξ) (hβ : Tendsto β atTop (𝓝 0)) :
    A.Nonempty ∧
      Tendsto (fun t ↦ Metric.infDist (interpolatedPath aStep X t) A) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ Metric.infDist (X n) A) atTop (𝓝 0) ∧
      aptOmegaLimit (interpolatedPath aStep X) ⊆ A := by
  have hab : ∀ i, a i ≤ b i := nonempty_boxSet_iff.mp ⟨X 0, hX0⟩
  obtain ⟨hA_comp, -, ⟨δ, hδ, hU_attr⟩, hKB⟩ :=
    isGloballyAsymptoticallyStableBoxSet_iff.mp hA
  have hS := isContinuousSemigroup_projectedBoxFlow hab hh_lip
  have hAPT := isAsymptoticPseudotrajectory_projectedBoxSA hh_lip ha_pos ha_div ha_zero
    hX0 hrec hξ hβ
  have hτ_top : Tendsto (stepClock aStep) atTop atTop :=
    (tendsto_stepClock_atTop_iff_not_summable fun n ↦ (ha_pos n).le).mpr ha_div
  obtain ⟨-, hpath_mem⟩ := boxSA_mem ha_pos ha_div hX0 hrec
  obtain ⟨hA_ne, htend_path, homega⟩ := hAPT.tendsto_infDist_of_isCompact_subset_basin hS
    hA_comp.isClosed hδ hU_attr (isCompact_boxSet a b) hKB hτ_top fun k ↦ hpath_mem _
  have htend_iter : Tendsto (fun n ↦ Metric.infDist (X n) A) atTop (𝓝 0) :=
    (htend_path.comp hτ_top).congr fun n ↦ by
      rw [Function.comp_apply, interpolatedPath_stepClock ha_pos]
  exact ⟨hA_ne, htend_path, htend_iter, homega⟩

/-- **Kushner–Clark theorem (almost-sure formulation)**: on a measure space `(Ω, μ)`, if the
box-projected stochastic approximation hypotheses hold `μ`-almost surely, then `μ`-almost surely
the discrete iterates satisfy `Metric.infDist (X n ω) A → 0` and
`aptOmegaLimit (interpolatedPath aStep (fun n ↦ X n ω)) ⊆ A`. -/
theorem ae_tendsto_infDist_of_projectedBoxSA_attractor {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ≥0} (hh_lip : LipschitzOnWith L h (boxSet a b))
    {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsGloballyAsymptoticallyStableBoxSet a b h A)
    {aStep : ℕ → ℝ} (ha_pos : ∀ n, 0 < aStep n) (ha_div : ¬ Summable aStep)
    (ha_zero : Tendsto aStep atTop (𝓝 0))
    {X ξ β : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ∈ boxSet a b)
    (hrec : ∀ᵐ ω ∂μ, ∀ n,
      X (n + 1) ω = boxProj a b (X n ω + aStep n • (h (X n ω) + ξ n ω + β n ω)))
    (hξ : ∀ᵐ ω ∂μ, IsKushnerClarkNoise aStep (fun n ↦ ξ n ω))
    (hβ : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ β n ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Metric.infDist (X n ω) A) atTop (𝓝 0) ∧
      aptOmegaLimit (interpolatedPath aStep (fun n ↦ X n ω)) ⊆ A := by
  filter_upwards [hX0, hrec, hξ, hβ] with ω hX0_ω hrec_ω hξ_ω hβ_ω
  obtain ⟨-, -, htend_iter, homega⟩ := tendsto_infDist_of_projectedBoxSA_attractor
    (X := fun n ↦ X n ω) (ξ := fun n ↦ ξ n ω) (β := fun n ↦ β n ω)
    hh_lip hA ha_pos ha_div ha_zero hX0_ω hrec_ω hξ_ω hβ_ω
  exact ⟨htend_iter, homega⟩

end KushnerClarkPseudotrajectoryAndAttractor

end

end ProbabilityTheory
