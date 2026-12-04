module

public import PaperLib.Analysis.DyadicTurbulence.Basic
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Analysis.DyadicTurbulence.TailEnergy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Filonov's Sub-Self-Similar Leray–Hopf Uniqueness Theorem

This module proves Filonov's uniqueness theorem (Filonov 2017, *Trans. Amer. Math. Soc.* 369,
8663–8684, Theorem 1.2) under standard Lean axioms for unforced Leray–Hopf solutions of the
viscous dyadic shell system in the supercritical regime $\beta > 2$ under the sub-self-similar
initial decay condition $a_{n+1} = o(\lambda^{(2 - \beta)(n + 1)})$ as $n \to \infty$, together
with its supercritical power-decay corollary $|a_{n+1}| \le C \lambda^{-\sigma(n + 1)}$
($\sigma > \beta - 2$).

## Main declarations

* `DyadicModel.filonov_lerayHopf_unique`
* `DyadicModel.filonov_lerayHopf_unique_of_power_decay`
-/

namespace DyadicModel

open MeasureTheory Set Filter Topology

/-! ### Dyadic-weighted difference identity, Grönwall lemma, and Filonov's uniqueness theorem -/

private noncomputable def diffRhs (lam beta : ℝ) (v w : ℕ → ℝ → ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  -lam ^ (2 * ((n + 1 : ℕ) : ℝ)) * w (n + 1) τ +
    2 * lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * v n τ * w n τ -
    lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * (v (n + 1) τ * w (n + 2) τ + v (n + 2) τ * w (n + 1) τ)

private lemma weighted_diff_mode_identity {lam beta T : ℝ} {a : ℕ → ℝ} {u₁ u₂ : ℕ → ℝ → ℝ}
    (hT : 0 ≤ T)
    (hu₁ : IsDyadicSolution lam beta T a (fun _ _ ↦ 0) u₁)
    (hu₂ : IsDyadicSolution lam beta T a (fun _ _ ↦ 0) u₂)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let v : ℕ → ℝ → ℝ := fun k s ↦ (u₁ k s + u₂ k s) / 2
    let w : ℕ → ℝ → ℝ := fun k s ↦ u₁ k s - u₂ k s
    (1 / 2 : ℝ) ^ (n + 1) * w (n + 1) t ^ 2 +
      2 * (1 / 2 : ℝ) ^ (n + 1) *
        (∫ τ in (0 : ℝ)..t,
          (lam ^ (2 * ((n + 1 : ℕ) : ℝ)) + lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * v (n + 2) τ) *
            w (n + 1) τ ^ 2) =
      2 * (1 / 2 : ℝ) ^ n * lam ^ (beta * ((n + 1 : ℕ) : ℝ)) *
        (∫ τ in (0 : ℝ)..t, v n τ * w n τ * w (n + 1) τ) -
      2 * (1 / 2 : ℝ) ^ (n + 1) * lam ^ (beta * ((n + 2 : ℕ) : ℝ)) *
        (∫ τ in (0 : ℝ)..t, v (n + 1) τ * w (n + 1) τ * w (n + 2) τ) := by
  intro v w
  have hrhs1_i : IntervalIntegrable (dyadicRhs lam beta (fun _ _ ↦ 0) u₁ n) volume 0 T :=
    (hu₁.continuousOn_dyadicRhs_zero n).intervalIntegrable_of_Icc hT
  have hrhs2_i : IntervalIntegrable (dyadicRhs lam beta (fun _ _ ↦ 0) u₂ n) volume 0 T :=
    (hu₂.continuousOn_dyadicRhs_zero n).intervalIntegrable_of_Icc hT
  have hdiff_eq : (fun τ ↦ dyadicRhs lam beta (fun _ _ ↦ 0) u₁ n τ -
      dyadicRhs lam beta (fun _ _ ↦ 0) u₂ n τ) = diffRhs lam beta v w n := by
    ext τ; rw [dyadicRhs_def, dyadicRhs_def]; dsimp only [diffRhs, v, w]; ring
  have hdiff_i : IntervalIntegrable (diffRhs lam beta v w n) volume 0 T := by
    rw [← hdiff_eq]; exact hrhs1_i.sub hrhs2_i
  have hw0 : w (n + 1) 0 = 0 := by
    dsimp only [w]; rw [hu₁.2.2.1 n, hu₂.2.2.1 n, sub_self]
  have hw_prim : ∀ s ∈ Icc 0 T, w (n + 1) s = w (n + 1) 0 + ∫ τ in (0 : ℝ)..s,
      diffRhs lam beta v w n τ := by
    intro s hs
    have hsub : uIcc 0 s ⊆ uIcc 0 T := uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT])
    have hi1 := hrhs1_i.mono_set hsub
    have hi2 := hrhs2_i.mono_set hsub
    rw [hw0, zero_add, ← hdiff_eq, intervalIntegral.integral_sub hi1 hi2]
    dsimp only [w]
    linarith [hu₁.2.2.2 n s hs, hu₂.2.2.2 n s hs]
  have hsq := sq_sub_sq_eq_two_mul_integral hT hdiff_i hw_prim ht
  rw [hw0, zero_pow two_ne_zero, sub_zero] at hsq
  have hvc : ∀ k : ℕ, ContinuousOn (v k) (Icc 0 t) := fun k ↦
    (((hu₁.continuousOn k).add (hu₂.continuousOn k)).div_const 2).mono (Icc_subset_Icc_right ht.2)
  have hwc : ∀ k : ℕ, ContinuousOn (w k) (Icc 0 t) := fun k ↦
    ((hu₁.continuousOn k).sub (hu₂.continuousOn k)).mono (Icc_subset_Icc_right ht.2)
  let t_damp : ℝ → ℝ := fun τ ↦
    (lam ^ (2 * ((n + 1 : ℕ) : ℝ)) + lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * v (n + 2) τ) *
      w (n + 1) τ ^ 2
  let t_prev : ℝ → ℝ := fun τ ↦ v n τ * w n τ * w (n + 1) τ
  let t_next : ℝ → ℝ := fun τ ↦ v (n + 1) τ * w (n + 1) τ * w (n + 2) τ
  have hdamp_i : IntervalIntegrable t_damp volume 0 t :=
    ((continuousOn_const.add (continuousOn_const.mul (hvc (n + 2)))).mul
      ((hwc (n + 1)).pow 2)).intervalIntegrable_of_Icc ht.1
  have hprev_i : IntervalIntegrable t_prev volume 0 t :=
    (((hvc n).mul (hwc n)).mul (hwc (n + 1))).intervalIntegrable_of_Icc ht.1
  have hnext_i : IntervalIntegrable t_next volume 0 t :=
    (((hvc (n + 1)).mul (hwc (n + 1))).mul (hwc (n + 2))).intervalIntegrable_of_Icc ht.1
  let c1 : ℝ := 2 * lam ^ (beta * ((n + 1 : ℕ) : ℝ))
  let c2 : ℝ := lam ^ (beta * ((n + 2 : ℕ) : ℝ))
  have hdamp_neg_i : IntervalIntegrable (fun τ ↦ -t_damp τ) volume 0 t := hdamp_i.neg
  have hexpand : (fun τ ↦ w (n + 1) τ * diffRhs lam beta v w n τ) =
      fun τ ↦ (-t_damp τ + c1 * t_prev τ) - c2 * t_next τ := by
    ext τ; dsimp only [diffRhs, t_damp, t_prev, t_next, c1, c2]; ring
  rw [hexpand,
    intervalIntegral.integral_sub (hdamp_neg_i.add (hprev_i.const_mul c1))
      (hnext_i.const_mul c2),
    intervalIntegral.integral_add hdamp_neg_i (hprev_i.const_mul c1),
    intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul c1 t_prev,
    intervalIntegral.integral_const_mul c2 t_next] at hsq
  have hpow_succ : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) := pow_succ _ n
  dsimp only [t_damp, t_prev, t_next, c1, c2] at hsq
  rw [hsq, hpow_succ]
  ring

private lemma weighted_diff_partial_sum {lam beta T : ℝ} {a : ℕ → ℝ} {u₁ u₂ : ℕ → ℝ → ℝ}
    (hT : 0 ≤ T)
    (hu₁ : IsDyadicSolution lam beta T a (fun _ _ ↦ 0) u₁)
    (hu₂ : IsDyadicSolution lam beta T a (fun _ _ ↦ 0) u₂)
    {t : ℝ} (ht : t ∈ Icc 0 T) (M : ℕ) :
    let v : ℕ → ℝ → ℝ := fun k s ↦ (u₁ k s + u₂ k s) / 2
    let w : ℕ → ℝ → ℝ := fun k s ↦ u₁ k s - u₂ k s
    (∑ n ∈ Finset.range M, (1 / 2 : ℝ) ^ (n + 1) * w (n + 1) t ^ 2) +
      (∑ n ∈ Finset.range M, 2 * (1 / 2 : ℝ) ^ (n + 1) *
        ∫ τ in (0 : ℝ)..t,
          (lam ^ (2 * ((n + 1 : ℕ) : ℝ)) + lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * v (n + 2) τ) *
            w (n + 1) τ ^ 2) =
      -(2 * (1 / 2 : ℝ) ^ M * lam ^ (beta * ((M + 1 : ℕ) : ℝ)) *
        ∫ τ in (0 : ℝ)..t, v M τ * w M τ * w (M + 1) τ) := by
  intro v w
  induction M with
  | zero =>
    have h0 : ∫ τ in (0 : ℝ)..t, v 0 τ * w 0 τ * w 1 τ = 0 := by
      refine (intervalIntegral.integral_congr (fun τ hτ ↦ ?_)).trans
        intervalIntegral.integral_zero
      rw [uIcc_of_le ht.1] at hτ
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1, le_trans hτ.2 ht.2⟩
      dsimp only [v, w]
      simp [hu₁.1 τ hτT, hu₂.1 τ hτT]
    simp [h0]
  | succ M ih =>
    have hstep := weighted_diff_mode_identity hT hu₁ hu₂ M ht
    dsimp only at hstep
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hm2 : (M + 1 + 1 : ℕ) = M + 2 := rfl
    rw [hm2]
    linarith

private lemma three_mul_le_sum_cubes {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3 * (x * y * z) ≤ x ^ 3 + y ^ 3 + z ^ 3 := by
  have hid : x ^ 3 + y ^ 3 + z ^ 3 - 3 * (x * y * z) =
      (1 / 2 : ℝ) * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by ring
  have hnn : 0 ≤ (1 / 2 : ℝ) * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith))
      (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  linarith

private lemma add_cube_le_four_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  have hid : 4 * (a ^ 3 + b ^ 3) - (a + b) ^ 3 = 3 * (a + b) * (a - b) ^ 2 := by ring
  have hnn : 0 ≤ 3 * (a + b) * (a - b) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
  linarith

private lemma diff_triple_pointwise_bound {lam beta : ℝ} (hlam : 1 < lam) (hbeta : 2 < beta)
    {u₁ u₂ : ℕ → ℝ → ℝ} (m : ℕ) (τ : ℝ) :
    let v : ℕ → ℝ → ℝ := fun k s ↦ (u₁ k s + u₂ k s) / 2
    let w : ℕ → ℝ → ℝ := fun k s ↦ u₁ k s - u₂ k s
    lam ^ (beta * ((m + 2 : ℕ) : ℝ)) * |v (m + 1) τ * w (m + 1) τ * w (m + 2) τ| ≤
      (8 / 3 : ℝ) * lam ^ (beta * ((m + 2 : ℕ) : ℝ)) *
          (|u₁ (m + 1) τ| ^ 3 + |u₂ (m + 1) τ| ^ 3) +
        (4 / 3 : ℝ) * lam ^ (beta * ((m + 3 : ℕ) : ℝ)) *
          (|u₁ (m + 2) τ| ^ 3 + |u₂ (m + 2) τ| ^ 3) := by
  intro v w
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  let α : ℝ := lam ^ (beta * ((m + 2 : ℕ) : ℝ) / 3)
  have hα_nn : 0 ≤ α := Real.rpow_nonneg (le_of_lt hlam0) _
  have hα3 : α ^ 3 = lam ^ (beta * ((m + 2 : ℕ) : ℝ)) := by
    dsimp only [α]
    rw [← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul (le_of_lt hlam0)]
    congr 1; push_cast; ring
  let x : ℝ := α * |v (m + 1) τ|
  let y : ℝ := α * |w (m + 1) τ|
  let z : ℝ := α * |w (m + 2) τ|
  have hxyz : x * y * z =
      lam ^ (beta * ((m + 2 : ℕ) : ℝ)) * |v (m + 1) τ * w (m + 1) τ * w (m + 2) τ| := by
    dsimp only [x, y, z]
    rw [abs_mul, abs_mul]
    calc (α * |v (m + 1) τ|) * (α * |w (m + 1) τ|) * (α * |w (m + 2) τ|)
        = α ^ 3 * (|v (m + 1) τ| * |w (m + 1) τ| * |w (m + 2) τ|) := by ring
      _ = _ := by rw [hα3]
  have h3le : 3 * (x * y * z) ≤ x ^ 3 + y ^ 3 + z ^ 3 :=
    three_mul_le_sum_cubes (mul_nonneg hα_nn (abs_nonneg _))
      (mul_nonneg hα_nn (abs_nonneg _)) (mul_nonneg hα_nn (abs_nonneg _))
  have hv_cube : |v (m + 1) τ| ^ 3 ≤ 4 * (|u₁ (m + 1) τ| ^ 3 + |u₂ (m + 1) τ| ^ 3) := by
    have hv_le : |v (m + 1) τ| ≤ |u₁ (m + 1) τ| + |u₂ (m + 1) τ| := by
      dsimp only [v]; rw [abs_div, abs_two]
      linarith [abs_add_le (u₁ (m + 1) τ) (u₂ (m + 1) τ),
        abs_nonneg (u₁ (m + 1) τ), abs_nonneg (u₂ (m + 1) τ)]
    exact (pow_le_pow_left₀ (abs_nonneg _) hv_le 3).trans
      (add_cube_le_four_mul (abs_nonneg _) (abs_nonneg _))
  have hw1_cube : |w (m + 1) τ| ^ 3 ≤ 4 * (|u₁ (m + 1) τ| ^ 3 + |u₂ (m + 1) τ| ^ 3) :=
    (pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) 3).trans
      (add_cube_le_four_mul (abs_nonneg _) (abs_nonneg _))
  have hw2_cube : |w (m + 2) τ| ^ 3 ≤ 4 * (|u₁ (m + 2) τ| ^ 3 + |u₂ (m + 2) τ| ^ 3) :=
    (pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) 3).trans
      (add_cube_le_four_mul (abs_nonneg _) (abs_nonneg _))
  have hx3 : x ^ 3 ≤ lam ^ (beta * ((m + 2 : ℕ) : ℝ)) *
      (4 * (|u₁ (m + 1) τ| ^ 3 + |u₂ (m + 1) τ| ^ 3)) := by
    dsimp only [x]; rw [mul_pow, hα3]
    exact mul_le_mul_of_nonneg_left hv_cube (Real.rpow_nonneg (le_of_lt hlam0) _)
  have hy3 : y ^ 3 ≤ lam ^ (beta * ((m + 2 : ℕ) : ℝ)) *
      (4 * (|u₁ (m + 1) τ| ^ 3 + |u₂ (m + 1) τ| ^ 3)) := by
    dsimp only [y]; rw [mul_pow, hα3]
    exact mul_le_mul_of_nonneg_left hw1_cube (Real.rpow_nonneg (le_of_lt hlam0) _)
  have hz3 : z ^ 3 ≤ lam ^ (beta * ((m + 3 : ℕ) : ℝ)) *
      (4 * (|u₁ (m + 2) τ| ^ 3 + |u₂ (m + 2) τ| ^ 3)) := by
    dsimp only [z]; rw [mul_pow, hα3]
    have hp_le : lam ^ (beta * ((m + 2 : ℕ) : ℝ)) ≤ lam ^ (beta * ((m + 3 : ℕ) : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (le_of_lt hlam) ?_
      have : ((m + 2 : ℕ) : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      nlinarith
    calc lam ^ (beta * ((m + 2 : ℕ) : ℝ)) * |w (m + 2) τ| ^ 3
        ≤ lam ^ (beta * ((m + 2 : ℕ) : ℝ)) *
            (4 * (|u₁ (m + 2) τ| ^ 3 + |u₂ (m + 2) τ| ^ 3)) :=
          mul_le_mul_of_nonneg_left hw2_cube (Real.rpow_nonneg (le_of_lt hlam0) _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hp_le (by positivity)
  rw [← hxyz]
  linarith

private lemma diff_flux_cutoff_bound {lam beta T C_c1 C_c2 : ℝ} {a : ℕ → ℝ} {u₁ u₂ : ℕ → ℝ → ℝ}
    (hlam : 1 < lam) (hbeta : 2 < beta) (hT : 0 ≤ T)
    (hu₁ : IsDyadicSolution lam beta T a (fun _ _ ↦ 0) u₁)
    (hu₂ : IsDyadicSolution lam beta T a (fun _ _ ↦ 0) u₂)
    {m : ℕ}
    (hb_11 : lam ^ (beta * ((m + 2 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..T, |u₁ (m + 1) τ| ^ 3) ≤ C_c1)
    (hb_21 : lam ^ (beta * ((m + 2 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..T, |u₂ (m + 1) τ| ^ 3) ≤ C_c2)
    (hb_12 : lam ^ (beta * ((m + 3 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..T, |u₁ (m + 2) τ| ^ 3) ≤ C_c1)
    (hb_22 : lam ^ (beta * ((m + 3 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..T, |u₂ (m + 2) τ| ^ 3) ≤ C_c2)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let v : ℕ → ℝ → ℝ := fun k s ↦ (u₁ k s + u₂ k s) / 2
    let w : ℕ → ℝ → ℝ := fun k s ↦ u₁ k s - u₂ k s
    |-(2 * (1 / 2 : ℝ) ^ (m + 1) * lam ^ (beta * ((m + 2 : ℕ) : ℝ)) *
      ∫ τ in (0 : ℝ)..t, v (m + 1) τ * w (m + 1) τ * w (m + 2) τ)| ≤
      8 * (C_c1 + C_c2) * (1 / 2 : ℝ) ^ (m + 1) := by
  intro v w
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  have hvc : ∀ k : ℕ, ContinuousOn (v k) (Icc 0 T) := fun k ↦
    ((hu₁.continuousOn k).add (hu₂.continuousOn k)).div_const 2
  have hwc : ∀ k : ℕ, ContinuousOn (w k) (Icc 0 T) := fun k ↦
    (hu₁.continuousOn k).sub (hu₂.continuousOn k)
  have h_int_t_le_T :
      (∫ τ in (0 : ℝ)..t, |v (m + 1) τ * w (m + 1) τ * w (m + 2) τ|) ≤
      ∫ τ in (0 : ℝ)..T, |v (m + 1) τ * w (m + 1) τ * w (m + 2) τ| := by
    have hi : IntervalIntegrable
        (fun τ ↦ |v (m + 1) τ * w (m + 1) τ * w (m + 2) τ|) volume 0 T :=
      (((hvc (m + 1)).mul (hwc (m + 1))).mul (hwc (m + 2))).abs.intervalIntegrable_of_Icc hT
    have h1 := hi.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT]))
    have h2 := hi.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le hT]) right_mem_uIcc)
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have htail : 0 ≤ ∫ τ in t..T, |v (m + 1) τ * w (m + 1) τ * w (m + 2) τ| :=
      intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ abs_nonneg _
    linarith
  have hi_lhs : IntervalIntegrable
      (fun τ ↦ lam ^ (beta * ((m + 2 : ℕ) : ℝ)) *
        |v (m + 1) τ * w (m + 1) τ * w (m + 2) τ|) volume 0 T :=
    (continuousOn_const.mul
      ((((hvc (m + 1)).mul (hwc (m + 1))).mul (hwc (m + 2))).abs)).intervalIntegrable_of_Icc hT
  have hi_u1_1 : IntervalIntegrable (fun τ ↦ |u₁ (m + 1) τ| ^ 3) volume 0 T :=
    ((hu₁.continuousOn (m + 1)).abs.pow 3).intervalIntegrable_of_Icc hT
  have hi_u2_1 : IntervalIntegrable (fun τ ↦ |u₂ (m + 1) τ| ^ 3) volume 0 T :=
    ((hu₂.continuousOn (m + 1)).abs.pow 3).intervalIntegrable_of_Icc hT
  have hi_u1_2 : IntervalIntegrable (fun τ ↦ |u₁ (m + 2) τ| ^ 3) volume 0 T :=
    ((hu₁.continuousOn (m + 2)).abs.pow 3).intervalIntegrable_of_Icc hT
  have hi_u2_2 : IntervalIntegrable (fun τ ↦ |u₂ (m + 2) τ| ^ 3) volume 0 T :=
    ((hu₂.continuousOn (m + 2)).abs.pow 3).intervalIntegrable_of_Icc hT
  let c_m2 : ℝ := (8 / 3 : ℝ) * lam ^ (beta * ((m + 2 : ℕ) : ℝ))
  let c_m3 : ℝ := (4 / 3 : ℝ) * lam ^ (beta * ((m + 3 : ℕ) : ℝ))
  have hi_rhs := ((hi_u1_1.add hi_u2_1).const_mul c_m2).add
    ((hi_u1_2.add hi_u2_2).const_mul c_m3)
  have h_mono := intervalIntegral.integral_mono_on hT hi_lhs hi_rhs fun τ _ ↦
    diff_triple_pointwise_bound hlam hbeta m τ
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hi_u1_1.add hi_u2_1).const_mul c_m2)
      ((hi_u1_2.add hi_u2_2).const_mul c_m3),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hi_u1_1 hi_u2_1,
    intervalIntegral.integral_add hi_u1_2 hi_u2_2] at h_mono
  have h_trip_T : lam ^ (beta * ((m + 2 : ℕ) : ℝ)) *
      (∫ τ in (0 : ℝ)..T, |v (m + 1) τ * w (m + 1) τ * w (m + 2) τ|) ≤
      4 * (C_c1 + C_c2) := by
    dsimp only [c_m2, c_m3] at h_mono
    linarith
  have h_trip_t : lam ^ (beta * ((m + 2 : ℕ) : ℝ)) *
      |∫ τ in (0 : ℝ)..t, v (m + 1) τ * w (m + 1) τ * w (m + 2) τ| ≤
      4 * (C_c1 + C_c2) := by
    calc lam ^ (beta * ((m + 2 : ℕ) : ℝ)) *
          |∫ τ in (0 : ℝ)..t, v (m + 1) τ * w (m + 1) τ * w (m + 2) τ|
        ≤ lam ^ (beta * ((m + 2 : ℕ) : ℝ)) *
            ∫ τ in (0 : ℝ)..t, |v (m + 1) τ * w (m + 1) τ * w (m + 2) τ| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs ht.1)
            (Real.rpow_nonneg (le_of_lt hlam0) _)
      _ ≤ lam ^ (beta * ((m + 2 : ℕ) : ℝ)) *
            ∫ τ in (0 : ℝ)..T, |v (m + 1) τ * w (m + 1) τ * w (m + 2) τ| :=
          mul_le_mul_of_nonneg_left h_int_t_le_T (Real.rpow_nonneg (le_of_lt hlam0) _)
      _ ≤ 4 * (C_c1 + C_c2) := h_trip_T
  have hcoeff_nn : 0 ≤ 2 * (1 / 2 : ℝ) ^ (m + 1) := by positivity
  rw [abs_neg, mul_assoc (2 * (1 / 2 : ℝ) ^ (m + 1)), abs_mul, abs_of_nonneg hcoeff_nn,
    abs_mul, abs_of_pos (Real.rpow_pos_of_pos hlam0 _)]
  have hmul := mul_le_mul_of_nonneg_left h_trip_t hcoeff_nn
  linarith

private lemma gronwall_finite_integral_eq_zero {T K : ℝ} (hT : 0 ≤ T)
    {Ψ : ℝ → ℝ} (hΨ_cont : ContinuousOn Ψ (Icc 0 T)) (hΨ_nonneg : ∀ τ ∈ Icc 0 T, 0 ≤ Ψ τ)
    (hΨ_le : ∀ t ∈ Icc 0 T, Ψ t ≤ K * ∫ τ in (0 : ℝ)..t, Ψ τ) :
    ∀ t ∈ Icc 0 T, ∫ τ in (0 : ℝ)..t, Ψ τ = 0 := by
  let I : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, Ψ τ
  let F : ℝ → ℝ := fun t ↦ Real.exp (-K * t) * I t
  have hI_intT : IntervalIntegrable Ψ volume 0 T := hΨ_cont.intervalIntegrable_of_Icc hT
  have hI_cont : ContinuousOn I (Icc 0 T) := by
    have h_uIcc : IntegrableOn Ψ (uIcc 0 T) volume := by
      rw [uIcc_of_le hT, integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hI_intT
    simpa [I, uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval h_uIcc
  have hF_cont : ContinuousOn F (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hI_cont
  have hF_deriv : ∀ x ∈ interior (Icc 0 T),
      HasDerivWithinAt F (Real.exp (-K * x) * (Ψ x - K * I x)) (interior (Icc 0 T)) x := by
    intro x hx
    rw [interior_Icc] at hx
    have hIx : IntervalIntegrable Ψ volume 0 x :=
      hI_intT.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self hx))
    have h_sc : StronglyMeasurableAtFilter Ψ (𝓝 x) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hΨ_cont.mono Ioo_subset_Icc_self) x hx
    have hI_d : HasDerivAt I (Ψ x) x :=
      intervalIntegral.integral_hasDerivAt_right hIx h_sc
        (hΨ_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
    have hexp_d : HasDerivAt (fun t ↦ Real.exp (-K * t)) (Real.exp (-K * x) * (-K)) x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (-K)).exp
    have hmul : HasDerivWithinAt F (Real.exp (-K * x) * (-K) * I x + Real.exp (-K * x) * Ψ x)
        (interior (Icc 0 T)) x := (hexp_d.mul hI_d).hasDerivWithinAt
    rwa [show Real.exp (-K * x) * (-K) * I x + Real.exp (-K * x) * Ψ x =
      Real.exp (-K * x) * (Ψ x - K * I x) by ring] at hmul
  have hF_nonpos : ∀ x ∈ interior (Icc 0 T), Real.exp (-K * x) * (Ψ x - K * I x) ≤ 0 := by
    intro x hx; rw [interior_Icc] at hx
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (hΨ_le x (Ioo_subset_Icc_self hx)))
  have hF_antitone : AntitoneOn F (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hF_cont hF_deriv hF_nonpos
  intro t ht
  have hFt_le : F t ≤ F 0 := hF_antitone ⟨le_rfl, hT⟩ ht ht.1
  have hF0 : F 0 = 0 := by simp [F, I]
  have hI_nonneg : 0 ≤ I t :=
    intervalIntegral.integral_nonneg ht.1 fun τ hτ ↦ hΨ_nonneg τ ⟨hτ.1, le_trans hτ.2 ht.2⟩
  have hFt_zero : F t = 0 :=
    le_antisymm (hF0 ▸ hFt_le) (mul_nonneg (Real.exp_pos _).le hI_nonneg)
  rcases mul_eq_zero.mp (hFt_zero : Real.exp (-K * t) * I t = 0) with hexp0 | hIt0
  · exact absurd hexp0 (Real.exp_ne_zero _)
  · exact hIt0

/-- Filonov's sub-self-similar Leray–Hopf uniqueness theorem: for $\lambda > 1$, $\beta > 2$,
$T \ge 0$, zero forcing $f \equiv 0$, and initial data satisfying
$a_{n+1} = o(\lambda^{(2 - \beta)(n + 1)})$ as $n \to \infty$, any two Leray–Hopf solutions on
$[0, T]$ coincide across all shells on $[0, T]$. -/
public theorem filonov_lerayHopf_unique {lam beta T : ℝ} {a : ℕ → ℝ} {u₁ u₂ : ℕ → ℝ → ℝ}
    (hlam : 1 < lam) (hbeta : 2 < beta) (hT : 0 ≤ T)
    (ha : Asymptotics.IsLittleO Filter.atTop (fun n : ℕ ↦ a (n + 1))
      (fun n : ℕ ↦ lam ^ ((2 - beta) * ((n + 1 : ℕ) : ℝ))))
    (hu₁ : IsLerayHopfSolution lam beta T a (fun _ _ ↦ 0) u₁)
    (hu₂ : IsLerayHopfSolution lam beta T a (fun _ _ ↦ 0) u₂) :
    ∀ k : ℕ, ∀ t ∈ Set.Icc 0 T, u₁ k t = u₂ k t := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  let v : ℕ → ℝ → ℝ := fun k s ↦ (u₁ k s + u₂ k s) / 2
  let w : ℕ → ℝ → ℝ := fun k s ↦ u₁ k s - u₂ k s
  have hvc : ∀ k : ℕ, ContinuousOn (v k) (Icc 0 T) := fun k ↦
    ((hu₁.1.continuousOn k).add (hu₂.1.continuousOn k)).div_const 2
  have hwc : ∀ k : ℕ, ContinuousOn (w k) (Icc 0 T) := fun k ↦
    (hu₁.1.continuousOn k).sub (hu₂.1.continuousOn k)
  rcases lerayHopf_mode_bound hu₁ with ⟨C₁, hC₁_nn, hb₁⟩
  rcases lerayHopf_mode_bound hu₂ with ⟨C₂, hC₂_nn, hb₂⟩
  let C_v : ℝ := (C₁ + C₂) / 2
  have hCv_nn : 0 ≤ C_v := by positivity
  have hbv : ∀ k : ℕ, ∀ s ∈ Icc 0 T, |v k s| ≤ C_v := fun k s hs ↦ by
    dsimp only [v, C_v]
    rw [abs_div, abs_two]
    exact div_le_div_of_nonneg_right
      ((abs_add_le _ _).trans (add_le_add (hb₁ k s hs) (hb₂ k s hs))) zero_le_two
  let ε_v : ℝ := (1 / 2 : ℝ) * lam ^ (-2 : ℝ)
  have hεv_pos : 0 < ε_v := mul_pos (by norm_num) (Real.rpow_pos_of_pos hlam0 _)
  rcases lerayHopf_eventually_lower_bound hlam hbeta hT ha hu₁ hεv_pos with ⟨N_l1, hN_l1⟩
  rcases lerayHopf_eventually_lower_bound hlam hbeta hT ha hu₂ hεv_pos with ⟨N_l2, hN_l2⟩
  let N_v : ℕ := max N_l1 N_l2
  have hdamp_tail : ∀ n ≥ N_v, ∀ τ ∈ Icc 0 T,
      0 ≤ lam ^ (2 * ((n + 1 : ℕ) : ℝ)) + lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * v (n + 2) τ := by
    intro n hn τ hτ
    have hl1 := hN_l1 (n + 1) (le_trans (le_max_left _ _) (le_trans hn (Nat.le_succ n))) τ hτ
    have hl2 := hN_l2 (n + 1) (le_trans (le_max_right _ _) (le_trans hn (Nat.le_succ n))) τ hτ
    have hvl : -ε_v * lam ^ ((2 - beta) * ((n + 2 : ℕ) : ℝ)) ≤ v (n + 2) τ := by
      dsimp only [v]; linarith
    have hmul := mul_le_mul_of_nonneg_left hvl
      (Real.rpow_nonneg (le_of_lt hlam0) (beta * ((n + 2 : ℕ) : ℝ)))
    have hexp : lam ^ (beta * ((n + 2 : ℕ) : ℝ)) *
        (-ε_v * lam ^ ((2 - beta) * ((n + 2 : ℕ) : ℝ))) =
        -(1 / 2 : ℝ) * lam ^ (2 * ((n + 1 : ℕ) : ℝ)) := by
      dsimp only [ε_v]
      have hcast : beta * ((n + 2 : ℕ) : ℝ) + (-2 + (2 - beta) * ((n + 2 : ℕ) : ℝ)) =
          2 * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      calc lam ^ (beta * ((n + 2 : ℕ) : ℝ)) *
              (-(1 / 2 * lam ^ (-2 : ℝ)) * lam ^ ((2 - beta) * ((n + 2 : ℕ) : ℝ)))
          = -(1 / 2 : ℝ) * (lam ^ (beta * ((n + 2 : ℕ) : ℝ)) *
              (lam ^ (-2 : ℝ) * lam ^ ((2 - beta) * ((n + 2 : ℕ) : ℝ)))) := by ring
        _ = -(1 / 2 : ℝ) * lam ^ (2 * ((n + 1 : ℕ) : ℝ)) := by
              rw [← Real.rpow_add hlam0, ← Real.rpow_add hlam0, hcast]
    rw [hexp] at hmul
    linarith [Real.rpow_nonneg (le_of_lt hlam0) (2 * ((n + 1 : ℕ) : ℝ))]
  let K₀ : ℝ := lam ^ (beta * ((N_v + 2 : ℕ) : ℝ)) * C_v
  have hdamp_head : ∀ n < N_v, ∀ τ ∈ Icc 0 T,
      -K₀ ≤ lam ^ (2 * ((n + 1 : ℕ) : ℝ)) + lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * v (n + 2) τ := by
    intro n hn τ hτ
    have hp_le : lam ^ (beta * ((n + 2 : ℕ) : ℝ)) ≤ lam ^ (beta * ((N_v + 2 : ℕ) : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (le_of_lt hlam) ?_
      have hcast : ((n + 2 : ℕ) : ℝ) ≤ ((N_v + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      nlinarith
    have hv_abs : -C_v ≤ v (n + 2) τ := neg_le_of_abs_le (hbv (n + 2) τ hτ)
    have hmul1 : -lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * C_v ≤
        lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * v (n + 2) τ := by
      have := mul_le_mul_of_nonneg_left hv_abs
        (Real.rpow_nonneg (le_of_lt hlam0) (beta * ((n + 2 : ℕ) : ℝ)))
      linarith
    have hmul2 : -K₀ ≤ -lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * C_v := by dsimp only [K₀]; nlinarith
    linarith [Real.rpow_nonneg (le_of_lt hlam0) (2 * ((n + 1 : ℕ) : ℝ))]
  rcases lerayHopf_cube_integral_bound hlam hbeta hT ha hu₁ with ⟨N_c1, C_c1, _, hC_c1⟩
  rcases lerayHopf_cube_integral_bound hlam hbeta hT ha hu₂ with ⟨N_c2, C_c2, _, hC_c2⟩
  let N_c : ℕ := max N_c1 N_c2
  let B_fl : ℝ := 8 * (C_c1 + C_c2)
  have hw_sum : ∀ t ∈ Icc 0 T, Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * w (n + 1) t ^ 2) := by
    intro t ht
    let C_w : ℝ := (C₁ + C₂) ^ 2
    have hgeom : Summable (fun n : ℕ ↦ C_w * (1 / 2 : ℝ) ^ (n + 1)) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (add_left_injective 1)).mul_left C_w
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hgeom
    have hw_le : |w (n + 1) t| ≤ C₁ + C₂ :=
      (abs_sub _ _).trans (add_le_add (hb₁ (n + 1) t ht) (hb₂ (n + 1) t ht))
    have hsq : w (n + 1) t ^ 2 ≤ C_w := by
      dsimp only [C_w]; rw [← sq_abs (w (n + 1) t)]
      exact pow_le_pow_left₀ (abs_nonneg _) hw_le 2
    rw [mul_comm C_w]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  let Ψ : ℝ → ℝ := fun τ ↦ ∑ n ∈ Finset.range N_v, (1 / 2 : ℝ) ^ (n + 1) * w (n + 1) τ ^ 2
  have hΨ_cont : ContinuousOn Ψ (Icc 0 T) :=
    continuousOn_finsetSum _ fun n _ ↦ continuousOn_const.mul ((hwc (n + 1)).pow 2)
  have hΨ_nn : ∀ τ ∈ Icc 0 T, 0 ≤ Ψ τ := fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have h_tsum_le_head : ∀ t ∈ Icc 0 T,
      (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * w (n + 1) t ^ 2) ≤
        2 * K₀ * ∫ τ in (0 : ℝ)..t, Ψ τ := by
    intro t ht
    let N_all : ℕ := max N_v (N_c + 1)
    have h_part : ∀ M ≥ N_all,
        (∑ n ∈ Finset.range M, (1 / 2 : ℝ) ^ (n + 1) * w (n + 1) t ^ 2) ≤
          2 * K₀ * (∫ τ in (0 : ℝ)..t, Ψ τ) + B_fl * (1 / 2 : ℝ) ^ M := by
      intro M hM
      have hM_nv : N_v ≤ M := le_trans (le_max_left _ _) hM
      have hM_nc : N_c + 1 ≤ M := le_trans (le_max_right _ _) hM
      have hid := weighted_diff_partial_sum hT hu₁.1 hu₂.1 ht M
      let D_term : ℕ → ℝ := fun n ↦ 2 * (1 / 2 : ℝ) ^ (n + 1) *
        ∫ τ in (0 : ℝ)..t,
          (lam ^ (2 * ((n + 1 : ℕ) : ℝ)) + lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * v (n + 2) τ) *
            w (n + 1) τ ^ 2
      have h_split : Finset.range M = Finset.range N_v ∪ (Finset.range M \ Finset.range N_v) := by
        ext n; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_sdiff]; omega
      have hD_tail : 0 ≤ ∑ n ∈ Finset.range M \ Finset.range N_v, D_term n := by
        refine Finset.sum_nonneg fun n hn ↦ ?_
        have hn_ge : N_v ≤ n := Nat.not_lt.mp (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hn).2)
        refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht.1 fun τ hτ ↦ ?_)
        exact mul_nonneg (hdamp_tail n hn_ge τ ⟨hτ.1, le_trans hτ.2 ht.2⟩) (sq_nonneg _)
      have hD_head : -(2 * K₀ * ∫ τ in (0 : ℝ)..t, Ψ τ) ≤
          ∑ n ∈ Finset.range N_v, D_term n := by
        have h_int_sum : ∫ τ in (0 : ℝ)..t, Ψ τ =
            ∑ n ∈ Finset.range N_v, (1 / 2 : ℝ) ^ (n + 1) * ∫ τ in (0 : ℝ)..t, w (n + 1) τ ^ 2 := by
          dsimp only [Ψ]
          rw [intervalIntegral.integral_finsetSum
            (f := fun n τ ↦ (1 / 2 : ℝ) ^ (n + 1) * w (n + 1) τ ^ 2) fun n _ ↦
            ((continuousOn_const.mul ((hwc (n + 1)).pow 2)).mono
              (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1]
          exact Finset.sum_congr rfl fun n _ ↦ intervalIntegral.integral_const_mul _ _
        rw [h_int_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn_lt : n < N_v := Finset.mem_range.mp hn
        have hi_low : IntervalIntegrable (fun τ ↦ -K₀ * w (n + 1) τ ^ 2) volume 0 t :=
          ((continuousOn_const.mul ((hwc (n + 1)).pow 2)).mono
            (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
        have hi_high : IntervalIntegrable (fun τ ↦
            (lam ^ (2 * ((n + 1 : ℕ) : ℝ)) + lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * v (n + 2) τ) *
              w (n + 1) τ ^ 2) volume 0 t :=
          (((continuousOn_const.add (continuousOn_const.mul (hvc (n + 2)))).mul
            ((hwc (n + 1)).pow 2)).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
        have h_int_le : -K₀ * (∫ τ in (0 : ℝ)..t, w (n + 1) τ ^ 2) ≤
            ∫ τ in (0 : ℝ)..t,
              (lam ^ (2 * ((n + 1 : ℕ) : ℝ)) + lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * v (n + 2) τ) *
                w (n + 1) τ ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on ht.1 hi_low hi_high fun τ hτ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (hdamp_head n hn_lt τ ⟨hτ.1, le_trans hτ.2 ht.2⟩) (sq_nonneg _)
        have hmul := mul_le_mul_of_nonneg_left h_int_le
          (show (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (n + 1) by positivity)
        dsimp only [D_term]
        linarith
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, M = m + 1 := ⟨M - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      have hm1 : N_c1 ≤ m := le_trans (le_max_left N_c1 N_c2) (by omega)
      have hm2 : N_c2 ≤ m := le_trans (le_max_right N_c1 N_c2) (by omega)
      have hfl := (le_abs_self _).trans (diff_flux_cutoff_bound hlam hbeta hT hu₁.1 hu₂.1
        (hC_c1 m hm1) (hC_c2 m hm2) (hC_c1 (m + 1) (by omega)) (hC_c2 (m + 1) (by omega)) ht)
      have hid' : (∑ n ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ (n + 1) * w (n + 1) t ^ 2) +
          (∑ n ∈ Finset.range (m + 1), D_term n) =
          -(2 * (1 / 2 : ℝ) ^ (m + 1) * lam ^ (beta * ((m + 2 : ℕ) : ℝ)) *
            ∫ τ in (0 : ℝ)..t, v (m + 1) τ * w (m + 1) τ * w (m + 2) τ) := hid
      have hD_split : ∑ n ∈ Finset.range (m + 1), D_term n =
          (∑ n ∈ Finset.range N_v, D_term n) +
            (∑ n ∈ Finset.range (m + 1) \ Finset.range N_v, D_term n) := by
        conv_lhs => rw [h_split]
        exact Finset.sum_union Finset.disjoint_sdiff
      dsimp only [B_fl]
      linarith
    have h_tend_lhs := (hw_sum t ht).hasSum.tendsto_sum_nat
    have h_tend_rhs : Tendsto
        (fun M : ℕ ↦ 2 * K₀ * (∫ τ in (0 : ℝ)..t, Ψ τ) + B_fl * (1 / 2 : ℝ) ^ M)
        atTop (𝓝 (2 * K₀ * ∫ τ in (0 : ℝ)..t, Ψ τ)) := by
      have h0 : Tendsto (fun M : ℕ ↦ B_fl * (1 / 2 : ℝ) ^ M) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul B_fl
      simpa only [add_zero] using tendsto_const_nhds.add h0
    exact le_of_tendsto_of_tendsto h_tend_lhs h_tend_rhs (eventually_atTop.2 ⟨N_all, h_part⟩)
  have hΨ_gron : ∀ t ∈ Icc 0 T, Ψ t ≤ (2 * K₀) * ∫ τ in (0 : ℝ)..t, Ψ τ := fun t ht ↦
    ((hw_sum t ht).sum_le_tsum (Finset.range N_v) fun _ _ ↦ by positivity).trans
      (h_tsum_le_head t ht)
  have h_int_zero := gronwall_finite_integral_eq_zero hT hΨ_cont hΨ_nn hΨ_gron
  intro k t ht
  cases k with
  | zero => rw [hu₁.1.1 t ht, hu₂.1.1 t ht]
  | succ n =>
    have htsum_nonpos : (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) * w (m + 1) t ^ 2) ≤ 0 := by
      have h := h_tsum_le_head t ht
      rw [h_int_zero t ht, mul_zero] at h
      exact h
    have hterm_le := ((hw_sum t ht).le_tsum n fun _ _ ↦ by positivity).trans htsum_nonpos
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    have hsq_le : w (n + 1) t ^ 2 ≤ 0 := by nlinarith
    have hw_zero : w (n + 1) t = 0 := sq_eq_zero_iff.1 (le_antisymm hsq_le (sq_nonneg _))
    dsimp only [w] at hw_zero
    linarith

/-- Uniqueness under supercritical power decay: if $\lambda > 1$, $\beta > 2$, $T \ge 0$,
$\sigma > \beta - 2$, and $|a_{n+1}| \le C \lambda^{-\sigma(n + 1)}$ for all $n \in \mathbb{N}$,
then any two unforced Leray–Hopf solutions on $[0, T]$ with initial data $a$ coincide on
$[0, T]$. -/
public theorem filonov_lerayHopf_unique_of_power_decay {lam beta T σ C : ℝ} {a : ℕ → ℝ}
    {u₁ u₂ : ℕ → ℝ → ℝ} (hlam : 1 < lam) (hbeta : 2 < beta) (hT : 0 ≤ T)
    (hσ : beta - 2 < σ)
    (ha : ∀ n : ℕ, |a (n + 1)| ≤ C * lam ^ (-σ * ((n + 1 : ℕ) : ℝ)))
    (hu₁ : IsLerayHopfSolution lam beta T a (fun _ _ ↦ 0) u₁)
    (hu₂ : IsLerayHopfSolution lam beta T a (fun _ _ ↦ 0) u₂) :
    ∀ k : ℕ, ∀ t ∈ Set.Icc 0 T, u₁ k t = u₂ k t := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  refine filonov_lerayHopf_unique hlam hbeta hT ?_ hu₁ hu₂
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set q : ℝ := lam ^ (-(σ - (beta - 2)))
  have hq_nonneg : 0 ≤ q := Real.rpow_nonneg (le_of_lt hlam0) _
  have hq_lt_one : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hlam (by linarith)
  have htend : Tendsto (fun n : ℕ ↦ max C 0 * q ^ (n + 1)) atTop (𝓝 0) := by
    simpa [mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).comp
        (tendsto_add_atTop_nat 1)).const_mul (max C 0)
  filter_upwards [htend.eventually (gt_mem_nhds hε)] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hlam0 ((2 - beta) * ((n + 1 : ℕ) : ℝ)))]
  have hC_le : C * lam ^ (-σ * ((n + 1 : ℕ) : ℝ)) ≤
      max C 0 * lam ^ (-σ * ((n + 1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (le_of_lt hlam0) _)
  have hpow_split : lam ^ (-σ * ((n + 1 : ℕ) : ℝ)) =
      q ^ (n + 1) * lam ^ ((2 - beta) * ((n + 1 : ℕ) : ℝ)) := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hlam0), ← Real.rpow_add hlam0]
    congr 1; ring
  have hpos : 0 < lam ^ ((2 - beta) * ((n + 1 : ℕ) : ℝ)) :=
    Real.rpow_pos_of_pos hlam0 _
  calc |a (n + 1)|
      ≤ C * lam ^ (-σ * ((n + 1 : ℕ) : ℝ)) := ha n
    _ ≤ max C 0 * lam ^ (-σ * ((n + 1 : ℕ) : ℝ)) := hC_le
    _ = (max C 0 * q ^ (n + 1)) * lam ^ ((2 - beta) * ((n + 1 : ℕ) : ℝ)) := by
        rw [hpow_split]; ring
    _ ≤ ε * lam ^ ((2 - beta) * ((n + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_of_lt hn) (le_of_lt hpos)

end DyadicModel
