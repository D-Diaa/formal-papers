module

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Statistics.CoinBetting.KrichevskyTrofimov
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Hilbert-Space Coin-Betting, Projection Reduction, and the Krichevsky–Trofimov Gamma Potential

Standard-axiom parameter-free online linear optimization (OLO) in real Hilbert spaces, reusing
`Optimization.metricProj`, `Optimization.inner_sub_metricProj_le_zero`, and
`ProbabilityTheory.ktBetFraction` / `ProbabilityTheory.ktDenominator`: Orabona–Pál unconstrained
Hilbert-space coin-betting (`hilbertCoinWealth`, `hilbertCoinIter`) with exponential wealth lower
bound and `O(‖u‖ √(n log n))` regret (`hilbertCoin_regret_le`), the Cutkosky–Orabona
unconstrained-to-constrained projection reduction (`cutkoskyNormal`, `cutkoskySurrogate`,
`constrainedCoinIter`) with `O(R √(n log n))` regret and vanishing normalized regret
(`tendsto_constrainedCoin_regret_div_zero`), the Krichevsky–Trofimov continuous Gamma potential
bridge (`ktGammaPotential`, `ktBetFraction_eq_ktGammaPotential_ratio`), and a concrete
constrained witness on the unit disk in `ℝ²`.

## Main declarations

- Unconstrained Hilbert coin-betting: `Optimization.hilbertCoinWealth`,
  `Optimization.hilbertCoinIter`, `Optimization.hilbertCoinWealth_def`,
  `Optimization.hilbertCoinIter_def`, `Optimization.hilbertCoinWealth_zero`,
  `Optimization.hilbertCoinWealth_succ`, `Optimization.hilbertCoinIter_zero`,
  `Optimization.hilbertCoinWealth_eq_one_add_sum`, `Optimization.hilbertCoinWealth_pos`,
  `Optimization.hilbertCoinWealth_ge_exp_div_sqrt`, `Optimization.hilbertCoin_regret_le`,
  `Optimization.hilbertCoin_loss_regret_le`.
- Cutkosky–Orabona projection reduction: `Optimization.cutkoskyNormal`,
  `Optimization.cutkoskyNormal_def`, `Optimization.cutkoskyNormal_of_mem`,
  `Optimization.cutkoskySurrogate`, `Optimization.cutkoskySurrogate_def`,
  `Optimization.cutkoskySurrogate_of_mem`, `Optimization.norm_cutkoskySurrogate_le`,
  `Optimization.inner_cutkoskySurrogate_le`, `Optimization.constrainedCoinPairs`,
  `Optimization.constrainedCoinPairs_def`, `Optimization.constrainedCoinPairs_zero`,
  `Optimization.constrainedCoinPairs_succ`, `Optimization.constrainedCoinSurrogate`,
  `Optimization.constrainedCoinSurrogate_def`, `Optimization.constrainedCoinSurrogate_zero`,
  `Optimization.constrainedCoinUnconstrained`, `Optimization.constrainedCoinUnconstrained_def`,
  `Optimization.constrainedCoinIter`, `Optimization.constrainedCoinIter_def`,
  `Optimization.constrainedCoinUnconstrained_zero`, `Optimization.constrainedCoinIter_zero`,
  `Optimization.constrainedCoinIter_mem`, `Optimization.constrainedCoin_regret_le`,
  `Optimization.tendsto_constrainedCoin_regret_div_zero`.
- Krichevsky–Trofimov Gamma potential & witness: `Optimization.ktGammaPotential`,
  `Optimization.ktGammaPotential_def`, `Optimization.ktGammaPotential_zero_zero`,
  `Optimization.ktGammaPotential_symm`, `Optimization.ktGammaPotential_pos`,
  `Optimization.ktGammaPotential_betFraction_eq`,
  `Optimization.ktDenominator_div_pi_eq_ktGammaPotential`,
  `Optimization.ktBetFraction_eq_ktGammaPotential_ratio`,
  `Optimization.constrainedCoin_closedBall_finTwo_witness`.
-/

public section

open scoped InnerProductSpace BigOperators Nat Topology
open Finset Filter Set

namespace Optimization

section HilbertCoinBetting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Unconstrained Hilbert-space coin-betting wealth sequence for vectors `g : ℕ → H`. -/
noncomputable def hilbertCoinWealth (g : ℕ → H) : ℕ → ℝ
  | 0 => 1
  | t + 1 => hilbertCoinWealth g t +
      ⟪g t, (hilbertCoinWealth g t / (4 * ((t : ℝ) + 1))) • (∑ i ∈ range t, g i)⟫_ℝ

/-- Unconstrained Hilbert-space coin-betting iterate
`w_t = (hilbertCoinWealth g t / (4 * (t + 1))) • (∑ i ∈ range t, g i)`. -/
noncomputable def hilbertCoinIter (g : ℕ → H) (t : ℕ) : H :=
  (hilbertCoinWealth g t / (4 * ((t : ℝ) + 1))) • (∑ i ∈ range t, g i)

/-- Definitional unfolding lemma for `Optimization.hilbertCoinWealth`. -/
theorem hilbertCoinWealth_def (g : ℕ → H) (t : ℕ) : hilbertCoinWealth g t =
    match t with
    | 0 => 1
    | k + 1 => hilbertCoinWealth g k + ⟪g k, hilbertCoinIter g k⟫_ℝ := by
  cases t <;> rfl

/-- Definitional unfolding lemma for `Optimization.hilbertCoinIter`. -/
theorem hilbertCoinIter_def (g : ℕ → H) (t : ℕ) : hilbertCoinIter g t =
    (hilbertCoinWealth g t / (4 * ((t : ℝ) + 1))) • (∑ i ∈ range t, g i) := by rfl

/-- Initial coin-betting wealth at `t = 0`. -/
@[simp, grind =] theorem hilbertCoinWealth_zero (g : ℕ → H) : hilbertCoinWealth g 0 = 1 := by rfl

/-- One-step coin-betting wealth recurrence. -/
@[simp, grind =] theorem hilbertCoinWealth_succ (g : ℕ → H) (t : ℕ) :
    hilbertCoinWealth g (t + 1) = hilbertCoinWealth g t + ⟪g t, hilbertCoinIter g t⟫_ℝ := by rfl

/-- Initial unconstrained coin-betting iterate at `t = 0`. -/
@[simp, grind =] theorem hilbertCoinIter_zero (g : ℕ → H) :
    hilbertCoinIter g 0 = 0 := by simp [hilbertCoinIter]

/-- Telescoping representation of `Optimization.hilbertCoinWealth` as `1 + ∑ t, ⟪g t, w t⟫`. -/
theorem hilbertCoinWealth_eq_one_add_sum (g : ℕ → H) (n : ℕ) :
    hilbertCoinWealth g n = 1 + ∑ t ∈ range n, ⟪g t, hilbertCoinIter g t⟫_ℝ := by
  induction n with
  | zero => simp
  | succ k ih => rw [hilbertCoinWealth_succ, ih, sum_range_succ]; ring

omit [InnerProductSpace ℝ H] in
private lemma norm_sum_range_le_of_norm_le_one {g : ℕ → H} {n : ℕ} (hg : ∀ i < n, ‖g i‖ ≤ 1) :
    ‖∑ i ∈ range n, g i‖ ≤ (n : ℝ) :=
  (norm_sum_le _ _).trans <| (sum_le_sum fun i hi ↦ hg i (mem_range.mp hi)).trans_eq (by simp)

private lemma hilbertCoinWealth_succ_factor (g : ℕ → H) (t : ℕ) :
    hilbertCoinWealth g (t + 1) =
      hilbertCoinWealth g t * (1 + ⟪g t, ∑ i ∈ range t, g i⟫_ℝ / (4 * ((t : ℝ) + 1))) := by
  rw [hilbertCoinWealth_succ, hilbertCoinIter_def, real_inner_smul_right]; ring

/-- Strict positivity of `hilbertCoinWealth g n` for `‖g i‖ ≤ 1`. -/
theorem hilbertCoinWealth_pos {g : ℕ → H} {n : ℕ} (hg : ∀ i < n, ‖g i‖ ≤ 1) :
    0 < hilbertCoinWealth g n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk := ih fun i hi ↦ hg i (Nat.lt_succ_of_lt hi)
    have hmul : ‖g k‖ * ‖∑ i ∈ range k, g i‖ ≤ (k : ℝ) := by
      simpa [one_mul] using mul_le_mul (hg k (Nat.lt_add_one k))
        (norm_sum_range_le_of_norm_le_one fun i hi ↦ hg i (Nat.lt_succ_of_lt hi))
        (norm_nonneg _) zero_le_one
    have habs : |⟪g k, ∑ i ∈ range k, g i⟫_ℝ| ≤ (k : ℝ) := (abs_real_inner_le_norm _ _).trans hmul
    have hge : -(1 / 4 : ℝ) ≤ ⟪g k, ∑ i ∈ range k, g i⟫_ℝ / (4 * ((k : ℝ) + 1)) := by
      rw [le_div_iff₀ (by positivity)]; linarith [(abs_le.mp habs).1]
    rw [hilbertCoinWealth_succ_factor]; exact mul_pos hk (by linarith)

private lemma exp_one_div_sixteen_div_sqrt_two_le_one : Real.exp (1 / 16) / Real.sqrt 2 ≤ 1 := by
  have hexp : Real.exp (1 / 16) ≤ 16 / 15 := by
    simpa using inv_anti₀ (by norm_num) (show (15 : ℝ) / 16 ≤ (Real.exp (1 / 16))⁻¹ by
      linarith [Real.add_one_le_exp (-(1 / 16 : ℝ)), Real.exp_neg (1 / 16 : ℝ)])
  have hsqrt : (16 : ℝ) / 15 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16 / 15)]; exact Real.sqrt_le_sqrt (by norm_num)
  exact (div_le_one (Real.sqrt_pos.mpr zero_lt_two)).mpr (hexp.trans hsqrt)

private lemma log_one_add_ge_sub_sq {x : ℝ} (hx_lo : -(1 / 2) ≤ x) (hx_hi : x ≤ 1) :
    x - x ^ 2 ≤ Real.log (1 + x) := by
  let ψ : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2)
  have hderiv : ∀ t ∈ Icc (-(1 / 2 : ℝ)) 1, HasDerivAt ψ (t * (2 * t + 1) / (1 + t)) t := by
    intro t ht; have h1t : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_log h1t).comp t ((hasDerivAt_id t).const_add 1)
    have hd2 : HasDerivAt (fun s : ℝ ↦ s - s ^ 2) (1 - 2 * t) t := by
      simpa using (hasDerivAt_id t).fun_sub (hasDerivAt_pow 2 t)
    convert hd1.sub hd2 using 1; field_simp [h1t]; ring
  have hcont : ContinuousOn ψ (Icc (-(1 / 2 : ℝ)) 1) := fun t ht ↦
    (hderiv t ht).continuousAt.continuousWithinAt
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  rcases le_total x 0 with hx0 | hx0
  · have hanti : AntitoneOn ψ (Icc (-(1 / 2 : ℝ)) 0) := antitoneOn_of_deriv_nonpos
      (convex_Icc _ _) (hcont.mono fun _ ht ↦ ⟨ht.1, ht.2.trans zero_le_one⟩)
      (fun t ht ↦ (hderiv t ⟨(interior_subset ht).1,
        (interior_subset ht).2.trans zero_le_one⟩).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have hm := interior_subset ht; rw [(hderiv t ⟨hm.1, hm.2.trans zero_le_one⟩).deriv]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hm.2
          (by linarith [hm.1])) (by linarith [hm.1])
    linarith [hanti ⟨hx_lo, hx0⟩ ⟨by norm_num, le_rfl⟩ hx0]
  · have hmono : MonotoneOn ψ (Icc (0 : ℝ) 1) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (hcont.mono fun _ ht ↦ ⟨by linarith [ht.1], ht.2⟩)
      (fun t ht ↦ (hderiv t ⟨by linarith [(interior_subset ht).1],
        (interior_subset ht).2⟩).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have hm := interior_subset ht; rw [(hderiv t ⟨by linarith [hm.1], hm.2⟩).deriv]
        exact div_nonneg (mul_nonneg hm.1 (by linarith [hm.1])) (by linarith [hm.1])
    linarith [hmono ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx_hi⟩ hx0]

private lemma hilbertCoin_step_ineq {t : ℕ} (ht : 1 ≤ t) {a b s : ℝ} (hat : a ≤ t)
    (hab : |b| ≤ a) (hs1 : s ≤ 1) : Real.sqrt (((t : ℝ) + 1) / ((t : ℝ) + 2)) *
      Real.exp ((a ^ 2 + 2 * b + s) / (8 * ((t : ℝ) + 2)) - a ^ 2 / (8 * ((t : ℝ) + 1))) ≤
      1 + b / (4 * ((t : ℝ) + 1)) := by
  have hx_abs : |b / (4 * ((t : ℝ) + 1))| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * ((t : ℝ) + 1)),
      div_le_iff₀ (by positivity)]; linarith [hab, hat]
  have hx_pos : 0 < 1 + b / (4 * ((t : ℝ) + 1)) := by linarith [(abs_le.mp hx_abs).1]
  have hlog_x := log_one_add_ge_sub_sq (x := b / (4 * ((t : ℝ) + 1)))
    (by linarith [(abs_le.mp hx_abs).1]) (by linarith [(abs_le.mp hx_abs).2])
  have hlog_rt : Real.log (Real.sqrt (((t : ℝ) + 1) / ((t : ℝ) + 2))) ≤
      -(1 / (2 * ((t : ℝ) + 2))) := by
    have hpos : 0 < ((t : ℝ) + 1) / ((t : ℝ) + 2) := by positivity
    rw [Real.sqrt_eq_rpow, Real.log_rpow hpos]
    linarith [Real.log_le_sub_one_of_pos hpos,
      show (1 / 2 : ℝ) * (((t : ℝ) + 1) / ((t : ℝ) + 2) - 1) =
        -(1 / (2 * ((t : ℝ) + 2))) by field_simp; ring]
  have halg : (a ^ 2 + 2 * b + 1) / (8 * ((t : ℝ) + 2)) - a ^ 2 / (8 * ((t : ℝ) + 1)) -
      1 / (2 * ((t : ℝ) + 2)) ≤ b / (4 * ((t : ℝ) + 1)) - (b / (4 * ((t : ℝ) + 1))) ^ 2 := by
    rw [← sub_nonneg]; have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hnum_quad : 0 ≤ (t : ℝ) * a ^ 2 - 4 * ((t : ℝ) + 1) * a + 6 * ((t : ℝ) + 1) ^ 2 := by
      nlinarith [sq_nonneg ((t : ℝ) * a - 2 * ((t : ℝ) + 1)), sq_nonneg ((t : ℝ) + 1)]
    have hbsq : b ^ 2 ≤ a ^ 2 := by rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg b) hab 2
    have hnum : 0 ≤ 2 * ((t : ℝ) + 1) * a ^ 2 - ((t : ℝ) + 2) * b ^ 2 +
        4 * ((t : ℝ) + 1) * b + 6 * ((t : ℝ) + 1) ^ 2 := by
      nlinarith [(abs_le.mp hab).1,
        mul_le_mul_of_nonneg_left hbsq (show 0 ≤ (t : ℝ) + 2 by positivity),
        mul_le_mul_of_nonneg_left (abs_le.mp hab).1 (show 0 ≤ 4 * ((t : ℝ) + 1) by positivity)]
    rw [show (b / (4 * ((t : ℝ) + 1)) - (b / (4 * ((t : ℝ) + 1))) ^ 2) -
        ((a ^ 2 + 2 * b + 1) / (8 * ((t : ℝ) + 2)) - a ^ 2 / (8 * ((t : ℝ) + 1)) -
          1 / (2 * ((t : ℝ) + 2))) = (2 * ((t : ℝ) + 1) * a ^ 2 - ((t : ℝ) + 2) * b ^ 2 +
          4 * ((t : ℝ) + 1) * b + 6 * ((t : ℝ) + 1) ^ 2) /
          (16 * ((t : ℝ) + 1) ^ 2 * ((t : ℝ) + 2)) from by field_simp; ring]
    exact div_nonneg hnum (by positivity)
  have hs_le : (a ^ 2 + 2 * b + s) / (8 * ((t : ℝ) + 2)) ≤
      (a ^ 2 + 2 * b + 1) / (8 * ((t : ℝ) + 2)) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [← Real.log_le_log_iff (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)) hx_pos,
    Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith

/-- **Orabona–Pál exponential wealth lower bound**. -/
theorem hilbertCoinWealth_ge_exp_div_sqrt {g : ℕ → H} {n : ℕ} (hg : ∀ i < n, ‖g i‖ ≤ 1) :
    Real.exp (‖∑ i ∈ range n, g i‖ ^ 2 / (8 * ((n : ℝ) + 1))) / Real.sqrt ((n : ℝ) + 1) ≤
      hilbertCoinWealth g n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [zero_add, range_one, sum_singleton, hilbertCoinWealth_succ, hilbertCoinIter_zero,
        inner_zero_right, add_zero, hilbertCoinWealth_zero, Nat.cast_one]
      have hg0 : ‖g 0‖ ^ 2 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hg 0 zero_lt_one) 2
      rw [show ((1 : ℝ) + 1) = 2 by norm_num]
      exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
        (Real.sqrt_nonneg 2)).trans exp_one_div_sixteen_div_sqrt_two_le_one
    · have hg_k : ∀ i < k, ‖g i‖ ≤ 1 := fun i hi ↦ hg i (Nat.lt_succ_of_lt hi)
      set S := ∑ i ∈ range k, g i
      have hab : |⟪g k, S⟫_ℝ| ≤ ‖S‖ := (abs_real_inner_le_norm (g k) S).trans (by
        simpa [one_mul] using mul_le_mul_of_nonneg_right (hg k (Nat.lt_add_one k)) (norm_nonneg S))
      have hS_succ : ‖∑ i ∈ range (k + 1), g i‖ ^ 2 = ‖S‖ ^ 2 + 2 * ⟪g k, S⟫_ℝ + ‖g k‖ ^ 2 := by
        rw [sum_range_succ, norm_add_sq_real, real_inner_comm]
      have hgk_sq : ‖g k‖ ^ 2 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hg k (Nat.lt_add_one k)) 2
      have hmul := mul_le_mul (ih hg_k) (hilbertCoin_step_ineq hk
        (norm_sum_range_le_of_norm_le_one hg_k) hab hgk_sq)
        (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)).le
        (hilbertCoinWealth_pos hg_k).le
      rw [← hilbertCoinWealth_succ_factor] at hmul
      refine le_trans (le_of_eq ?_) hmul; rw [hS_succ]; push_cast
      have hrt : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hrt2 : Real.sqrt ((k : ℝ) + 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [Real.sqrt_div (by positivity), show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
      calc Real.exp ((‖S‖ ^ 2 + 2 * ⟪g k, S⟫_ℝ + ‖g k‖ ^ 2) / (8 * ((k : ℝ) + 2))) /
            Real.sqrt ((k : ℝ) + 2) = (Real.exp (‖S‖ ^ 2 / (8 * ((k : ℝ) + 1))) *
              Real.exp ((‖S‖ ^ 2 + 2 * ⟪g k, S⟫_ℝ + ‖g k‖ ^ 2) / (8 * ((k : ℝ) + 2)) -
                ‖S‖ ^ 2 / (8 * ((k : ℝ) + 1)))) / Real.sqrt ((k : ℝ) + 2) := by
              rw [← Real.exp_add]; ring_nf
        _ = Real.exp (‖S‖ ^ 2 / (8 * ((k : ℝ) + 1))) / Real.sqrt ((k : ℝ) + 1) *
              (Real.sqrt ((k : ℝ) + 1) / Real.sqrt ((k : ℝ) + 2) *
                Real.exp ((‖S‖ ^ 2 + 2 * ⟪g k, S⟫_ℝ + ‖g k‖ ^ 2) / (8 * ((k : ℝ) + 2)) -
                  ‖S‖ ^ 2 / (8 * ((k : ℝ) + 1)))) := by field_simp [hrt, hrt2]

private lemma fenchel_exp_quad_bound {z v B : ℝ} (hz : 0 ≤ z) (hv : 0 ≤ v) (hB : 0 < B) :
    z * v - Real.exp (z ^ 2) / B ≤ v * Real.sqrt (2 * Real.log (max 1 (B * v))) := by
  by_cases hle : z * v ≤ Real.exp (z ^ 2) / B
  · linarith [mul_nonneg hv (Real.sqrt_nonneg (2 * Real.log (max 1 (B * v))))]
  · push Not at hle
    have hexp_lt : Real.exp (z ^ 2) < B * z * v := by
      calc Real.exp (z ^ 2) = (Real.exp (z ^ 2) / B) * B := (div_mul_cancel₀ _ hB.ne').symm
        _ < (z * v) * B := mul_lt_mul_of_pos_right hle hB
        _ = B * z * v := by ring
    have hz_exp : z ≤ Real.exp (z ^ 2 / 2) := by
      linarith [sq_nonneg (z - 1), Real.add_one_le_exp (z ^ 2 / 2)]
    have hsplit : Real.exp (z ^ 2) = Real.exp (z ^ 2 / 2) * Real.exp (z ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hhalf_lt : Real.exp (z ^ 2 / 2) < B * v := by
      nlinarith [Real.exp_pos (z ^ 2 / 2), lt_of_lt_of_le (hsplit ▸ hexp_lt)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz_exp hB.le) hv)]
    have hBv_gt : 1 < B * v := lt_of_le_of_lt (Real.one_le_exp (by positivity)) hhalf_lt
    have hz_lt : z ≤ Real.sqrt (2 * Real.log (B * v)) := by
      rw [← Real.sqrt_sq hz]; exact Real.sqrt_le_sqrt
        (by linarith [(Real.lt_log_iff_exp_lt (zero_lt_one.trans hBv_gt)).mpr hhalf_lt])
    rw [max_eq_right hBv_gt.le]
    exact (sub_le_self _ (by positivity)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hz_lt hv)

/-- **Unconstrained Hilbert-space coin-betting `O(‖u‖ √(n log n))` regret bound**
(reward form). -/
theorem hilbertCoin_regret_le {g : ℕ → H} {n : ℕ} (hg : ∀ i < n, ‖g i‖ ≤ 1) (u : H) :
    ∑ t ∈ range n, ⟪g t, u - hilbertCoinIter g t⟫_ℝ ≤ 1 + 4 * ‖u‖ * Real.sqrt
      (((n : ℝ) + 1) * Real.log (max 1 (2 * Real.sqrt 2 * ((n : ℝ) + 1) * ‖u‖))) := by
  have hsum_eq : ∑ t ∈ range n, ⟪g t, u - hilbertCoinIter g t⟫_ℝ =
      ⟪∑ t ∈ range n, g t, u⟫_ℝ - (hilbertCoinWealth g n - 1) := by
    simp_rw [inner_sub_right, sum_sub_distrib, ← sum_inner, hilbertCoinWealth_eq_one_add_sum]
    ring
  rw [hsum_eq]; let A : ℝ := 8 * ((n : ℝ) + 1); let B : ℝ := Real.sqrt ((n : ℝ) + 1)
  have hA : 0 < A := by positivity
  have hfen := fenchel_exp_quad_bound (z := ‖∑ t ∈ range n, g t‖ / Real.sqrt A)
    (v := Real.sqrt A * ‖u‖) (B := B) (by positivity) (by positivity) (by positivity)
  have hzv : (‖∑ t ∈ range n, g t‖ / Real.sqrt A) * (Real.sqrt A * ‖u‖) =
      ‖∑ t ∈ range n, g t‖ * ‖u‖ := by field_simp [(Real.sqrt_pos.mpr hA).ne']
  have hzsq : (‖∑ t ∈ range n, g t‖ / Real.sqrt A) ^ 2 = ‖∑ t ∈ range n, g t‖ ^ 2 / A := by
    rw [div_pow, Real.sq_sqrt hA.le]
  have h8 : Real.sqrt (8 * ((n : ℝ) + 1)) = 2 * Real.sqrt 2 * B := by
    dsimp [B]; rw [show (8 : ℝ) * ((n : ℝ) + 1) = 4 * 2 * ((n : ℝ) + 1) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two], mul_assoc]
  have hBv : B * (Real.sqrt A * ‖u‖) = 2 * Real.sqrt 2 * ((n : ℝ) + 1) * ‖u‖ := by
    dsimp [A]; rw [h8, show B * (2 * Real.sqrt 2 * B * ‖u‖) =
      2 * Real.sqrt 2 * (B * B) * ‖u‖ by ring, Real.mul_self_sqrt (by positivity)]
  have hfac : Real.sqrt A * ‖u‖ * Real.sqrt (2 * Real.log (max 1 (B * (Real.sqrt A * ‖u‖)))) =
      4 * ‖u‖ * Real.sqrt
        (((n : ℝ) + 1) * Real.log (max 1 (2 * Real.sqrt 2 * ((n : ℝ) + 1) * ‖u‖))) := by
    rw [hBv]; dsimp [A]; rw [h8]
    let L := Real.log (max 1 (2 * Real.sqrt 2 * ((n : ℝ) + 1) * ‖u‖))
    have hlog_nn : 0 ≤ L := Real.log_nonneg (le_max_left 1 _)
    have hrt : Real.sqrt 2 * Real.sqrt (2 * L) = 2 * Real.sqrt L := by
      rw [Real.sqrt_mul zero_le_two, ← mul_assoc, Real.mul_self_sqrt zero_le_two]
    have hrtB : B * Real.sqrt L = Real.sqrt (((n : ℝ) + 1) * L) := by
      dsimp [B]; rw [← Real.sqrt_mul (by positivity)]
    rw [show 2 * Real.sqrt 2 * B * ‖u‖ * Real.sqrt (2 * L) =
        2 * ‖u‖ * B * (Real.sqrt 2 * Real.sqrt (2 * L)) by ring, hrt,
      show 2 * ‖u‖ * B * (2 * Real.sqrt L) = 4 * ‖u‖ * (B * Real.sqrt L) by ring, hrtB]
  rw [hzv, hzsq, hfac] at hfen
  linarith [real_inner_le_norm (∑ t ∈ range n, g t) u, hilbertCoinWealth_ge_exp_div_sqrt hg]

/-- Loss-minimization specialization of `Optimization.hilbertCoin_regret_le`. -/
theorem hilbertCoin_loss_regret_le {ℓ : ℕ → H} {n : ℕ} (hℓ : ∀ i < n, ‖ℓ i‖ ≤ 1) (u : H) :
    ∑ t ∈ range n, ⟪ℓ t, hilbertCoinIter (fun i ↦ -ℓ i) t - u⟫_ℝ ≤ 1 + 4 * ‖u‖ * Real.sqrt
      (((n : ℝ) + 1) * Real.log (max 1 (2 * Real.sqrt 2 * ((n : ℝ) + 1) * ‖u‖))) := by
  have h := hilbertCoin_regret_le (g := fun i ↦ -ℓ i) (fun i hi ↦ by simpa using hℓ i hi) u
  refine le_trans (le_of_eq (sum_congr rfl fun t _ ↦ ?_)) h
  rw [inner_neg_left, ← inner_neg_right, neg_sub]

end HilbertCoinBetting

section CutkoskyOrabona

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Unit outward normal direction to `Ω` at `w` via `Optimization.metricProj Ω w`. -/
noncomputable def cutkoskyNormal (Ω : Set H) (w : H) : H :=
  @ite H (w = metricProj Ω w) (Classical.propDecidable _) 0
    (‖w - metricProj Ω w‖⁻¹ • (w - metricProj Ω w))

/-- Definitional unfolding lemma for `Optimization.cutkoskyNormal`. -/
theorem cutkoskyNormal_def (Ω : Set H) (w : H) : cutkoskyNormal Ω w =
    @ite H (w = metricProj Ω w) (Classical.propDecidable _) 0
      (‖w - metricProj Ω w‖⁻¹ • (w - metricProj Ω w)) := by rfl

/-- Vanishing of `Optimization.cutkoskyNormal` at points inside `Ω`. -/
@[simp, grind =] theorem cutkoskyNormal_of_mem {Ω : Set H} {w : H} (hw : w ∈ Ω) :
    cutkoskyNormal Ω w = 0 := by
  rw [cutkoskyNormal_def]; split_ifs with h
  · rfl
  · exact absurd (metricProj_eq_self hw).symm h

/-- Cutkosky–Orabona surrogate loss vector preserving `‖cutkoskySurrogate Ω w ℓ‖ ≤ ‖ℓ‖`. -/
noncomputable def cutkoskySurrogate (Ω : Set H) (w ℓ : H) : H :=
  ℓ - min 0 ⟪ℓ, cutkoskyNormal Ω w⟫_ℝ • cutkoskyNormal Ω w

/-- Definitional unfolding lemma for `Optimization.cutkoskySurrogate`. -/
theorem cutkoskySurrogate_def (Ω : Set H) (w ℓ : H) :
    cutkoskySurrogate Ω w ℓ =
      ℓ - min 0 ⟪ℓ, cutkoskyNormal Ω w⟫_ℝ • cutkoskyNormal Ω w := by rfl

/-- Identity reduction of `Optimization.cutkoskySurrogate` at points inside `Ω`. -/
@[simp, grind =] theorem cutkoskySurrogate_of_mem {Ω : Set H} {w : H} (hw : w ∈ Ω) (ℓ : H) :
    cutkoskySurrogate Ω w ℓ = ℓ := by simp [cutkoskySurrogate_def, cutkoskyNormal_of_mem hw]

/-- Norm non-expansion `‖cutkoskySurrogate Ω w ℓ‖ ≤ ‖ℓ‖`. -/
theorem norm_cutkoskySurrogate_le (Ω : Set H) (w ℓ : H) :
    ‖cutkoskySurrogate Ω w ℓ‖ ≤ ‖ℓ‖ := by
  rw [cutkoskySurrogate_def]; by_cases h : w = metricProj Ω w
  · rw [show cutkoskyNormal Ω w = 0 from by
      rw [cutkoskyNormal_def]; split_ifs; rfl]
    simp
  · have hnorm : ‖cutkoskyNormal Ω w‖ = 1 := by
      rw [cutkoskyNormal_def]; split_ifs
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))]
    rcases le_total 0 ⟪ℓ, cutkoskyNormal Ω w⟫_ℝ with hnn | hnp
    · rw [min_eq_left hnn, zero_smul, sub_zero]
    · rw [min_eq_right hnp]
      have hsq : ‖ℓ‖ ^ 2 = ‖ℓ - ⟪ℓ, cutkoskyNormal Ω w⟫_ℝ • cutkoskyNormal Ω w‖ ^ 2 +
          ⟪ℓ, cutkoskyNormal Ω w⟫_ℝ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hnorm, mul_one,
          sq_abs]; ring
      nlinarith [sq_nonneg ⟪ℓ, cutkoskyNormal Ω w⟫_ℝ, norm_nonneg ℓ,
        norm_nonneg (ℓ - ⟪ℓ, cutkoskyNormal Ω w⟫_ℝ • cutkoskyNormal Ω w)]

/-- **Cutkosky–Orabona surrogate inequality**: `⟪ℓ, metricProj Ω w - y⟫ ≤ ⟪σ_Ω(w, ℓ), w - y⟫`. -/
theorem inner_cutkoskySurrogate_le {Ω : Set H} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {y : H} (hy : y ∈ Ω) (w ℓ : H) :
    ⟪ℓ, metricProj Ω w - y⟫_ℝ ≤ ⟪cutkoskySurrogate Ω w ℓ, w - y⟫_ℝ := by
  by_cases h : w = metricProj Ω w
  · rw [cutkoskySurrogate_def, show cutkoskyNormal Ω w = 0 from by
      rw [cutkoskyNormal_def]; split_ifs; rfl,
      inner_zero_right, min_self, zero_smul, sub_zero, ← h]
  · set p := metricProj Ω w; set v := w - p
    have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have hn_eq : cutkoskyNormal Ω w = ‖v‖⁻¹ • v := by
      rw [cutkoskyNormal_def]; split_ifs with hc
      · exact absurd hc h
      · rfl
    have hvi : 0 ≤ ⟪v, p - y⟫_ℝ := by
      have h0 := inner_sub_metricProj_le_zero ⟨y, hy⟩ hclosed hconv w hy
      rw [show y - p = -(p - y) by abel, inner_neg_right] at h0; linarith
    have hn_lower : ‖v‖ ≤ ⟪cutkoskyNormal Ω w, w - y⟫_ℝ := by
      rw [show w - y = v + (p - y) by dsimp [v]; abel, hn_eq, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        show ‖v‖⁻¹ * ‖v‖ ^ 2 = ‖v‖ by field_simp [hv_norm.ne']]
      linarith [mul_nonneg (inv_nonneg.mpr hv_norm.le) hvi]
    have hv_inner : ⟪ℓ, v⟫_ℝ = ‖v‖ * ⟪ℓ, cutkoskyNormal Ω w⟫_ℝ := by
      rw [hn_eq, real_inner_smul_right]; field_simp [hv_norm.ne']
    rw [cutkoskySurrogate_def, inner_sub_left, real_inner_smul_left,
      show ⟪ℓ, p - y⟫_ℝ = ⟪ℓ, w - y⟫_ℝ - ⟪ℓ, v⟫_ℝ by
        rw [← inner_sub_right]; congr 1; dsimp [v]; abel]
    rcases le_total 0 ⟪ℓ, cutkoskyNormal Ω w⟫_ℝ with hnn | hnp
    · rw [min_eq_left hnn, zero_mul, sub_zero, hv_inner]; linarith [mul_nonneg hv_norm.le hnn]
    · rw [min_eq_right hnp, hv_inner]; nlinarith [mul_le_mul_of_nonpos_left hn_lower hnp]

/-- Causal `(wealth, surrogate_sum)` pair state for the Cutkosky–Orabona reduction onto `Ω`. -/
noncomputable def constrainedCoinPairs (Ω : Set H) (ℓ : ℕ → H) : ℕ → ℝ × H
  | 0 => (1, 0)
  | t + 1 =>
    let p := constrainedCoinPairs Ω ℓ t
    let w := -(p.1 / (4 * ((t : ℝ) + 1))) • p.2
    let g := cutkoskySurrogate Ω w (ℓ t)
    (p.1 - ⟪g, w⟫_ℝ, p.2 + g)

/-- Definitional unfolding lemma for `Optimization.constrainedCoinPairs`. -/
theorem constrainedCoinPairs_def (Ω : Set H) (ℓ : ℕ → H) (t : ℕ) :
    constrainedCoinPairs Ω ℓ t = match t with
      | 0 => (1, 0)
      | k + 1 =>
        let p := constrainedCoinPairs Ω ℓ k
        let w := -(p.1 / (4 * ((k : ℝ) + 1))) • p.2
        let g := cutkoskySurrogate Ω w (ℓ k)
        (p.1 - ⟪g, w⟫_ℝ, p.2 + g) := by
  cases t <;> rfl

/-- Initial pair state at `t = 0` for `Optimization.constrainedCoinPairs`. -/
@[simp, grind =] theorem constrainedCoinPairs_zero (Ω : Set H) (ℓ : ℕ → H) :
    constrainedCoinPairs Ω ℓ 0 = (1, 0) := by rfl

/-- Recursive step for `Optimization.constrainedCoinPairs`. -/
@[simp, grind =] theorem constrainedCoinPairs_succ (Ω : Set H) (ℓ : ℕ → H) (t : ℕ) :
    constrainedCoinPairs Ω ℓ (t + 1) = let p := constrainedCoinPairs Ω ℓ t
      let w := -(p.1 / (4 * ((t : ℝ) + 1))) • p.2
      let g := cutkoskySurrogate Ω w (ℓ t); (p.1 - ⟪g, w⟫_ℝ, p.2 + g) := by rfl

/-- Surrogate gradient at time `t` for the Cutkosky–Orabona constrained reduction on `Ω`. -/
noncomputable def constrainedCoinSurrogate (Ω : Set H) (ℓ : ℕ → H) (t : ℕ) : H :=
  let p := constrainedCoinPairs Ω ℓ t
  cutkoskySurrogate Ω (-(p.1 / (4 * ((t : ℝ) + 1))) • p.2) (ℓ t)

/-- Definitional unfolding lemma for `Optimization.constrainedCoinSurrogate`. -/
theorem constrainedCoinSurrogate_def (Ω : Set H) (ℓ : ℕ → H) (t : ℕ) :
    constrainedCoinSurrogate Ω ℓ t = let p := constrainedCoinPairs Ω ℓ t
      cutkoskySurrogate Ω (-(p.1 / (4 * ((t : ℝ) + 1))) • p.2) (ℓ t) := by rfl

/-- Initial surrogate gradient at `t = 0` for `Optimization.constrainedCoinSurrogate`. -/
@[simp, grind =] theorem constrainedCoinSurrogate_zero (Ω : Set H) (ℓ : ℕ → H) :
    constrainedCoinSurrogate Ω ℓ 0 = cutkoskySurrogate Ω 0 (ℓ 0) := by
  simp [constrainedCoinSurrogate_def]

/-- Unconstrained Hilbert coin-betting iterate driven by the Cutkosky–Orabona surrogate vectors. -/
noncomputable def constrainedCoinUnconstrained (Ω : Set H) (ℓ : ℕ → H) (t : ℕ) : H :=
  hilbertCoinIter (fun i ↦ -(constrainedCoinSurrogate Ω ℓ i)) t

/-- Definitional unfolding lemma for `Optimization.constrainedCoinUnconstrained`. -/
theorem constrainedCoinUnconstrained_def (Ω : Set H) (ℓ : ℕ → H) (t : ℕ) :
    constrainedCoinUnconstrained Ω ℓ t =
      hilbertCoinIter (fun i ↦ -(constrainedCoinSurrogate Ω ℓ i)) t := by rfl

/-- Constrained Hilbert coin-betting iterate projected onto `Ω`. -/
noncomputable def constrainedCoinIter (Ω : Set H) (ℓ : ℕ → H) (t : ℕ) : H :=
  metricProj Ω (constrainedCoinUnconstrained Ω ℓ t)

/-- Definitional unfolding lemma for `Optimization.constrainedCoinIter`. -/
theorem constrainedCoinIter_def (Ω : Set H) (ℓ : ℕ → H) (t : ℕ) :
    constrainedCoinIter Ω ℓ t = metricProj Ω (constrainedCoinUnconstrained Ω ℓ t) := by rfl

/-- Initial unconstrained iterate at `t = 0`. -/
@[simp, grind =] theorem constrainedCoinUnconstrained_zero (Ω : Set H) (ℓ : ℕ → H) :
    constrainedCoinUnconstrained Ω ℓ 0 = 0 := by
  rw [constrainedCoinUnconstrained_def]; exact hilbertCoinIter_zero _

/-- Initial constrained iterate at `t = 0` equals `Optimization.metricProj Ω 0`. -/
@[simp, grind =] theorem constrainedCoinIter_zero (Ω : Set H) (ℓ : ℕ → H) :
    constrainedCoinIter Ω ℓ 0 = metricProj Ω 0 := by
  simp [constrainedCoinIter_def]

/-- Feasibility of all constrained coin-betting iterates inside `Ω`. -/
theorem constrainedCoinIter_mem {Ω : Set H} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) (ℓ : ℕ → H) (t : ℕ) : constrainedCoinIter Ω ℓ t ∈ Ω := by
  rw [constrainedCoinIter_def]; exact metricProj_mem hne hclosed hconv _

private lemma constrainedCoinPairs_eq (Ω : Set H) (ℓ : ℕ → H) (t : ℕ) :
    constrainedCoinPairs Ω ℓ t =
      (hilbertCoinWealth (fun i ↦ -(constrainedCoinSurrogate Ω ℓ i)) t,
        ∑ i ∈ range t, constrainedCoinSurrogate Ω ℓ i) := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [constrainedCoinPairs_succ, ih]; dsimp only
    have hw : -(hilbertCoinWealth (fun i ↦ -constrainedCoinSurrogate Ω ℓ i) k /
          (4 * ((k : ℝ) + 1))) • ∑ i ∈ range k, constrainedCoinSurrogate Ω ℓ i =
        hilbertCoinIter (fun i ↦ -constrainedCoinSurrogate Ω ℓ i) k := by
      rw [neg_smul, hilbertCoinIter_def, sum_neg_distrib, smul_neg]
    have hg : cutkoskySurrogate Ω
        (-(hilbertCoinWealth (fun i ↦ -constrainedCoinSurrogate Ω ℓ i) k /
          (4 * ((k : ℝ) + 1))) • ∑ i ∈ range k, constrainedCoinSurrogate Ω ℓ i) (ℓ k) =
        constrainedCoinSurrogate Ω ℓ k := by
      conv_rhs => rw [constrainedCoinSurrogate_def, ih]; dsimp only
    rw [hilbertCoinWealth_succ, sum_range_succ, hg, hw, inner_neg_left, sub_eq_add_neg]

/-- **Cutkosky–Orabona constrained Hilbert-space coin-betting `O(R √(n log n))` regret bound**. -/
theorem constrainedCoin_regret_le {Ω : Set H} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {R : ℝ} (hbd : Ω ⊆ Metric.closedBall (0 : H) R) (ℓ : ℕ → H) {n : ℕ}
    (hℓ : ∀ t < n, ‖ℓ t‖ ≤ 1) {u : H} (hu : u ∈ Ω) :
    ∑ t ∈ range n, ⟪ℓ t, constrainedCoinIter Ω ℓ t - u⟫_ℝ ≤ 1 + 4 * R * Real.sqrt
      (((n : ℝ) + 1) * Real.log (max 1 (2 * Real.sqrt 2 * ((n : ℝ) + 1) * R))) := by
  have huR : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hbd hu
  have hR : 0 ≤ R := (norm_nonneg u).trans huR
  have hsum_le : ∑ t ∈ range n, ⟪ℓ t, constrainedCoinIter Ω ℓ t - u⟫_ℝ ≤ ∑ t ∈ range n,
      ⟪constrainedCoinSurrogate Ω ℓ t, constrainedCoinUnconstrained Ω ℓ t - u⟫_ℝ := by
    refine sum_le_sum fun t _ ↦ ?_
    have heq : constrainedCoinSurrogate Ω ℓ t =
        cutkoskySurrogate Ω (constrainedCoinUnconstrained Ω ℓ t) (ℓ t) := by
      conv_lhs => rw [constrainedCoinSurrogate_def, constrainedCoinPairs_eq]; dsimp only
      rw [constrainedCoinUnconstrained, hilbertCoinIter_def, sum_neg_distrib, smul_neg, neg_smul]
    rw [constrainedCoinIter_def, heq]; exact inner_cutkoskySurrogate_le hclosed hconv hu _ _
  have hsurr_norm : ∀ t < n, ‖constrainedCoinSurrogate Ω ℓ t‖ ≤ 1 := fun t ht ↦
    (norm_cutkoskySurrogate_le _ _ _).trans (hℓ t ht)
  have hunc := hilbertCoin_loss_regret_le hsurr_norm u
  have hmono : 4 * ‖u‖ * Real.sqrt (((n : ℝ) + 1) *
        Real.log (max 1 (2 * Real.sqrt 2 * ((n : ℝ) + 1) * ‖u‖))) ≤ 4 * R * Real.sqrt
      (((n : ℝ) + 1) * Real.log (max 1 (2 * Real.sqrt 2 * ((n : ℝ) + 1) * R))) := by gcongr
  exact hsum_le.trans (hunc.trans (by linarith))

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  rw [show Real.log x = 2 * Real.log (Real.sqrt x) by
    rw [Real.sqrt_eq_rpow, Real.log_rpow hx]; ring]
  linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)]

/-- Vanishing normalized regret `R_n / n → 0` for Cutkosky–Orabona constrained coin-betting. -/
theorem tendsto_constrainedCoin_regret_div_zero (R : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 + 4 * R * Real.sqrt
      (((n : ℝ) + 1) * Real.log (max 1 (2 * Real.sqrt 2 * ((n : ℝ) + 1) * R)))) / (n : ℝ))
      atTop (𝓝 0) := by
  let a : ℝ := max 1 (2 * Real.sqrt 2 * R)
  have ha : 1 ≤ a := le_max_left _ _; have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  let C : ℝ := 4 * |R| * Real.sqrt (4 * Real.sqrt 2 * Real.sqrt a)
  have hbound : ∀ᶠ n : ℕ in atTop, ‖(1 + 4 * R * Real.sqrt (((n : ℝ) + 1) *
      Real.log (max 1 (2 * Real.sqrt 2 * ((n : ℝ) + 1) * R)))) / (n : ℝ)‖ ≤
      (1 : ℝ) / (n : ℝ) + C / Real.sqrt (Real.sqrt (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    let L := Real.log (max 1 (2 * Real.sqrt 2 * ((n : ℝ) + 1) * R))
    have hlog_nn : 0 ≤ L := Real.log_nonneg (le_max_left 1 _)
    have hmax_le : max 1 (2 * Real.sqrt 2 * ((n : ℝ) + 1) * R) ≤ a * ((n : ℝ) + 1) :=
      max_le (one_le_mul_of_one_le_of_one_le ha (by linarith))
        (by rw [show 2 * Real.sqrt 2 * ((n : ℝ) + 1) * R = (2 * Real.sqrt 2 * R) * ((n : ℝ) + 1)
              by ring]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hprod_le : ((n : ℝ) + 1) * L ≤
        4 * Real.sqrt 2 * Real.sqrt a * (n : ℝ) * Real.sqrt (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left ((Real.log_le_log (lt_of_lt_of_le zero_lt_one
        (le_max_left _ _)) hmax_le).trans (log_le_two_sqrt (by positivity)))
        (by positivity : 0 ≤ (n : ℝ) + 1)
      rw [show ((n : ℝ) + 1) * (2 * Real.sqrt (a * ((n : ℝ) + 1))) =
          2 * Real.sqrt a * ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) by
        rw [Real.sqrt_mul ha_pos.le]; ring] at h1
      have hrt2 : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_mul zero_le_two]; exact Real.sqrt_le_sqrt (by linarith)
      have h2 : 2 * Real.sqrt a * ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) ≤
          2 * Real.sqrt a * (2 * (n : ℝ)) * (Real.sqrt 2 * Real.sqrt (n : ℝ)) := by gcongr; linarith
      exact h1.trans (h2.trans_eq (by ring))
    have hsqrt_div : Real.sqrt (((n : ℝ) + 1) * L) / (n : ℝ) ≤
        Real.sqrt (4 * Real.sqrt 2 * Real.sqrt a) / Real.sqrt (Real.sqrt (n : ℝ)) := by
      rw [show Real.sqrt (((n : ℝ) + 1) * L) / (n : ℝ) =
          Real.sqrt ((((n : ℝ) + 1) * L) / (n : ℝ) ^ 2) by
        rw [Real.sqrt_div (mul_nonneg (by positivity) hlog_nn), Real.sqrt_sq hn_pos.le],
        ← Real.sqrt_div (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hn_pos)]
      calc (((n : ℝ) + 1) * L) * Real.sqrt (n : ℝ) ≤
            (4 * Real.sqrt 2 * Real.sqrt a * (n : ℝ) * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_right hprod_le (Real.sqrt_nonneg _)
        _ = 4 * Real.sqrt 2 * Real.sqrt a * (n : ℝ) ^ 2 := by
            rw [mul_assoc (4 * Real.sqrt 2 * Real.sqrt a * (n : ℝ)),
              Real.mul_self_sqrt hn_pos.le]; ring
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hn_pos]
    have hnum_abs : |1 + 4 * R * Real.sqrt (((n : ℝ) + 1) * L)| ≤
        1 + 4 * |R| * Real.sqrt (((n : ℝ) + 1) * L) := (abs_add_le 1 _).trans (by
      rw [abs_one, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_nonneg (Real.sqrt_nonneg _)])
    have hmul_le := mul_le_mul_of_nonneg_left hsqrt_div (show 0 ≤ 4 * |R| by positivity)
    linarith [div_le_div_of_nonneg_right hnum_abs hn_pos.le,
      show (1 + 4 * |R| * Real.sqrt (((n : ℝ) + 1) * L)) / (n : ℝ) =
        1 / (n : ℝ) + 4 * |R| * (Real.sqrt (((n : ℝ) + 1) * L) / (n : ℝ)) by ring,
      show 4 * |R| * (Real.sqrt (4 * Real.sqrt 2 * Real.sqrt a) / Real.sqrt (Real.sqrt (n : ℝ))) =
        C / Real.sqrt (Real.sqrt (n : ℝ)) by dsimp [C]; ring]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound (by
      simpa [div_eq_mul_inv, one_div] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).add
          (((Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
            tendsto_natCast_atTop_atTop)).inv_tendsto_atTop).const_mul C)))

end CutkoskyOrabona

section KTGammaPotential

/-- Krichevsky–Trofimov continuous Gamma potential
`ktGammaPotential t x = (2 ^ t / (π * t!)) * Γ((t + 1 + x) / 2) * Γ((t + 1 - x) / 2)`. -/
noncomputable def ktGammaPotential (t : ℕ) (x : ℝ) : ℝ :=
  (2 ^ t / (Real.pi * (t ! : ℝ))) * Real.Gamma ((t + 1 + x) / 2) * Real.Gamma ((t + 1 - x) / 2)

/-- Definitional unfolding lemma for `Optimization.ktGammaPotential`. -/
theorem ktGammaPotential_def (t : ℕ) (x : ℝ) : ktGammaPotential t x =
    (2 ^ t / (Real.pi * (t ! : ℝ))) * Real.Gamma ((t + 1 + x) / 2) *
      Real.Gamma ((t + 1 - x) / 2) := by rfl

/-- Normalization `ktGammaPotential 0 0 = 1`. -/
@[simp, grind =] theorem ktGammaPotential_zero_zero : ktGammaPotential 0 0 = 1 := by
  rw [ktGammaPotential_def]; simp only [pow_zero, Nat.cast_zero, Nat.factorial_zero, Nat.cast_one,
    mul_one, zero_add, add_zero, sub_zero, one_div]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, Real.Gamma_one_half_eq, mul_assoc,
    Real.mul_self_sqrt Real.pi_pos.le]; field_simp [Real.pi_ne_zero]

/-- Evenness `ktGammaPotential t (-x) = ktGammaPotential t x`. -/
theorem ktGammaPotential_symm (t : ℕ) (x : ℝ) :
    ktGammaPotential t (-x) = ktGammaPotential t x := by
  rw [ktGammaPotential_def, ktGammaPotential_def, show (t + 1 + -x) = (t + 1 - x) by ring,
    show (t + 1 - -x) = (t + 1 + x) by ring]; ring

/-- Strict positivity of `ktGammaPotential t x` for `|x| < t + 1`. -/
theorem ktGammaPotential_pos (t : ℕ) {x : ℝ} (hx : |x| < (t : ℝ) + 1) :
    0 < ktGammaPotential t x := by
  rw [ktGammaPotential_def]; exact mul_pos (mul_pos (div_pos (by positivity)
    (mul_pos Real.pi_pos (by positivity))) (Real.Gamma_pos_of_pos (by linarith [(abs_lt.mp hx).1])))
    (Real.Gamma_pos_of_pos (by linarith [(abs_lt.mp hx).2]))

/-- **Exact KT Gamma potential betting-fraction identity**: for `0 < t` and `|x| < t`,
`(Φ_t(x + 1) - Φ_t(x - 1)) / (Φ_t(x + 1) + Φ_t(x - 1)) = x / t`. -/
theorem ktGammaPotential_betFraction_eq {t : ℕ} (ht : 0 < t) {x : ℝ} (hx : |x| < (t : ℝ)) :
    (ktGammaPotential t (x + 1) - ktGammaPotential t (x - 1)) /
      (ktGammaPotential t (x + 1) + ktGammaPotential t (x - 1)) = x / (t : ℝ) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hxp : 0 < ((t : ℝ) + x) / 2 := by linarith [(abs_lt.mp hx).1]
  have hxm : 0 < ((t : ℝ) - x) / 2 := by linarith [(abs_lt.mp hx).2]
  let G : ℝ := (2 ^ t / (Real.pi * (t ! : ℝ))) *
      Real.Gamma (((t : ℝ) + x) / 2) * Real.Gamma (((t : ℝ) - x) / 2)
  have hG_pos : 0 < G := mul_pos (mul_pos (div_pos (by positivity)
    (mul_pos Real.pi_pos (by positivity))) (Real.Gamma_pos_of_pos hxp)) (Real.Gamma_pos_of_pos hxm)
  rw [show ktGammaPotential t (x + 1) = G * (((t : ℝ) + x) / 2) by
        rw [ktGammaPotential_def, show ((t : ℝ) + 1 + (x + 1)) / 2 = ((t : ℝ) + x) / 2 + 1 by ring,
          Real.Gamma_add_one hxp.ne',
          show ((t : ℝ) + 1 - (x + 1)) / 2 = ((t : ℝ) - x) / 2 by ring]
        dsimp [G]; ring,
      show ktGammaPotential t (x - 1) = G * (((t : ℝ) - x) / 2) by
        rw [ktGammaPotential_def, show ((t : ℝ) + 1 - (x - 1)) / 2 = ((t : ℝ) - x) / 2 + 1 by ring,
          Real.Gamma_add_one hxm.ne',
          show ((t : ℝ) + 1 + (x - 1)) / 2 = ((t : ℝ) + x) / 2 by ring]
        dsimp [G]; ring]
  field_simp [hG_pos.ne', ht_pos.ne']; ring

private lemma two_pow_mul_ktWeight_eq_ktGammaPotential (k m : ℕ) :
    2 ^ (k + m) * ProbabilityTheory.ktWeight k m =
      ktGammaPotential (k + m) ((k : ℝ) - (m : ℝ)) := by
  have heq : (2 : ℝ) ^ (k + m) * ProbabilityTheory.ktWeight k m =
      (2 ^ (k + m) / (Real.pi * ((k + m)! : ℝ))) *
        Real.Gamma ((k : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) := by
    induction k generalizing m with
    | zero =>
      induction m with
      | zero =>
        rw [zero_add, pow_zero, one_mul, ProbabilityTheory.ktWeight_zero_zero, Nat.factorial_zero,
          Nat.cast_zero, zero_add, Nat.cast_one, mul_one, Real.Gamma_one_half_eq]
        field_simp [Real.pi_ne_zero]; rw [Real.sq_sqrt Real.pi_pos.le]
      | succ j ih =>
        rw [show (2 : ℝ) ^ (0 + (j + 1)) * ProbabilityTheory.ktWeight 0 (j + 1) =
            ((2 * (j : ℝ) + 1) / ((j : ℝ) + 1)) *
              ((2 : ℝ) ^ (0 + j) * ProbabilityTheory.ktWeight 0 j)
          by rw [zero_add, zero_add, ProbabilityTheory.ktWeight_succ_right, Nat.cast_zero, zero_add,
            pow_succ]; field_simp, ih, zero_add, zero_add, Nat.cast_add, Nat.cast_one,
          add_assoc (j : ℝ) 1 (1 / 2), add_comm (1 : ℝ) (1 / 2), ← add_assoc (j : ℝ),
          Real.Gamma_add_one (by positivity : (j : ℝ) + 1 / 2 ≠ 0), Nat.factorial_succ, pow_succ]
        push_cast; field_simp
    | succ i ih =>
      rw [show (2 : ℝ) ^ (i + 1 + m) * ProbabilityTheory.ktWeight (i + 1) m =
            ((2 * (i : ℝ) + 1) / ((i : ℝ) + m + 1)) *
              ((2 : ℝ) ^ (i + m) * ProbabilityTheory.ktWeight i m)
          by rw [ProbabilityTheory.ktWeight_succ_left, show i + 1 + m = (i + m) + 1 by omega,
               pow_succ]; field_simp,
        ih m, show i + 1 + m = (i + m) + 1 by omega, Nat.cast_add, Nat.cast_one,
        add_assoc (i : ℝ) 1 (1 / 2), add_comm (1 : ℝ) (1 / 2), ← add_assoc (i : ℝ),
        Real.Gamma_add_one (by positivity : (i : ℝ) + 1 / 2 ≠ 0), Nat.factorial_succ, pow_succ]
      push_cast; field_simp
  rw [heq, ktGammaPotential_def]; congr 2 <;> [congr 1; congr 1] <;> push_cast <;> ring

private lemma ktDenominator_and_ktNumerator_binary {c : ℕ → ℝ} {t : ℕ}
    (hc : ∀ i < t, c i = 1 ∨ c i = -1) : let S := (range t).filter (fun i ↦ c i = 1)
    ProbabilityTheory.ktDenominator 1 1 c t / Real.pi =
        2 ^ t * ProbabilityTheory.ktWeight S.card (t - S.card) ∧
      ProbabilityTheory.ktNumerator 1 1 c t / Real.pi =
        2 ^ t * ProbabilityTheory.ktWeight (S.card + 1) (t - S.card) ∧
      ∑ i ∈ range t, c i = (S.card : ℝ) - ((t - S.card : ℕ) : ℝ) := by
  classical
  intro S; have hS_sub : S ⊆ range t := filter_subset _ _
  have hterm_zero : ∀ s ∈ (range t).powerset, s ≠ S →
      (∏ i ∈ s, (1 + c i / 1)) * (∏ i ∈ range t \ s, (1 - c i / 1)) = 0 := by
    intro s hs hne; have hs_sub := mem_powerset.mp hs
    by_cases hsub : s ⊆ S
    · obtain ⟨i, hiS, his⟩ :=
        Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      rw [prod_eq_zero (Finset.mem_sdiff.mpr ⟨hS_sub hiS, his⟩)
          (by simp [(Finset.mem_filter.mp hiS).2]), mul_zero]
    · obtain ⟨i, his, hiS⟩ := Finset.not_subset.mp hsub; have hit := mem_range.mp (hs_sub his)
      rw [prod_eq_zero his (by simp [(hc i hit).resolve_left fun h1 ↦
        hiS (Finset.mem_filter.mpr ⟨mem_range.mpr hit, h1⟩)]), zero_mul]
  have hS_prod : (∏ i ∈ S, (1 + c i / 1)) * (∏ i ∈ range t \ S, (1 - c i / 1)) = 2 ^ t := by
    have h1 : ∏ i ∈ S, (1 + c i / 1) = (2 : ℝ) ^ S.card := by
      rw [← prod_const]
      exact prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]; norm_num
    have h2 : ∏ i ∈ range t \ S, (1 - c i / 1) = (2 : ℝ) ^ (range t \ S).card := by
      rw [← prod_const]; refine prod_congr rfl fun i hi ↦ ?_; have hi' := Finset.mem_sdiff.mp hi
      rw [(hc i (mem_range.mp hi'.1)).resolve_left fun h1' ↦
        hi'.2 (Finset.mem_filter.mpr ⟨hi'.1, h1'⟩)]; norm_num
    rw [h1, h2, Finset.card_sdiff_of_subset hS_sub, card_range, ← pow_add,
      Nat.add_sub_cancel' (by simpa using Finset.card_le_card hS_sub)]
  refine ⟨?_, ?_, ?_⟩
  · rw [ProbabilityTheory.ktDenominator_eq_sum_ktWeight, mul_div_cancel_left₀ _ Real.pi_ne_zero,
      sum_eq_single S (fun s hs hne ↦ by rw [hterm_zero s hs hne, zero_mul])
        (fun h ↦ (h (mem_powerset.mpr hS_sub)).elim), hS_prod]
  · rw [ProbabilityTheory.ktNumerator_eq_sum_ktWeight, mul_div_cancel_left₀ _ Real.pi_ne_zero,
      sum_eq_single S (fun s hs hne ↦ by rw [hterm_zero s hs hne, zero_mul])
        (fun h ↦ (h (mem_powerset.mpr hS_sub)).elim), hS_prod]
  · have h1 : ∑ i ∈ S, c i = (S.card : ℝ) := by
      rw [← nsmul_one, ← sum_const]; exact sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
    have h2 : ∑ i ∈ range t \ S, c i = -((range t \ S).card : ℝ) := by
      rw [← nsmul_one, ← sum_const, ← sum_neg_distrib]; exact sum_congr rfl fun i hi ↦
        (hc i (mem_range.mp (Finset.mem_sdiff.mp hi).1)).resolve_left fun h1' ↦
          (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, h1'⟩)
    rw [← sum_sdiff hS_sub, h1, h2, Finset.card_sdiff_of_subset hS_sub, card_range]; ring

/-- Bridge between `ProbabilityTheory.ktDenominator` and `ktGammaPotential` for binary coins. -/
theorem ktDenominator_div_pi_eq_ktGammaPotential {c : ℕ → ℝ} {t : ℕ}
    (hc : ∀ i < t, c i = 1 ∨ c i = -1) :
    ProbabilityTheory.ktDenominator 1 1 c t / Real.pi =
      ktGammaPotential t (∑ i ∈ range t, c i) := by
  classical
  let S := (range t).filter (fun i ↦ c i = 1)
  have hk_le : S.card ≤ t := by
    simpa using Finset.card_le_card (filter_subset (fun i ↦ c i = 1) (range t))
  obtain ⟨hden, _, hsum⟩ := ktDenominator_and_ktNumerator_binary hc
  have hbridge := two_pow_mul_ktWeight_eq_ktGammaPotential S.card (t - S.card)
  rw [Nat.add_sub_cancel' hk_le, ← hsum] at hbridge; exact hden.trans hbridge

/-- Exact bridge between `ProbabilityTheory.ktBetFraction` and the `ktGammaPotential` ratio. -/
theorem ktBetFraction_eq_ktGammaPotential_ratio {c : ℕ → ℝ} {t : ℕ}
    (hc : ∀ i < t, c i = 1 ∨ c i = -1) : ProbabilityTheory.ktBetFraction 1 1 c t =
      (((ktGammaPotential (t + 1) (∑ i ∈ range t, c i + 1) -
          ktGammaPotential (t + 1) (∑ i ∈ range t, c i - 1)) /
        (ktGammaPotential (t + 1) (∑ i ∈ range t, c i + 1) +
          ktGammaPotential (t + 1) (∑ i ∈ range t, c i - 1)) : ℝ) : EReal) := by
  classical
  let S := (range t).filter (fun i ↦ c i = 1)
  have hk_le : S.card ≤ t := by
    simpa using Finset.card_le_card (filter_subset (fun i ↦ c i = 1) (range t))
  obtain ⟨hden, hnum, hsum⟩ := ktDenominator_and_ktNumerator_binary hc
  have hwt_ne := (ProbabilityTheory.ktWeight_pos S.card (t - S.card)).ne'
  have hprob : ProbabilityTheory.ktMixtureProb 1 1 c t =
      (2 * (S.card : ℝ) + 1) / (2 * ((t : ℝ) + 1)) := by
    rw [ProbabilityTheory.ktMixtureProb_def, ← div_div_div_cancel_right₀ Real.pi_ne_zero
      (ProbabilityTheory.ktNumerator 1 1 c t) (ProbabilityTheory.ktDenominator 1 1 c t),
      hnum, hden, ProbabilityTheory.ktWeight_succ_left]
    have hk_eq : (S.card : ℝ) + ((t - S.card : ℕ) : ℝ) = (t : ℝ) := by
      rw [Nat.cast_sub hk_le]; ring
    dsimp [S] at hwt_ne ⊢; field_simp [hwt_ne]
    rw [show (S.card : ℝ) + ((t - S.card : ℕ) : ℝ) = (t : ℝ) from hk_eq]
  have hbet : ProbabilityTheory.ktBetFraction 1 1 c t =
      (((∑ i ∈ range t, c i) / ((t : ℝ) + 1) : ℝ) : EReal) := by
    rw [ProbabilityTheory.ktBetFraction_of_ne_zero one_ne_zero one_ne_zero, hprob, hsum,
      Nat.cast_sub hk_le]; congr 1; field_simp [(by positivity : (t : ℝ) + 1 ≠ 0)]; ring
  have habs : |∑ i ∈ range t, c i| < ((t + 1 : ℕ) : ℝ) := by
    have hbd : |∑ i ∈ range t, c i| ≤ (t : ℝ) := by
      rw [hsum, Nat.cast_sub hk_le, abs_le]; constructor <;> linarith
        [(by exact_mod_cast hk_le : (S.card : ℝ) ≤ (t : ℝ)),
          (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]
    push_cast; linarith
  rw [hbet, ktGammaPotential_betFraction_eq (Nat.succ_pos t) habs]; push_cast; rfl

end KTGammaPotential

section Witnesses

private lemma norm_fin2_unit {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ‖WithLp.toLp 2 ![a, b]‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 ![a, b]‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simpa using h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b])]

/-- Positive constrained Hilbert coin-betting witness on
`closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 2)`. -/
theorem constrainedCoin_closedBall_finTwo_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let ℓ : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 0]
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 0]
    u ∈ Ω ∧ (∀ t, ‖ℓ t‖ = 1) ∧ (∀ t, constrainedCoinIter Ω ℓ t ∈ Ω) ∧
      (∀ n : ℕ, ∑ t ∈ range n, ⟪ℓ t, constrainedCoinIter Ω ℓ t - u⟫_ℝ ≤ 1 + 4 * Real.sqrt
        (((n : ℝ) + 1) * Real.log (max 1 (2 * Real.sqrt 2 * ((n : ℝ) + 1))))) ∧
      Tendsto (fun n : ℕ ↦ (1 + 4 * Real.sqrt (((n : ℝ) + 1) *
        Real.log (max 1 (2 * Real.sqrt 2 * ((n : ℝ) + 1))))) / (n : ℝ)) atTop (𝓝 0) := by
  intro Ω ℓ u
  have hu : u ∈ Ω := by rw [Metric.mem_closedBall, dist_zero_right, norm_fin2_unit (by norm_num)]
  have hℓ : ∀ t, ‖ℓ t‖ = 1 := fun _ ↦ norm_fin2_unit (by norm_num)
  refine ⟨hu, hℓ, fun t ↦ constrainedCoinIter_mem ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    Metric.isClosed_closedBall (convex_closedBall 0 1) ℓ t, fun n ↦ by
      simpa using constrainedCoin_regret_le (Ω := Ω) Metric.isClosed_closedBall
        (convex_closedBall 0 1) (R := 1) Subset.rfl ℓ (fun t _ ↦ (hℓ t).le) hu (n := n),
    by simpa using tendsto_constrainedCoin_regret_div_zero 1⟩

end Witnesses

end Optimization
