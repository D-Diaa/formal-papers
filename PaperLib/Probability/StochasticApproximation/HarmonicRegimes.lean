module

public import PaperLib.Probability.StochasticApproximation.HarmonicProduct

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Critical and Superdiffusive Harmonic Step-Size Regimes

This module establishes the critical ($\lambda_i \ge 1/2$) and superdiffusive ($0 < \rho < 1/2$)
weighted-sum, Cesàro, summability, and remainder asymptotics associated with the discrete harmonic
integrating factor `ProbabilityTheory.harmonicProd` under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.tendsto_critical_exp_integral`,
  `ProbabilityTheory.tendsto_inv_log_mul_add_sum_div_of_tendsto_zero`,
  `ProbabilityTheory.exists_abs_critical_harmonicProd_sum_sub_le`,
  `ProbabilityTheory.tendsto_critical_harmonicProd_sum_of_cesaro`,
  `ProbabilityTheory.tendsto_critical_harmonicProd_rem_zero`: critical ($\lambda_i \ge 1/2$)
  exponential integral averages, Cesàro deviation bounds, and $\sqrt{n / \log n}$ remainders.
* `ProbabilityTheory.summable_inv_sq_harmonicProd_mul_of_sum_bigO`,
  `ProbabilityTheory.exists_tendsto_superdiffusive_harmonicProd_rem`: superdiffusive
  ($0 < \rho < 1/2$) inverse-square summability and $n^\rho$-scaled remainder convergence.
* `ProbabilityTheory.tendsto_critical_exp_integral_one`,
  `ProbabilityTheory.tendsto_critical_exp_integral_two`,
  `ProbabilityTheory.not_summable_inv_sq_harmonicProd_half`: critical integral witnesses at
  $a = 1, 2$ and boundary non-summability at $\rho = 1/2$.
-/

public section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Internal helpers from power-law and Stolz–Cesàro estimates -/

private lemma harmonicProd_pos_of_le {lam : ℝ} {k₀ m : ℕ} (hlam : 2 * |lam| ≤ (k₀ : ℝ) + 1)
    (hkm : k₀ ≤ m) (n : ℕ) : 0 < harmonicProd lam m n :=
  harmonicProd_pos fun j hj ↦ by
    have : (k₀ : ℝ) + 1 ≤ (j : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (hkm.trans (Finset.mem_Ico.mp hj).1) 1
    linarith [le_abs_self lam]

private lemma sum_Ico_inv_sq_le (m n : ℕ) :
    ∑ j ∈ Finset.Ico m n, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 / ((m : ℝ) + 1) := by
  rcases le_or_gt n m with hnm | hmn
  · rw [Finset.Ico_eq_empty_of_le hnm, Finset.sum_empty]; positivity
  · have htel : ∑ j ∈ Finset.Ico m n, ((1 : ℝ) / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) =
        1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
      simpa [neg_sub, Finset.sum_neg_distrib, Nat.cast_add, add_assoc, one_add_one_eq_two] using
        congrArg Neg.neg (Finset.sum_Ico_sub (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) hmn.le)
    calc
      ∑ j ∈ Finset.Ico m n, (1 : ℝ) / ((j : ℝ) + 1) ^ 2
        ≤ ∑ j ∈ Finset.Ico m n, 2 * ((1 : ℝ) / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) :=
          Finset.sum_le_sum fun j _ ↦ by
            have hj1 : 0 < (j : ℝ) + 1 := by positivity
            have hj2 : 0 < (j : ℝ) + 2 := by positivity
            rw [show (1 : ℝ) / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) =
                1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) by field_simp [hj1.ne', hj2.ne']; ring,
              mul_one_div, div_le_div_iff₀ (pow_pos hj1 2) (mul_pos hj1 hj2)]; nlinarith
      _ = 2 / ((m : ℝ) + 1) - 2 / ((n : ℝ) + 1) := by rw [← Finset.mul_sum, htel]; ring
      _ ≤ 2 / ((m : ℝ) + 1) := sub_le_self _ (by positivity)

private lemma sum_range_add_eq_sum_Ico (f : ℕ → ℝ) (m d : ℕ) :
    ∑ i ∈ Finset.range d, f (i + m) = ∑ j ∈ Finset.Ico m (d + m), f j := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.add_comm]

private lemma rpow_succ_div_le (lam : ℝ) (k n : ℕ) :
    (((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ lam ≤
      (2 : ℝ) ^ |lam| * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ lam := by
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hsplit : (((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ lam =
      (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ lam * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ lam := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp [hk1.ne', hn1.ne']
  rw [hsplit]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) lam)
  rcases le_or_gt 0 lam with h0 | h0
  · rw [abs_of_nonneg h0]
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hk1).mpr (by linarith)) h0
  · exact (Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div hk1).mpr (by linarith)) h0.le).trans
      (Real.one_le_rpow one_le_two (abs_nonneg lam))

private lemma exists_abs_harmonicProd_mul_sub_rpow {lam₁ lam₂ : ℝ} {k₀ : ℕ}
    (hk₁ : 2 * |lam₁| ≤ (k₀ : ℝ) + 1) (hk₂ : 2 * |lam₂| ≤ (k₀ : ℝ) + 1) :
    ∃ K > 0, ∀ k ≥ k₀, ∀ n > k,
      |harmonicProd lam₁ (k + 1) n * harmonicProd lam₂ (k + 1) n -
        (((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ (lam₁ + lam₂)| ≤
        K * (((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ (lam₁ + lam₂) / ((k : ℝ) + 1) := by
  obtain ⟨C₁, _, hb₁⟩ := exists_abs_harmonicProd_sub_div_rpow_le hk₁
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_abs_harmonicProd_sub_div_rpow_le hk₂
  refine ⟨C₁ * (1 + C₂) + C₂, by positivity, fun k hkk₀ n hkn ↦ ?_⟩
  set P₁ := harmonicProd lam₁ (k + 1) n; set P₂ := harmonicProd lam₂ (k + 1) n
  set A₁ := (((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ lam₁
  set A₂ := (((k : ℝ) + 2) / ((n : ℝ) + 1)) ^ lam₂
  have hP₂ : |P₂| ≤ (1 + C₂) * A₂ := by
    rw [abs_of_pos (harmonicProd_pos_of_le hk₂ (hkk₀.trans k.le_succ) n)]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hm := mul_le_mul_of_nonneg_right
      (div_le_self hC₂.le (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1)) (by positivity : 0 ≤ A₂)
    linarith [(le_abs_self _).trans (hb₂ k hkk₀ n hkn),
      show C₂ * A₂ / ((k : ℝ) + 1) = (C₂ / ((k : ℝ) + 1)) * A₂ by ring]
  rw [Real.rpow_add (by positivity) lam₁ lam₂]
  change |P₁ * P₂ - A₁ * A₂| ≤ (C₁ * (1 + C₂) + C₂) * (A₁ * A₂) / ((k : ℝ) + 1)
  calc
    |P₁ * P₂ - A₁ * A₂| = |(P₁ - A₁) * P₂ + A₁ * (P₂ - A₂)| := by ring_nf
    _ ≤ |P₁ - A₁| * |P₂| + A₁ * |P₂ - A₂| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < A₁)])
    _ ≤ (C₁ * A₁ / ((k : ℝ) + 1)) * ((1 + C₂) * A₂) + A₁ * (C₂ * A₂ / ((k : ℝ) + 1)) :=
        add_le_add (mul_le_mul (hb₁ k hkk₀ n hkn) hP₂ (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left (hb₂ k hkk₀ n hkn) (by positivity))
    _ = (C₁ * (1 + C₂) + C₂) * (A₁ * A₂) / ((k : ℝ) + 1) := by ring

private lemma tendsto_nat_div_succ : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  exact h1.congr fun n ↦ by
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    field_simp [hn1.ne']
    ring

private lemma tendsto_sum_div_rpow_of_tendsto {r L : ℝ} (hr : 0 < r) {u : ℕ → ℝ}
    (hu : Tendsto (fun n : ℕ ↦ u n / ((n : ℝ) + 1) ^ (r - 1)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, u k) / ((n : ℝ) + 1) ^ r) atTop (𝓝 (L / r)) := by
  have htop1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hb_mono : StrictMono (fun n : ℕ ↦ ((n : ℝ) + 1) ^ r) := fun m n hmn ↦
    Real.rpow_lt_rpow (by positivity) (by exact_mod_cast Nat.add_lt_add_right hmn 1) hr
  have hs_tendsto : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp htop1,
      Filter.Eventually.of_forall fun _ ↦ inv_pos.mpr (by positivity)⟩
  have hderiv : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ r) r 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := r) (Or.inl (by norm_num))
  have hslope : Tendsto
      (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ) + 1) ^ r - ((n : ℝ) + 1) ^ r) / ((n : ℝ) + 1) ^ (r - 1))
      atTop (𝓝 r) :=
    (hderiv.tendsto_slope_zero_right.comp hs_tendsto).congr fun n ↦ by
      have hn1 : 0 < (n : ℝ) + 1 := by positivity
      have hsp : ((n + 1 : ℕ) : ℝ) + 1 = ((n : ℝ) + 1) * (1 + ((n : ℝ) + 1)⁻¹) := by
        push_cast; rw [mul_add, mul_one, mul_inv_cancel₀ hn1.ne']
      simp only [Function.comp_def, zero_add, add_zero, Real.one_rpow, smul_eq_mul, inv_inv]
      rw [hsp, Real.mul_rpow hn1.le (by positivity), ← mul_sub_one, Real.rpow_sub_one hn1.ne',
        div_div_eq_mul_div, mul_assoc, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hn1 r).ne',
        mul_comm]
  have hquot : Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ) + 1) ^ r - ((n : ℝ) + 1) ^ r)⁻¹ •
      ((∑ k ∈ Finset.range (n + 1), u k) - ∑ k ∈ Finset.range n, u k)) atTop (𝓝 (L / r)) :=
    (hu.div hslope hr.ne').congr fun n ↦ by
      have hpos : 0 < ((n : ℝ) + 1) ^ (r - 1) := Real.rpow_pos_of_pos (by positivity) _
      dsimp only [Pi.div_apply]; rw [Finset.sum_range_succ, add_sub_cancel_left, smul_eq_mul,
        inv_mul_eq_div, div_div_div_cancel_right₀ hpos.ne']
  exact (Filter.tendsto_stolz_cesaro_atTop (b := fun n : ℕ ↦ ((n : ℝ) + 1) ^ r)
    (a := fun n : ℕ ↦ ∑ k ∈ Finset.range n, u k) hb_mono ((tendsto_rpow_atTop hr).comp htop1)
    hquot).congr fun _ ↦ by rw [smul_eq_mul, inv_mul_eq_div]

private lemma sum_Ico_mul_sub_eq_abel (w g : ℕ → ℝ) {k₀ n : ℕ} (h : k₀ < n) :
    ∑ k ∈ Finset.Ico k₀ n, w k * (g (k + 1) - g k) = w (n - 1) * g n - w k₀ * g k₀ +
      ∑ k ∈ Finset.Ico k₀ (n - 1), (w k - w (k + 1)) * g (k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hkm : k₀ ≤ m := Nat.lt_succ_iff.mp h; clear h; rw [Nat.add_sub_cancel]
  induction m, hkm using Nat.le_induction with
  | base => simp [mul_sub]
  | succ r hkr ih =>
    rw [Finset.sum_Ico_succ_top (hkr.trans r.le_succ), ih, Finset.sum_Ico_succ_top hkr]; ring

private lemma abs_prod_weight_diff_le {lam₁ lam₂ : ℝ} {k₀ : ℕ}
    (hk₁ : 2 * |lam₁| ≤ (k₀ : ℝ) + 1) (hk₂ : 2 * |lam₂| ≤ (k₀ : ℝ) + 1) :
    ∃ M > 0, ∀ k ≥ k₀, ∀ n > k + 1,
      |(harmonicProd lam₁ (k + 1) n / ((k : ℝ) + 1)) *
          (harmonicProd lam₂ (k + 1) n / ((k : ℝ) + 1)) -
        (harmonicProd lam₁ (k + 2) n / ((k : ℝ) + 2)) *
          (harmonicProd lam₂ (k + 2) n / ((k : ℝ) + 2))| ≤
        M * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (lam₁ + lam₂) / ((k : ℝ) + 1) ^ 3 := by
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_harmonicProd_le_div_rpow hk₁
  obtain ⟨C₂, _, hb₂⟩ := exists_harmonicProd_le_div_rpow hk₂
  obtain ⟨M₁, _, hd₁⟩ := exists_abs_harmonicProd_step_diff_le hk₁
  obtain ⟨M₂, _, hd₂⟩ := exists_abs_harmonicProd_step_diff_le hk₂
  refine ⟨M₁ * C₂ + C₁ * (2 : ℝ) ^ |lam₁| * M₂, by positivity, fun k hk n hkn ↦ ?_⟩
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  set w₁ := harmonicProd lam₁ (k + 1) n / ((k : ℝ) + 1)
  set w₂ := harmonicProd lam₂ (k + 1) n / ((k : ℝ) + 1)
  set w₁' := harmonicProd lam₁ (k + 2) n / ((k : ℝ) + 2)
  set w₂' := harmonicProd lam₂ (k + 2) n / ((k : ℝ) + 2)
  set R₁ := (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ lam₁
  set R₂ := (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ lam₂
  have hw₂ : |w₂| ≤ C₂ * R₂ / ((k : ℝ) + 1) := by
    rw [abs_of_pos (div_pos (harmonicProd_pos_of_le hk₂ (hk.trans k.le_succ) n) hk1)]
    exact div_le_div_of_nonneg_right (hb₂ k hk n (by omega)) hk1.le
  have hw₁' : |w₁'| ≤ C₁ * (2 : ℝ) ^ |lam₁| * R₁ / ((k : ℝ) + 1) := by
    rw [abs_of_pos (div_pos (harmonicProd_pos_of_le hk₁ (hk.trans (by omega)) n) (by positivity))]
    have hb := hb₁ (k + 1) (hk.trans k.le_succ) n hkn.le
    rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring] at hb
    exact div_le_div₀ (by positivity)
      (hb.trans ((mul_le_mul_of_nonneg_left (rpow_succ_div_le lam₁ k n) hC₁.le).trans_eq (by ring)))
      hk1 (by linarith)
  rw [Real.rpow_add (by positivity) lam₁ lam₂]
  change |w₁ * w₂ - w₁' * w₂'| ≤
    (M₁ * C₂ + C₁ * (2 : ℝ) ^ |lam₁| * M₂) * (R₁ * R₂) / ((k : ℝ) + 1) ^ 3
  calc
    |w₁ * w₂ - w₁' * w₂'| = |(w₁ - w₁') * w₂ + w₁' * (w₂ - w₂')| := by ring_nf
    _ ≤ |w₁ - w₁'| * |w₂| + |w₁'| * |w₂ - w₂'| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ (M₁ * R₁ / ((k : ℝ) + 1) ^ 2) * (C₂ * R₂ / ((k : ℝ) + 1)) +
          (C₁ * (2 : ℝ) ^ |lam₁| * R₁ / ((k : ℝ) + 1)) * (M₂ * R₂ / ((k : ℝ) + 1) ^ 2) :=
        add_le_add (mul_le_mul (hd₁ k hk n hkn) hw₂ (abs_nonneg _) (by positivity))
          (mul_le_mul hw₁' (hd₂ k hk n hkn) (abs_nonneg _) (by positivity))
    _ = (M₁ * C₂ + C₁ * (2 : ℝ) ^ |lam₁| * M₂) * (R₁ * R₂) / ((k : ℝ) + 1) ^ 3 := by
        field_simp [hk1.ne']

/-! ### 1. Critical-regime integral, Cesàro, and remainder limits -/

/-- Critical-regime exponential average limit: for `1 ≤ a`,
`T⁻¹ * ∫_{0}^{T} exp(-(a - 1) * u) du → if a = 1 then 1 else 0` as `T → ∞`. -/
theorem tendsto_critical_exp_integral {a : ℝ} (ha : 1 ≤ a) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ u in (0 : ℝ)..T, Real.exp (-(a - 1) * u)) atTop
      (𝓝 (if a = 1 then 1 else 0)) := by
  rcases ha.eq_or_lt with rfl | ha_gt
  · simp only [↓reduceIte, sub_self, neg_zero, zero_mul, Real.exp_zero,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    exact tendsto_const_nhds.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun _ hT ↦
      (inv_mul_cancel₀ hT.ne').symm)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha_gt.ne']
    have ha1 : 0 < a - 1 := sub_pos.mpr ha_gt
    have heval : ∀ T : ℝ, ∫ u in (0 : ℝ)..T, Real.exp (-(a - 1) * u) =
        (1 - Real.exp (-(a - 1) * T)) / (a - 1) := fun T ↦ by
      let g : ℝ → ℝ := fun u ↦ -(1 / (a - 1)) * Real.exp (-(a - 1) * u)
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) T, HasDerivAt g (Real.exp (-(a - 1) * u)) u :=
        fun u _ ↦ by
          have hlin : HasDerivAt (fun t : ℝ ↦ -(a - 1) * t) (-(a - 1)) u := by
            simpa using (hasDerivAt_id u).const_mul (-(a - 1))
          convert (hlin.exp.const_mul (-(1 / (a - 1)))) using 1; field_simp [ha1.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T)]
      dsimp [g]; simp only [mul_zero, Real.exp_zero]; ring
    have hexp : Tendsto (fun T : ℝ ↦ Real.exp (-(a - 1) * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos ha1) tendsto_id)
    have hmul_lim : Tendsto (fun T : ℝ ↦ T⁻¹ * ((1 - Real.exp (-(a - 1) * T)) / (a - 1)))
        atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.mul ((tendsto_const_nhds.sub hexp).div_const (a - 1))
    exact hmul_lim.congr fun T ↦ by rw [heval T]

private lemma log_succ_sub_bounds (k : ℕ) :
    1 / ((k : ℝ) + 2) ≤ Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) ∧
      Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  have hk2 : 0 < (k : ℝ) + 2 := by positivity
  refine ⟨?_, ?_⟩
  · have h := Real.log_le_sub_one_of_pos (div_pos hk1 hk2); rw [Real.log_div hk1.ne' hk2.ne'] at h
    have hsub : 1 - ((k : ℝ) + 1) / ((k : ℝ) + 2) = 1 / ((k : ℝ) + 2) := by
      field_simp [hk2.ne']; ring
    linarith
  · rw [← Real.log_div hk2.ne' hk1.ne']; have h := Real.log_le_sub_one_of_pos (div_pos hk2 hk1)
    have hsub : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
      field_simp [hk1.ne']; ring
    linarith

private lemma tendsto_harmonic_sum_div_log :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1))
      atTop (𝓝 1) := by
  have htel : ∀ n : ℕ, ∑ k ∈ Finset.range n, (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) =
      Real.log ((n : ℝ) + 1) := fun n ↦ by
    simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using
      Finset.sum_range_sub (fun k : ℕ ↦ Real.log ((k : ℝ) + 1)) n
  have hbounds : ∀ n : ℕ,
      Real.log ((n : ℝ) + 1) ≤ ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) ∧
      ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 + Real.log ((n : ℝ) + 1) := fun n ↦ by
    refine ⟨(htel n).symm.trans_le (Finset.sum_le_sum fun k _ ↦ (log_succ_sub_bounds k).2), ?_⟩
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_add, div_one]
      have ht : ∑ k ∈ Finset.range m, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ≤
          Real.log ((m : ℝ) + 1) := by
        rw [← htel m]; exact Finset.sum_le_sum fun k _ ↦ by
          simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using (log_succ_sub_bounds k).1
      have hlog_le : Real.log ((m : ℝ) + 1) ≤ Real.log (((m + 1 : ℕ) : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by push_cast; linarith)
      linarith
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ * Real.log ((n : ℝ) + 1))
      atTop (𝓝 1) := by
    have hdiff : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) atTop (𝓝 0) :=
      squeeze_zero' (eventually_ge_atTop 1 |>.mono fun n hn ↦
        sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr hn) (by linarith)))
        (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
          have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          rw [← Real.log_div (by positivity) hn0.ne']
          have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (n : ℝ) + 1) hn0)
          have hsub : ((n : ℝ) + 1) / (n : ℝ) - 1 = (n : ℝ)⁻¹ := by field_simp [hn0.ne']; ring
          simpa [Function.comp_def] using h1.trans_eq hsub)
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hcomb : Tendsto (fun n : ℕ ↦ 1 + (Real.log (n : ℝ))⁻¹ *
        (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (hlog_top.inv_tendsto_atTop.mul hdiff)
    refine hcomb.congr' ?_
    filter_upwards [hlog_top.eventually_gt_atTop 0] with n hn
    rw [mul_sub, inv_mul_cancel₀ hn.ne']; ring
  have hup_lim : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ * (1 + Real.log ((n : ℝ) + 1)))
      atTop (𝓝 1) := by
    simpa [mul_add] using (hlog_top.inv_tendsto_atTop.mul_const (1 : ℝ)).add hratio
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hratio hup_lim
    (hlog_top.eventually_gt_atTop 0 |>.mono fun n hn ↦
      mul_le_mul_of_nonneg_left (hbounds n).1 (inv_nonneg.mpr hn.le))
    (hlog_top.eventually_gt_atTop 0 |>.mono fun n hn ↦
      mul_le_mul_of_nonneg_left (hbounds n).2 (inv_nonneg.mpr hn.le))

/-- **Weighted logarithmic Cesàro vanishing.** If `c : ℕ → ℝ` satisfies `c m → 0`, then
`(log n)⁻¹ * (c (n - 1) + ∑_{k = 0}^{n - 1} c k / (k + 1)) → 0` as `n → ∞`. -/
theorem tendsto_inv_log_mul_add_sum_div_of_tendsto_zero {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ *
        (c (n - 1) + ∑ k ∈ Finset.range n, c k / ((k : ℝ) + 1))) atTop (𝓝 0) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ * c (n - 1)) atTop (𝓝 0) := by
    simpa using hlog_top.inv_tendsto_atTop.mul (hc.comp (tendsto_sub_atTop_nat 1))
  let w : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
  have hw_div : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, w k) atTop atTop :=
    (tendsto_harmonic_sum_div_log.pos_mul_atTop zero_lt_one hlog_top).congr'
      (hlog_top.eventually_gt_atTop 0 |>.mono fun n hn ↦ by
        dsimp [w]; rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul])
  have hprod : Tendsto (fun n : ℕ ↦
      ((Real.log (n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, w k) * Filter.rieszMean w c n) atTop (𝓝 0) := by
    have h := tendsto_harmonic_sum_div_log.mul (hc.rieszMean (fun _ ↦ by positivity) hw_div)
    simpa only [one_mul] using h
  have h2 : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ *
      ∑ k ∈ Finset.range n, c k / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    hprod.congr' (hw_div.eventually_gt_atTop 0 |>.mono fun n hn ↦ by
      rw [Filter.rieszMean_def, smul_eq_mul, mul_assoc, ← mul_assoc (∑ k ∈ Finset.range n, w k),
        mul_inv_cancel₀ hn.ne', one_mul]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [w, smul_eq_mul]; ring)
  simpa [mul_add] using h1.add h2

/-- **Quantitative critical-regime deviation bound.** For `1/2 ≤ lam₁`, `1/2 ≤ lam₂`,
`2 * |lam₁| ≤ k₀ + 1`, `2 * |lam₂| ≤ k₀ + 1`, and any `v : ℕ → ℝ`, `γ : ℝ`, there exist
deterministic constants `C > 0` and `a : ℕ → ℝ` (depending only on `lam₁, lam₂, k₀, γ`, with
`a n → 0`) such that for all `n ≥ max k₀ 2`, the deviation of the logarithmic critical sum from
`if lam₁ = 1 / 2 ∧ lam₂ = 1 / 2 then γ else 0` is bounded explicitly by `a n` plus `C / log n`
times the Cesàro deviations `c m = |(m + 1)⁻¹ * ∑_{j = 0}^{m} (v j - γ)|`. -/
theorem exists_abs_critical_harmonicProd_sum_sub_le {lam₁ lam₂ γ : ℝ} {k₀ : ℕ}
    (hlam₁ : 1 / 2 ≤ lam₁) (hlam₂ : 1 / 2 ≤ lam₂)
    (hk₁ : 2 * |lam₁| ≤ (k₀ : ℝ) + 1) (hk₂ : 2 * |lam₂| ≤ (k₀ : ℝ) + 1) :
    ∃ (C : ℝ) (a : ℕ → ℝ), 0 < C ∧ Tendsto a atTop (𝓝 0) ∧
      ∀ (v : ℕ → ℝ) (n : ℕ), max k₀ 2 ≤ n →
        |(Real.log (n : ℝ))⁻¹ * (n : ℝ) * ∑ k ∈ Finset.Ico k₀ n,
            (harmonicProd lam₁ (k + 1) n / ((k : ℝ) + 1)) *
              (harmonicProd lam₂ (k + 1) n / ((k : ℝ) + 1)) * v k -
          (if lam₁ = 1 / 2 ∧ lam₂ = 1 / 2 then γ else 0)| ≤
        a n + C * ((Real.log (n : ℝ))⁻¹ *
          (|((n - 1 : ℕ) + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (v j - γ)| +
            ∑ k ∈ Finset.range n,
              |((k : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (k + 1), (v j - γ)| / ((k : ℝ) + 1))) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_harmonicProd_le_div_rpow hk₁
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_harmonicProd_le_div_rpow hk₂
  obtain ⟨M, hM, hdiff⟩ := abs_prod_weight_diff_le hk₁ hk₂
  let W : ℕ → ℕ → ℝ := fun n k ↦
    (harmonicProd lam₁ (k + 1) n / ((k : ℝ) + 1)) * (harmonicProd lam₂ (k + 1) n / ((k : ℝ) + 1))
  set L : ℝ := if lam₁ = 1 / 2 ∧ lam₂ = 1 / 2 then γ else 0
  let a : ℕ → ℝ := fun n ↦
    |(Real.log (n : ℝ))⁻¹ * (n : ℝ) * ∑ k ∈ Finset.Ico k₀ n, W n k * γ - L|
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    rcases (show 1 ≤ lam₁ + lam₂ by linarith).eq_or_lt with hsum1 | hsum_gt
    · have hL : L = γ := ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith, by linarith⟩ h
      obtain ⟨K, _, hK⟩ := exists_abs_harmonicProd_mul_sub_rpow hk₁ hk₂
      have hterm : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) *
          ((Real.log (n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 1) := by
        simpa using tendsto_nat_div_succ.mul tendsto_harmonic_sum_div_log
      have hub : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ *
          ((∑ k ∈ Finset.range k₀, (1 : ℝ) / ((k : ℝ) + 1)) + 2 + 4 * K)) atTop (𝓝 0) := by
        simpa using hlog_top.inv_tendsto_atTop.mul_const
          ((∑ k ∈ Finset.range k₀, (1 : ℝ) / ((k : ℝ) + 1)) + 2 + 4 * K)
      have hrem : Tendsto (fun n : ℕ ↦
          ((Real.log (n : ℝ))⁻¹ * (n : ℝ) * ∑ k ∈ Finset.Ico k₀ n, W n k) -
          (((n : ℝ) / ((n : ℝ) + 1)) *
            ((Real.log (n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1))))
          atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ hub
        filter_upwards [eventually_ge_atTop k₀, hlog_top.eventually_gt_atTop 0] with n hn hln
        have hn1 : 0 < (n : ℝ) + 1 := by positivity
        have hfrac : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn1).mpr (by linarith)
        have hk0_nn : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg k₀
        have hsq : ∑ k ∈ Finset.Ico k₀ n, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 :=
          (sum_Ico_inv_sq_le k₀ n).trans (div_le_self zero_le_two (by linarith))
        have h1 : |(n : ℝ) * ∑ k ∈ Finset.Ico k₀ n,
            (W n k - (((k : ℝ) + 2) / ((n : ℝ) + 1)) / ((k : ℝ) + 1) ^ 2)| ≤ 4 * K := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
          calc
            (n : ℝ) * |∑ k ∈ Finset.Ico k₀ n, _|
              ≤ (n : ℝ) * ∑ k ∈ Finset.Ico k₀ n,
                  (2 * K / ((n : ℝ) + 1)) * (1 / ((k : ℝ) + 1) ^ 2) :=
                mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun k hk ↦ by
                    obtain ⟨hkk₀, hkn⟩ := Finset.mem_Ico.mp hk
                    have hk1 : 0 < (k : ℝ) + 1 := by positivity
                    have hkb := hK k hkk₀ n hkn; rw [← hsum1, Real.rpow_one] at hkb
                    rw [show W n k - (((k : ℝ) + 2) / ((n : ℝ) + 1)) / ((k : ℝ) + 1) ^ 2 =
                        (harmonicProd lam₁ (k + 1) n * harmonicProd lam₂ (k + 1) n -
                          ((k : ℝ) + 2) / ((n : ℝ) + 1)) / ((k : ℝ) + 1) ^ 2 by
                        dsimp [W]; field_simp [hk1.ne'], abs_div, abs_of_pos (pow_pos hk1 2)]
                    have hk2 : ((k : ℝ) + 2) / ((k : ℝ) + 1) ≤ 2 :=
                      (div_le_iff₀ hk1).mpr (by linarith)
                    exact (div_le_div_of_nonneg_right hkb (by positivity)).trans
                      ((by ring : (K * (((k : ℝ) + 2) / ((n : ℝ) + 1)) / ((k : ℝ) + 1)) /
                          ((k : ℝ) + 1) ^ 2 =
                        (K * (((k : ℝ) + 2) / ((k : ℝ) + 1)) / ((n : ℝ) + 1)) *
                          (1 / ((k : ℝ) + 1) ^ 2)).trans_le
                        (mul_le_mul_of_nonneg_right
                          (div_le_div_of_nonneg_right (by nlinarith) hn1.le) (by positivity)))))
                  (Nat.cast_nonneg n)
            _ = ((n : ℝ) / ((n : ℝ) + 1)) * (2 * K) *
                  ∑ k ∈ Finset.Ico k₀ n, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
                rw [← Finset.mul_sum]; ring
            _ ≤ 1 * (2 * K) * 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_right hfrac (by positivity)) hsq
                  (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
            _ = 4 * K := by ring
        have h2 : |(n : ℝ) * ∑ k ∈ Finset.Ico k₀ n,
            (((k : ℝ) + 2) / ((n : ℝ) + 1)) / ((k : ℝ) + 1) ^ 2 -
            ((n : ℝ) / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1)| ≤
            (∑ k ∈ Finset.range k₀, (1 : ℝ) / ((k : ℝ) + 1)) + 2 := by
          have hrew : (n : ℝ) * ∑ k ∈ Finset.Ico k₀ n,
              (((k : ℝ) + 2) / ((n : ℝ) + 1)) / ((k : ℝ) + 1) ^ 2 =
              ((n : ℝ) / ((n : ℝ) + 1)) * (∑ k ∈ Finset.Ico k₀ n, (1 : ℝ) / ((k : ℝ) + 1) +
                ∑ k ∈ Finset.Ico k₀ n, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hk1 : 0 < (k : ℝ) + 1 := by positivity
            field_simp [hk1.ne', hn1.ne']; ring
          rw [hrew, ← Finset.sum_range_add_sum_Ico (fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)) hn,
            show ((n : ℝ) / ((n : ℝ) + 1)) * (∑ k ∈ Finset.Ico k₀ n, (1 : ℝ) / ((k : ℝ) + 1) +
                ∑ k ∈ Finset.Ico k₀ n, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) -
              ((n : ℝ) / ((n : ℝ) + 1)) * (∑ k ∈ Finset.range k₀, (1 : ℝ) / ((k : ℝ) + 1) +
                ∑ k ∈ Finset.Ico k₀ n, (1 : ℝ) / ((k : ℝ) + 1)) =
              ((n : ℝ) / ((n : ℝ) + 1)) * (∑ k ∈ Finset.Ico k₀ n, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 -
                ∑ k ∈ Finset.range k₀, (1 : ℝ) / ((k : ℝ) + 1)) by ring,
            abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg n) hn1.le)]
          have hnn1 : 0 ≤ ∑ k ∈ Finset.Ico k₀ n, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          have hnn2 : 0 ≤ ∑ k ∈ Finset.range k₀, (1 : ℝ) / ((k : ℝ) + 1) :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          have habs : |∑ k ∈ Finset.Ico k₀ n, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 -
              ∑ k ∈ Finset.range k₀, (1 : ℝ) / ((k : ℝ) + 1)| ≤
              (∑ k ∈ Finset.range k₀, (1 : ℝ) / ((k : ℝ) + 1)) + 2 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          exact (mul_le_mul hfrac habs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        rw [Real.norm_eq_abs, show (Real.log (n : ℝ))⁻¹ * (n : ℝ) * ∑ k ∈ Finset.Ico k₀ n, W n k -
            ((n : ℝ) / ((n : ℝ) + 1)) *
              ((Real.log (n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1)) =
            (Real.log (n : ℝ))⁻¹ * ((n : ℝ) * ∑ k ∈ Finset.Ico k₀ n,
                (W n k - (((k : ℝ) + 2) / ((n : ℝ) + 1)) / ((k : ℝ) + 1) ^ 2) +
              ((n : ℝ) * ∑ k ∈ Finset.Ico k₀ n,
                (((k : ℝ) + 2) / ((n : ℝ) + 1)) / ((k : ℝ) + 1) ^ 2 -
                ((n : ℝ) / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1))) by
            rw [Finset.sum_sub_distrib]; ring, abs_mul, abs_of_nonneg (inv_nonneg.mpr hln.le)]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith))
          (inv_nonneg.mpr hln.le)
      have hW_one : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ * (n : ℝ) *
          ∑ k ∈ Finset.Ico k₀ n, W n k) atTop (𝓝 1) := by
        have hc := hrem.add hterm; rw [zero_add] at hc
        exact hc.congr fun _ ↦ sub_add_cancel _ _
      have hmul : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ * (n : ℝ) *
          ∑ k ∈ Finset.Ico k₀ n, W n k * γ) atTop (𝓝 γ) := by
        simpa [← Finset.sum_mul, mul_assoc] using hW_one.mul_const γ
      simpa [a, hL, sub_self] using (hmul.sub (tendsto_const_nhds (x := γ))).abs
    · have hL : L = 0 := ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ by linarith
      have hsum_lim := tendsto_harmonicProd_sum_of_one_lt_add hsum_gt hk₁ hk₂
        (tendsto_const_nhds (x := γ))
      simpa [a, W, hL, mul_assoc] using (hlog_top.inv_tendsto_atTop.mul hsum_lim).abs
  refine ⟨C₁ * C₂ * ((k₀ : ℝ) + 1) + M, a, by positivity, ha_lim, fun v n hn ↦ ?_⟩
  have hk₀_le : k₀ ≤ n := (le_max_left k₀ 2).trans hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by
    have := (le_max_right k₀ 2).trans hn; omega))
  have hsplit_v : (Real.log (n : ℝ))⁻¹ * (n : ℝ) * ∑ k ∈ Finset.Ico k₀ n, W n k * v k - L =
      ((Real.log (n : ℝ))⁻¹ * (n : ℝ) * ∑ k ∈ Finset.Ico k₀ n, W n k * γ - L) +
        (Real.log (n : ℝ))⁻¹ * ((n : ℝ) * ∑ k ∈ Finset.Ico k₀ n, W n k * (v k - γ)) := by
    have hs : ∑ k ∈ Finset.Ico k₀ n, W n k * v k =
        ∑ k ∈ Finset.Ico k₀ n, W n k * γ + ∑ k ∈ Finset.Ico k₀ n, W n k * (v k - γ) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs]; ring
  rw [hsplit_v]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hlog_pos.le), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlog_pos.le)
  rcases hk₀_le.eq_or_lt with rfl | hk₀_lt
  · simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, abs_zero]
    exact mul_nonneg (by positivity)
      (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity))
  · let S : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range m, (v j - γ)
    let c : ℕ → ℝ := fun m ↦ |((m : ℝ) + 1)⁻¹ * S (m + 1)|
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    have hS_c : ∀ m : ℕ, |S (m + 1)| = ((m : ℝ) + 1) * c m := fun m ↦ by
      have hm1 : 0 < (m : ℝ) + 1 := by positivity
      dsimp [c]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hm1), ← mul_assoc, mul_inv_cancel₀ hm1.ne', one_mul]
    have hW : ∀ k, k₀ ≤ k → k < n →
        |W n k| ≤ C₁ * C₂ / (((n : ℝ) + 1) * ((k : ℝ) + 1)) := fun k hkk hkn ↦ by
      have hk1 : 0 < (k : ℝ) + 1 := by positivity
      have hdiv : ((k : ℝ) + 1) / ((n : ℝ) + 1) ≤ 1 :=
        (div_le_one hn1).mpr (by exact_mod_cast Nat.add_le_add_right hkn.le 1)
      have hr : (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (lam₁ + lam₂) ≤
          ((k : ℝ) + 1) / ((n : ℝ) + 1) :=
        (Real.rpow_le_rpow_of_exponent_ge (div_pos hk1 hn1) hdiv
          (by linarith : (1 : ℝ) ≤ lam₁ + lam₂)).trans_eq (Real.rpow_one _)
      rw [abs_of_pos (mul_pos (div_pos (harmonicProd_pos_of_le hk₁ (hkk.trans k.le_succ) n) hk1)
        (div_pos (harmonicProd_pos_of_le hk₂ (hkk.trans k.le_succ) n) hk1))]
      calc
        W n k ≤ C₁ * C₂ * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (lam₁ + lam₂) / ((k : ℝ) + 1) ^ 2 := by
          refine (mul_le_mul (div_le_div_of_nonneg_right (hb₁ k hkk n hkn.le) hk1.le)
            (div_le_div_of_nonneg_right (hb₂ k hkk n hkn.le) hk1.le) (div_nonneg
              (harmonicProd_pos_of_le hk₂ (hkk.trans k.le_succ) n).le hk1.le)
            (by positivity)).trans_eq ?_
          rw [Real.rpow_add (div_pos hk1 hn1) lam₁ lam₂]; field_simp [hk1.ne']
        _ ≤ C₁ * C₂ * (((k : ℝ) + 1) / ((n : ℝ) + 1)) / ((k : ℝ) + 1) ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity))
              (by positivity)
        _ = C₁ * C₂ / (((n : ℝ) + 1) * ((k : ℝ) + 1)) := by field_simp [hk1.ne', hn1.ne']
    have hT1 : (n : ℝ) * |W n (n - 1) * S n| ≤ C₁ * C₂ * c (n - 1) := by
      have hsub : (n - 1) + 1 = n := by omega
      have hn_eq : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hsub
      have hSn : |S n| = (n : ℝ) * c (n - 1) := by
        have := hS_c (n - 1); rwa [hsub, hn_eq] at this
      have hWn := hW (n - 1) (by omega) (by omega); rw [hn_eq] at hWn
      have hposn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      rw [abs_mul, hSn]
      calc (n : ℝ) * (|W n (n - 1)| * ((n : ℝ) * c (n - 1)))
          ≤ (n : ℝ) * ((C₁ * C₂ / (((n : ℝ) + 1) * (n : ℝ))) * ((n : ℝ) * c (n - 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hWn (by positivity)) hposn.le
        _ = C₁ * C₂ * ((n : ℝ) / ((n : ℝ) + 1)) * c (n - 1) := by field_simp [hposn.ne', hn1.ne']
        _ ≤ C₁ * C₂ * c (n - 1) := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            ((div_le_one hn1).mpr (by linarith)) (by positivity)) (abs_nonneg _)).trans_eq (by ring)
    have hT2 : (n : ℝ) * |W n k₀ * S k₀| ≤
        C₁ * C₂ * ((k₀ : ℝ) + 1) * ∑ k ∈ Finset.range n, c k / ((k : ℝ) + 1) := by
      rcases eq_or_ne k₀ 0 with rfl | hk₀_ne
      · simp only [S, Finset.range_zero, Finset.sum_empty, mul_zero, abs_zero]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      · have hsub : (k₀ - 1) + 1 = k₀ := by omega
        have hk0_eq : ((k₀ - 1 : ℕ) : ℝ) + 1 = (k₀ : ℝ) := by exact_mod_cast hsub
        have hSk : |S k₀| = (k₀ : ℝ) * c (k₀ - 1) := by
          have := hS_c (k₀ - 1); rwa [hsub, hk0_eq] at this
        have hsingle : c (k₀ - 1) / (k₀ : ℝ) ≤ ∑ k ∈ Finset.range n, c k / ((k : ℝ) + 1) := by
          have hmem : k₀ - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
          have hle := Finset.single_le_sum (f := fun k ↦ c k / ((k : ℝ) + 1))
            (fun _ _ ↦ div_nonneg (abs_nonneg _) (by positivity)) hmem
          rwa [hk0_eq] at hle
        have hk0_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk₀_ne)
        have hk01 : 0 < (k₀ : ℝ) + 1 := by positivity
        rw [abs_mul, hSk]
        calc
          (n : ℝ) * (|W n k₀| * ((k₀ : ℝ) * c (k₀ - 1)))
            ≤ (n : ℝ) * ((C₁ * C₂ / (((n : ℝ) + 1) * ((k₀ : ℝ) + 1))) *
                ((k₀ : ℝ) * c (k₀ - 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hW k₀ le_rfl hk₀_lt)
                (by positivity)) (Nat.cast_nonneg n)
          _ = C₁ * C₂ * ((n : ℝ) / ((n : ℝ) + 1)) * ((k₀ : ℝ) / ((k₀ : ℝ) + 1)) *
                ((k₀ : ℝ) * (c (k₀ - 1) / (k₀ : ℝ))) := by
              field_simp [hk01.ne', hn1.ne', hk0_pos.ne']
          _ ≤ C₁ * C₂ * 1 * 1 * (((k₀ : ℝ) + 1) * ∑ k ∈ Finset.range n, c k / ((k : ℝ) + 1)) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ((div_le_one hn1).mpr (by linarith))
                (by positivity)) ((div_le_one hk01).mpr (by linarith))
                (by positivity) (by positivity))
                (mul_le_mul (by linarith) hsingle (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ = C₁ * C₂ * ((k₀ : ℝ) + 1) * ∑ k ∈ Finset.range n, c k / ((k : ℝ) + 1) := by ring
    have hT3 : (n : ℝ) * |∑ k ∈ Finset.Ico k₀ (n - 1), (W n k - W n (k + 1)) * S (k + 1)| ≤
        M * ∑ k ∈ Finset.range n, c k / ((k : ℝ) + 1) := by
      calc
        (n : ℝ) * |∑ k ∈ Finset.Ico k₀ (n - 1), _|
          ≤ ∑ k ∈ Finset.Ico k₀ (n - 1), (n : ℝ) * (|W n k - W n (k + 1)| * |S (k + 1)|) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ by rw [abs_mul])) (Nat.cast_nonneg n)
        _ ≤ ∑ k ∈ Finset.Ico k₀ (n - 1), M * (c k / ((k : ℝ) + 1)) :=
            Finset.sum_le_sum fun k hk ↦ by
              obtain ⟨hkk₀, hkn1⟩ := Finset.mem_Ico.mp hk
              have hk1 : 0 < (k : ℝ) + 1 := by positivity
              have hdiv : ((k : ℝ) + 1) / ((n : ℝ) + 1) ≤ 1 :=
                (div_le_one hn1).mpr (by exact_mod_cast (show k + 1 ≤ n + 1 by omega))
              have hr : (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (lam₁ + lam₂) ≤
                  ((k : ℝ) + 1) / ((n : ℝ) + 1) :=
                (Real.rpow_le_rpow_of_exponent_ge (div_pos hk1 hn1) hdiv
                  (by linarith : (1 : ℝ) ≤ lam₁ + lam₂)).trans_eq (Real.rpow_one _)
              have hd : |W n k - W n (k + 1)| ≤
                  M * (((k : ℝ) + 1) / ((n : ℝ) + 1)) / ((k : ℝ) + 1) ^ 3 := by
                have hraw := (hdiff k hkk₀ n (by omega)).trans
                  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr hM.le) (by positivity))
                simpa [W, Nat.cast_add, add_assoc, one_add_one_eq_two] using hraw
              rw [hS_c k]
              calc
                (n : ℝ) * (|W n k - W n (k + 1)| * (((k : ℝ) + 1) * c k))
                  ≤ (n : ℝ) * ((M * (((k : ℝ) + 1) / ((n : ℝ) + 1)) / ((k : ℝ) + 1) ^ 3) *
                      (((k : ℝ) + 1) * c k)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by positivity))
                      (Nat.cast_nonneg n)
                _ = M * ((n : ℝ) / ((n : ℝ) + 1)) * (c k / ((k : ℝ) + 1)) := by
                    field_simp [hk1.ne', hn1.ne']
                _ ≤ M * (c k / ((k : ℝ) + 1)) :=
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                      ((div_le_one hn1).mpr (by linarith)) hM.le)
                      (div_nonneg (abs_nonneg _) hk1.le)).trans_eq (by ring)
        _ ≤ M * ∑ k ∈ Finset.range n, c k / ((k : ℝ) + 1) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (fun _ hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hk).2; omega))
              fun _ _ _ ↦ by positivity) hM.le
    have habel : ∑ k ∈ Finset.Ico k₀ n, W n k * (v k - γ) =
        W n (n - 1) * S n - W n k₀ * S k₀ +
          ∑ k ∈ Finset.Ico k₀ (n - 1), (W n k - W n (k + 1)) * S (k + 1) := by
      have hrew : ∑ k ∈ Finset.Ico k₀ n, W n k * (v k - γ) =
          ∑ k ∈ Finset.Ico k₀ n, W n k * (S (k + 1) - S k) :=
        Finset.sum_congr rfl fun k _ ↦ by dsimp [S]; rw [Finset.sum_range_succ]; ring
      rw [hrew, sum_Ico_mul_sub_eq_abel (W n) S hk₀_lt]
    rw [habel, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    have htri : (n : ℝ) * |W n (n - 1) * S n - W n k₀ * S k₀ +
        ∑ k ∈ Finset.Ico k₀ (n - 1), (W n k - W n (k + 1)) * S (k + 1)| ≤
        (n : ℝ) * |W n (n - 1) * S n| + (n : ℝ) * |W n k₀ * S k₀| +
          (n : ℝ) * |∑ k ∈ Finset.Ico k₀ (n - 1), (W n k - W n (k + 1)) * S (k + 1)| := by
      have h1 := (abs_add_le (W n (n - 1) * S n - W n k₀ * S k₀)
        (∑ k ∈ Finset.Ico k₀ (n - 1), (W n k - W n (k + 1)) * S (k + 1))).trans
        (add_le_add (abs_sub (W n (n - 1) * S n) (W n k₀ * S k₀)) le_rfl)
      linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)]
    have hc_eq : c (n - 1) = |((n - 1 : ℕ) + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (v j - γ)| := by
      dsimp [c, S]; rw [show (n - 1) + 1 = n by omega]
    have hC12 : C₁ * C₂ * c (n - 1) ≤ (C₁ * C₂ * ((k₀ : ℝ) + 1) + M) * c (n - 1) :=
      mul_le_mul_of_nonneg_right (by nlinarith [mul_pos hC₁ hC₂, Nat.cast_nonneg (α := ℝ) k₀])
        (abs_nonneg _)
    rw [← hc_eq]; linarith [htri, hT1, hT2, hT3, hC12]

/-- **Critical harmonic sum limit under Cesàro convergence.** For `1 / 2 ≤ lam₁`, `1 / 2 ≤ lam₂`,
`2 * |lam₁| ≤ k₀ + 1`, `2 * |lam₂| ≤ k₀ + 1`, and a sequence `v : ℕ → ℝ` whose Cesàro averages
`(m + 1)⁻¹ * ∑_{k = 0}^{m} v k` converge to `γ`, the `(log n)⁻¹ * n`-scaled bilinear
harmonic-product sum converges to `if lam₁ = 1 / 2 ∧ lam₂ = 1 / 2 then γ else 0`. -/
theorem tendsto_critical_harmonicProd_sum_of_cesaro {lam₁ lam₂ γ : ℝ} {k₀ : ℕ} {v : ℕ → ℝ}
    (hlam₁ : 1 / 2 ≤ lam₁) (hlam₂ : 1 / 2 ≤ lam₂)
    (hk₁ : 2 * |lam₁| ≤ (k₀ : ℝ) + 1) (hk₂ : 2 * |lam₂| ≤ (k₀ : ℝ) + 1)
    (hv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (m + 1), v k) atTop (𝓝 γ)) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ * (n : ℝ) * ∑ k ∈ Finset.Ico k₀ n,
        (harmonicProd lam₁ (k + 1) n / ((k : ℝ) + 1)) *
          (harmonicProd lam₂ (k + 1) n / ((k : ℝ) + 1)) * v k)
      atTop (𝓝 (if lam₁ = 1 / 2 ∧ lam₂ = 1 / 2 then γ else 0)) := by
  obtain ⟨C, a, _, ha, hbound⟩ := exists_abs_critical_harmonicProd_sum_sub_le (γ := γ)
    hlam₁ hlam₂ hk₁ hk₂
  let c : ℕ → ℝ := fun m ↦ |((m : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (m + 1), (v j - γ)|
  have hc_zero : Tendsto c atTop (𝓝 0) := by
    have hsub : Tendsto (fun m : ℕ ↦
        |(((m : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (m + 1), v j) - γ|) atTop (𝓝 0) := by
      simpa [sub_self] using (hv.sub (tendsto_const_nhds (x := γ))).abs
    exact hsub.congr fun m ↦ by
      have hm1 : 0 < (m : ℝ) + 1 := by positivity
      dsimp [c]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
      push_cast
      rw [← mul_assoc ((m : ℝ) + 1)⁻¹, inv_mul_cancel₀ hm1.ne', one_mul]
  have hup : Tendsto (fun n : ℕ ↦ a n + C * ((Real.log (n : ℝ))⁻¹ *
      (c (n - 1) + ∑ k ∈ Finset.range n, c k / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      ha.add ((tendsto_inv_log_mul_add_sum_div_of_tendsto_zero hc_zero).const_mul C)
  have hdiff : Tendsto (fun n : ℕ ↦
      (Real.log (n : ℝ))⁻¹ * (n : ℝ) * ∑ k ∈ Finset.Ico k₀ n,
        (harmonicProd lam₁ (k + 1) n / ((k : ℝ) + 1)) *
          (harmonicProd lam₂ (k + 1) n / ((k : ℝ) + 1)) * v k -
        (if lam₁ = 1 / 2 ∧ lam₂ = 1 / 2 then γ else 0)) atTop (𝓝 0) :=
    squeeze_zero_norm' (eventually_ge_atTop (max k₀ 2) |>.mono fun n hn ↦ by
      have h2 : 2 ≤ n := (le_max_right k₀ 2).trans hn
      rw [Real.norm_eq_abs]; convert hbound v n hn using 2; dsimp [c]
      rw [show (n - 1) + 1 = n by omega]) hup
  have hmain := hdiff.add (tendsto_const_nhds (x := if lam₁ = 1 / 2 ∧ lam₂ = 1 / 2 then γ else 0))
  rw [zero_add] at hmain; exact hmain.congr fun _ ↦ sub_add_cancel _ _

private lemma sqrt_log_add_one_le {x : ℝ} (hx : 2 ≤ x) :
    Real.sqrt (Real.log (x + 1)) ≤ 2 * Real.sqrt (Real.log x) := by
  have hl1 : Real.log (x + 1) ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
  have hl : Real.log (x + 1) ≤ 2 * Real.log x := hl1.trans_eq (by rw [Real.log_pow]; norm_num)
  calc
    Real.sqrt (Real.log (x + 1)) ≤ Real.sqrt (2 * Real.log x) := Real.sqrt_le_sqrt hl
    _ = Real.sqrt 2 * Real.sqrt (Real.log x) := Real.sqrt_mul zero_le_two _
    _ ≤ 2 * Real.sqrt (Real.log x) := mul_le_mul_of_nonneg_right
        (by rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num))
        (Real.sqrt_nonneg _)

/-- **Critical remainder vanishing.** For `1 / 2 ≤ lam`, `2 * |lam| ≤ k₀ + 1`, and a sequence
`r : ℕ → ℝ` whose partial sums satisfy `∑_{k < m} r k = o(√(m / log m))`, the
`√(n / log n)`-scaled harmonic convolution `∑_{k = k₀}^{n - 1} harmonicProd lam (k + 1) n *
(r k / (k + 1))` converges to `0`. -/
theorem tendsto_critical_harmonicProd_rem_zero {lam : ℝ} {k₀ : ℕ} {r : ℕ → ℝ}
    (hlam : 1 / 2 ≤ lam) (hk₀ : 2 * |lam| ≤ (k₀ : ℝ) + 1)
    (hr : (fun m : ℕ ↦ ∑ k ∈ Finset.range m, r k) =o[atTop]
      fun m : ℕ ↦ Real.sqrt ((m : ℝ) / Real.log (m : ℝ))) :
    Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) *
        ∑ k ∈ Finset.Ico k₀ n, harmonicProd lam (k + 1) n * (r k / ((k : ℝ) + 1)))
      atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_harmonicProd_le_div_rpow hk₀
  obtain ⟨M, hM, hdiff⟩ := exists_abs_harmonicProd_step_diff_le hk₀
  let S : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.range m, r k
  let g : ℕ → ℝ := fun m ↦ Real.sqrt ((m : ℝ) / Real.log (m : ℝ))
  let δ : ℕ → ℝ := fun m ↦ if m ≤ 1 then 0 else |S m| / g m
  have hg_pos : ∀ m ≥ 2, 0 < g m := fun m hm ↦ Real.sqrt_pos.mpr (div_pos
    (by exact_mod_cast (show 0 < m by omega))
    (Real.log_pos (by exact_mod_cast (show 1 < m by omega))))
  have hδ_zero : Tendsto δ atTop (𝓝 0) := by
    have hquot : Tendsto (fun m : ℕ ↦ S m / g m) atTop (𝓝 0) :=
      hr.tendsto_div_nhds_zero
    have habs : Tendsto (fun m : ℕ ↦ |S m / g m|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hquot.abs
    exact habs.congr' (eventually_ge_atTop 2 |>.mono fun m hm ↦ by
      dsimp [δ]; rw [ite_eq_right_iff.mpr (by omega), abs_div, abs_of_pos (hg_pos m hm)])
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_inv_sq : Tendsto (fun n : ℕ ↦ (Real.sqrt (Real.log (n : ℝ)))⁻¹) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hlog_top.inv_tendsto_atTop
    rw [Real.sqrt_zero] at h1
    exact h1.congr fun n ↦ Real.sqrt_inv (Real.log (n : ℝ))
  let v : ℕ → ℝ := fun k ↦ 1 / (((k : ℝ) + 1) * Real.sqrt (Real.log ((k : ℝ) + 2)))
  have htel_sq : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Ico 1 n,
      (Real.sqrt (Real.log ((k : ℝ) + 2)) - Real.sqrt (Real.log ((k : ℝ) + 1))) =
      Real.sqrt (Real.log ((n : ℝ) + 1)) - Real.sqrt (Real.log 2) := fun n hn ↦ by
    simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using
      Finset.sum_Ico_sub (fun k : ℕ ↦ Real.sqrt (Real.log ((k : ℝ) + 1))) hn
  have hv_step : ∀ k : ℕ, 1 ≤ k →
      Real.sqrt (Real.log ((k : ℝ) + 2)) - Real.sqrt (Real.log ((k : ℝ) + 1)) ≤ v k ∧
      v k ≤ 4 * (Real.sqrt (Real.log ((k : ℝ) + 2)) - Real.sqrt (Real.log ((k : ℝ) + 1))) := by
    intro k hk
    have hk1 : (2 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
    have hl1 : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
    have hl2 : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith)
    have hsq_le : Real.sqrt (Real.log ((k : ℝ) + 1)) ≤ Real.sqrt (Real.log ((k : ℝ) + 2)) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by linarith) (by linarith))
    have hsq_diff : Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) =
        (Real.sqrt (Real.log ((k : ℝ) + 2)) - Real.sqrt (Real.log ((k : ℝ) + 1))) *
          (Real.sqrt (Real.log ((k : ℝ) + 2)) + Real.sqrt (Real.log ((k : ℝ) + 1))) := by
      nlinarith [Real.mul_self_sqrt hl1.le, Real.mul_self_sqrt hl2.le]
    refine ⟨?_, ?_⟩
    · dsimp [v]; rw [le_div_iff₀ (by positivity)]
      have h1 : (Real.sqrt (Real.log ((k : ℝ) + 2)) - Real.sqrt (Real.log ((k : ℝ) + 1))) *
          Real.sqrt (Real.log ((k : ℝ) + 2)) ≤ 1 / ((k : ℝ) + 1) := by
        have hle_diff :
            (Real.sqrt (Real.log ((k : ℝ) + 2)) - Real.sqrt (Real.log ((k : ℝ) + 1))) *
              Real.sqrt (Real.log ((k : ℝ) + 2)) ≤
              Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) := by
          nlinarith [hsq_diff, sub_nonneg.mpr hsq_le, Real.sqrt_nonneg (Real.log ((k : ℝ) + 1))]
        exact hle_diff.trans (log_succ_sub_bounds k).2
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1)
      have hc : ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) = 1 := mul_one_div_cancel (by linarith)
      linarith [show ((k : ℝ) + 1) *
          ((Real.sqrt (Real.log ((k : ℝ) + 2)) - Real.sqrt (Real.log ((k : ℝ) + 1))) *
            Real.sqrt (Real.log ((k : ℝ) + 2))) =
        (Real.sqrt (Real.log ((k : ℝ) + 2)) - Real.sqrt (Real.log ((k : ℝ) + 1))) *
          (((k : ℝ) + 1) * Real.sqrt (Real.log ((k : ℝ) + 2))) by ring]
    · have hdiv : 1 / (((k : ℝ) + 2) * (2 * Real.sqrt (Real.log ((k : ℝ) + 2)))) ≤
          Real.sqrt (Real.log ((k : ℝ) + 2)) - Real.sqrt (Real.log ((k : ℝ) + 1)) := by
        rw [div_le_iff₀ (by positivity)]
        have hlo : 1 ≤ ((k : ℝ) + 2) * (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) := by
          have := (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 2)).mp (log_succ_sub_bounds k).1
          linarith
        calc
          1 ≤ (Real.sqrt (Real.log ((k : ℝ) + 2)) - Real.sqrt (Real.log ((k : ℝ) + 1))) *
                (((k : ℝ) + 2) * (Real.sqrt (Real.log ((k : ℝ) + 2)) +
                  Real.sqrt (Real.log ((k : ℝ) + 1)))) := by nlinarith [hsq_diff, hlo]
          _ ≤ _ := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (sub_nonneg.mpr hsq_le)
      have hcomp :
          v k ≤ 4 * (1 / (((k : ℝ) + 2) * (2 * Real.sqrt (Real.log ((k : ℝ) + 2))))) := by
        dsimp [v]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.sqrt_pos.mpr hl2]
      exact hcomp.trans (mul_le_mul_of_nonneg_left hdiv zero_le_four)
  have hv_sum_div : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, v k) atTop atTop := by
    have htop_sq : Tendsto
        (fun n : ℕ ↦ Real.sqrt (Real.log ((n : ℝ) + 1)) - Real.sqrt (Real.log 2)) atTop atTop :=
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp (Real.tendsto_log_atTop.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))).congr
        fun _ ↦ (Real.sqrt_eq_rpow _).symm).atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono' atTop (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_) htop_sq
    dsimp only
    rw [← Finset.sum_range_add_sum_Ico v (show 1 ≤ n by omega), Finset.sum_range_one]
    have ht := (htel_sq n (by omega)).symm.trans_le
      (Finset.sum_le_sum fun k hk ↦ (hv_step k (Finset.mem_Ico.mp hk).1).1)
    linarith [show 0 ≤ v 0 by positivity]
  have hv_riesz : Tendsto (fun n : ℕ ↦
      (Real.sqrt (Real.log (n : ℝ)))⁻¹ * ∑ k ∈ Finset.range n, v k * δ (k + 1)) atTop (𝓝 0) := by
    have hr_lim := ((tendsto_add_atTop_iff_nat 1).mpr hδ_zero).rieszMean
      (fun _ ↦ by positivity) hv_sum_div
    have hub_r : Tendsto (fun n : ℕ ↦
        (v 0 * (Real.sqrt (Real.log (n : ℝ)))⁻¹ + 8) *
          Filter.rieszMean v (fun k ↦ δ (k + 1)) n) atTop (𝓝 0) := by
      simpa using ((hlog_inv_sq.const_mul (v 0)).add (tendsto_const_nhds (x := (8 : ℝ)))).mul
        hr_lim
    refine squeeze_zero_norm' ?_ hub_r
    filter_upwards [eventually_ge_atTop 4, hv_sum_div.eventually_gt_atTop 0] with n hn hsum_pos
    have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hv_up : ∑ k ∈ Finset.range n, v k ≤ v 0 + 8 * Real.sqrt (Real.log (n : ℝ)) := by
      rw [← Finset.sum_range_add_sum_Ico v (show 1 ≤ n by omega), Finset.sum_range_one]
      have ht : ∑ k ∈ Finset.Ico 1 n, v k ≤ 4 * Real.sqrt (Real.log ((n : ℝ) + 1)) := by
        calc
          ∑ k ∈ Finset.Ico 1 n, v k
            ≤ 4 * (Real.sqrt (Real.log ((n : ℝ) + 1)) - Real.sqrt (Real.log 2)) := by
              rw [← htel_sq n (by omega), Finset.mul_sum]
              exact Finset.sum_le_sum fun k hk ↦ (hv_step k (Finset.mem_Ico.mp hk).1).2
          _ ≤ 4 * Real.sqrt (Real.log ((n : ℝ) + 1)) := by linarith [Real.sqrt_nonneg (Real.log 2)]
      linarith [sqrt_log_add_one_le (x := (n : ℝ)) (by exact_mod_cast (show 2 ≤ n by omega))]
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range n, v k * δ (k + 1) :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity)
        (by dsimp [δ]; split_ifs <;> positivity)
    have hr_eq : Filter.rieszMean v (fun k ↦ δ (k + 1)) n =
        (∑ k ∈ Finset.range n, v k)⁻¹ * ∑ k ∈ Finset.range n, v k * δ (k + 1) := by
      simp [Filter.rieszMean_def, smul_eq_mul]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hsum_nn),
      show (Real.sqrt (Real.log (n : ℝ)))⁻¹ * ∑ k ∈ Finset.range n, v k * δ (k + 1) =
        ((Real.sqrt (Real.log (n : ℝ)))⁻¹ * ∑ k ∈ Finset.range n, v k) *
          Filter.rieszMean v (fun k ↦ δ (k + 1)) n by
        rw [hr_eq, mul_assoc, ← mul_assoc (∑ k ∈ Finset.range n, v k),
          mul_inv_cancel₀ hsum_pos.ne', one_mul]]
    refine mul_le_mul_of_nonneg_right ?_ (by rw [hr_eq]; positivity)
    have hmul := mul_le_mul_of_nonneg_left hv_up
      (inv_nonneg.mpr (Real.sqrt_nonneg (Real.log (n : ℝ))))
    have hsimp : (Real.sqrt (Real.log (n : ℝ)))⁻¹ * (v 0 + 8 * Real.sqrt (Real.log (n : ℝ))) =
        v 0 * (Real.sqrt (Real.log (n : ℝ)))⁻¹ + 8 := by
      field_simp [(Real.sqrt_pos.mpr hln).ne']
    linarith
  have hupper : Tendsto (fun n : ℕ ↦
      (C₀ * |S k₀| + M * |S 1|) * (Real.sqrt (Real.log (n : ℝ)))⁻¹ +
        (C₀ * (Real.log (n : ℝ))⁻¹) * δ n +
        (M * 2) * ((Real.sqrt (Real.log (n : ℝ)))⁻¹ * ∑ k ∈ Finset.range n, v k * δ (k + 1)))
      atTop (𝓝 0) := by
    simpa using ((hlog_inv_sq.const_mul _).add
      ((hlog_top.inv_tendsto_atTop.const_mul C₀).mul hδ_zero)).add (hv_riesz.const_mul (M * 2))
  refine squeeze_zero_norm' ?_ hupper
  filter_upwards [eventually_ge_atTop (max (k₀ + 2) 4)] with n hn
  have hk₀_lt : k₀ < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  let w : ℕ → ℝ := fun k ↦ harmonicProd lam (k + 1) n / ((k : ℝ) + 1)
  have hrew : ∑ k ∈ Finset.Ico k₀ n, harmonicProd lam (k + 1) n * (r k / ((k : ℝ) + 1)) =
      ∑ k ∈ Finset.Ico k₀ n, w k * (S (k + 1) - S k) :=
    Finset.sum_congr rfl fun _ _ ↦ by dsimp [w, S]; rw [Finset.sum_range_succ]; ring
  rw [hrew, sum_Ico_mul_sub_eq_abel w S hk₀_lt]
  have htri : |w (n - 1) * S n - w k₀ * S k₀ +
      ∑ k ∈ Finset.Ico k₀ (n - 1), (w k - w (k + 1)) * S (k + 1)| ≤
      |w (n - 1)| * |S n| + |w k₀| * |S k₀| +
        ∑ k ∈ Finset.Ico k₀ (n - 1), |w k - w (k + 1)| * |S (k + 1)| :=
    (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (by rw [abs_mul, abs_mul]))
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [abs_mul])))
  have hw_le : ∀ k, k₀ ≤ k → k < n →
      |w k| ≤ C₀ * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ((1 : ℝ) / 2) / ((k : ℝ) + 1) :=
    fun k hkk hkn ↦ by
      have hk1 : 0 < (k : ℝ) + 1 := by positivity
      rw [abs_of_pos (div_pos (harmonicProd_pos_of_le hk₀ (hkk.trans k.le_succ) n) hk1)]
      exact div_le_div_of_nonneg_right ((hbound k hkk n hkn.le).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (by positivity)
          ((div_le_one hn1).mpr (by exact_mod_cast Nat.add_le_add_right hkn.le 1)) hlam) hC₀.le))
        hk1.le
  have hgn_div : g n / ((n : ℝ) + 1) ^ ((1 : ℝ) / 2) ≤ (Real.sqrt (Real.log (n : ℝ)))⁻¹ := by
    dsimp [g]
    rw [Real.sqrt_div hn_pos.le, ← Real.sqrt_eq_rpow, div_div, div_le_iff₀ (by positivity)]
    exact (Real.sqrt_le_sqrt (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)).trans_eq
      (by field_simp [(Real.sqrt_pos.mpr hln).ne'])
  have hB1 : g n * (|w (n - 1)| * |S n|) ≤ (C₀ * (Real.log (n : ℝ))⁻¹) * δ n := by
    have hsub : (n - 1) + 1 = n := by omega
    have hn_eq : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hsub
    have hwn := hw_le (n - 1) (by omega) (by omega); rw [hn_eq] at hwn
    have hSn : |S n| = δ n * g n := by
      dsimp [δ]; rw [ite_eq_right_iff.mpr (by omega), div_mul_cancel₀ _ (hg_pos n (by omega)).ne']
    have hrat : ((n : ℝ) / ((n : ℝ) + 1)) ^ ((1 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hn1).mpr (by linarith)) (by norm_num)
    calc
      g n * (|w (n - 1)| * |S n|) = |w (n - 1)| * (g n * g n) * δ n := by rw [hSn]; ring
      _ ≤ (C₀ / (n : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) * δ n := by
          rw [Real.mul_self_sqrt (div_nonneg hn_pos.le hln.le)]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (hwn.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrat hC₀.le)
              hn_pos.le).trans_eq (by rw [mul_one]))) (by positivity))
            (by dsimp [δ]; split_ifs <;> positivity)
      _ = (C₀ * (Real.log (n : ℝ))⁻¹) * δ n := by field_simp [hn_pos.ne', hln.ne']
  have hB2 : g n * (|w k₀| * |S k₀|) ≤ (C₀ * |S k₀|) * (Real.sqrt (Real.log (n : ℝ)))⁻¹ := by
    have hk01 : 0 < (k₀ : ℝ) + 1 := by positivity
    have hw0 : |w k₀| ≤ C₀ / ((n : ℝ) + 1) ^ ((1 : ℝ) / 2) :=
      (hw_le k₀ le_rfl hk₀_lt).trans (by
        rw [Real.div_rpow hk01.le hn1.le, show C₀ * (((k₀ : ℝ) + 1) ^ ((1 : ℝ) / 2) /
            ((n : ℝ) + 1) ^ ((1 : ℝ) / 2)) / ((k₀ : ℝ) + 1) =
          (C₀ / ((n : ℝ) + 1) ^ ((1 : ℝ) / 2)) *
            (((k₀ : ℝ) + 1) ^ ((1 : ℝ) / 2) / ((k₀ : ℝ) + 1)) by ring]
        refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq (mul_one _)
        rw [div_le_one hk01, ← Real.sqrt_eq_rpow]
        nlinarith [Real.sq_sqrt hk01.le, Real.sqrt_nonneg ((k₀ : ℝ) + 1)])
    exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw0 (abs_nonneg _))
      (Real.sqrt_nonneg _)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hgn_div (by positivity))
  have hB3 : g n * ∑ k ∈ Finset.Ico k₀ (n - 1), |w k - w (k + 1)| * |S (k + 1)| ≤
      (M * |S 1|) * (Real.sqrt (Real.log (n : ℝ)))⁻¹ +
        (M * 2) * ((Real.sqrt (Real.log (n : ℝ)))⁻¹ * ∑ k ∈ Finset.range n, v k * δ (k + 1)) := by
    have hterm : ∀ k ∈ Finset.Ico k₀ (n - 1), g n * (|w k - w (k + 1)| * |S (k + 1)|) ≤
        (if k = 0 then (M * |S 1|) * (Real.sqrt (Real.log (n : ℝ)))⁻¹ else 0) +
        (M * 2) * ((Real.sqrt (Real.log (n : ℝ)))⁻¹ * (v k * δ (k + 1))) := fun k hk ↦ by
      obtain ⟨hkk₀, hkn1⟩ := Finset.mem_Ico.mp hk
      have hk1 : 0 < (k : ℝ) + 1 := by positivity
      have hdw : |w k - w (k + 1)| ≤
          M * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ((1 : ℝ) / 2) / ((k : ℝ) + 1) ^ 2 := by
        rw [show w (k + 1) = harmonicProd lam (k + 2) n / ((k : ℝ) + 2) by
          dsimp [w]; push_cast; ring_nf]
        exact (hdiff k hkk₀ n (by omega)).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (by positivity)
            ((div_le_one hn1).mpr (by exact_mod_cast (show k + 1 ≤ n + 1 by omega))) hlam) hM.le)
          (by positivity))
      rcases eq_or_ne k 0 with rfl | hk_ne
      · have hdw0 : |w 0 - w 1| ≤ M / ((n : ℝ) + 1) ^ ((1 : ℝ) / 2) := by
          simpa only [Nat.cast_zero, zero_add, one_pow, div_one, one_div,
            Real.inv_rpow hn1.le, ← div_eq_mul_inv] using hdw
        have h1 : g n * (|w 0 - w 1| * |S 1|) ≤
            (M * |S 1|) * (Real.sqrt (Real.log (n : ℝ)))⁻¹ :=
          ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdw0 (abs_nonneg _))
            (Real.sqrt_nonneg _)).trans_eq (by ring)).trans
            (mul_le_mul_of_nonneg_left hgn_div (by positivity))
        have hδ1 : 0 ≤ δ 1 := by simp [δ]
        simp only [↓reduceIte]; linarith [show 0 ≤ (M * 2) *
          ((Real.sqrt (Real.log (n : ℝ)))⁻¹ * (v 0 * δ 1)) by positivity]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_ne, zero_add]
        have hk1_2 : (2 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (show 2 ≤ k + 1 by omega)
        have hlk1 : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
        have hlk2 : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith)
        have hSk1 : |S (k + 1)| = δ (k + 1) * g (k + 1) := by
          dsimp [δ]; rw [ite_eq_right_iff.mpr (by omega),
            div_mul_cancel₀ _ (hg_pos (k + 1) (by omega)).ne']
        have hgk1 : g (k + 1) ≤
            2 * (((k : ℝ) + 1) ^ ((1 : ℝ) / 2) / Real.sqrt (Real.log ((k : ℝ) + 2))) := by
          dsimp [g]; push_cast; rw [Real.sqrt_div hk1.le, Real.sqrt_eq_rpow]
          have hinv : (Real.sqrt (Real.log ((k : ℝ) + 1)))⁻¹ ≤
              2 * (Real.sqrt (Real.log ((k : ℝ) + 2)))⁻¹ := by
            rw [inv_le_comm₀ (Real.sqrt_pos.mpr hlk1) (by positivity),
              show (2 * (Real.sqrt (Real.log ((k : ℝ) + 2)))⁻¹)⁻¹ =
                Real.sqrt (Real.log ((k : ℝ) + 2)) / 2 by rw [mul_inv, inv_inv, div_eq_inv_mul],
              div_le_iff₀ zero_lt_two]
            have hsq := sqrt_log_add_one_le hk1_2
            rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring] at hsq; linarith
          calc
            ((k : ℝ) + 1) ^ ((1 : ℝ) / 2) / Real.sqrt (Real.log ((k : ℝ) + 1))
              = ((k : ℝ) + 1) ^ ((1 : ℝ) / 2) * (Real.sqrt (Real.log ((k : ℝ) + 1)))⁻¹ :=
                div_eq_mul_inv _ _
            _ ≤ ((k : ℝ) + 1) ^ ((1 : ℝ) / 2) *
                  (2 * (Real.sqrt (Real.log ((k : ℝ) + 2)))⁻¹) :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
            _ = _ := by ring
        have hδ_nn : 0 ≤ δ (k + 1) := by dsimp [δ]; split_ifs <;> positivity
        calc
          g n * (|w k - w (k + 1)| * |S (k + 1)|)
            ≤ g n * ((M * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ((1 : ℝ) / 2) / ((k : ℝ) + 1) ^ 2) *
                (δ (k + 1) * (2 * (((k : ℝ) + 1) ^ ((1 : ℝ) / 2) /
                  Real.sqrt (Real.log ((k : ℝ) + 2)))))) := by
              rw [hSk1]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul hdw (mul_le_mul_of_nonneg_left hgk1 hδ_nn)
                  (mul_nonneg hδ_nn (Real.sqrt_nonneg _)) (by positivity)) (Real.sqrt_nonneg _)
          _ = (M * 2) * ((g n / ((n : ℝ) + 1) ^ ((1 : ℝ) / 2)) * (v k * δ (k + 1))) := by
              dsimp [v]; rw [Real.div_rpow hk1.le hn1.le, ← Real.sqrt_eq_rpow ((k : ℝ) + 1)]
              field_simp [hk1.ne', (Real.rpow_pos_of_pos hn1 (1 / 2)).ne',
                (Real.sqrt_pos.mpr hlk2).ne']
              rw [Real.sq_sqrt hk1.le]
          _ ≤ (M * 2) * ((Real.sqrt (Real.log (n : ℝ)))⁻¹ * (v k * δ (k + 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgn_div
                (mul_nonneg (by positivity) hδ_nn)) (by positivity)
    calc g n * ∑ k ∈ Finset.Ico k₀ (n - 1), |w k - w (k + 1)| * |S (k + 1)|
        = ∑ k ∈ Finset.Ico k₀ (n - 1), g n * (|w k - w (k + 1)| * |S (k + 1)|) := Finset.mul_sum ..
      _ ≤ ∑ k ∈ Finset.Ico k₀ (n - 1),
            ((if k = 0 then (M * |S 1|) * (Real.sqrt (Real.log (n : ℝ)))⁻¹ else 0) +
              (M * 2) * ((Real.sqrt (Real.log (n : ℝ)))⁻¹ * (v k * δ (k + 1)))) :=
          Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.Ico k₀ (n - 1),
            if k = 0 then (M * |S 1|) * (Real.sqrt (Real.log (n : ℝ)))⁻¹ else 0) +
          (M * 2) * ((Real.sqrt (Real.log (n : ℝ)))⁻¹ *
            ∑ k ∈ Finset.Ico k₀ (n - 1), v k * δ (k + 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := add_le_add (by rw [Finset.sum_ite_eq']; split_ifs <;> [exact le_rfl; positivity])
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg
              (fun _ hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hk).2; omega))
              fun _ _ _ ↦ mul_nonneg (by positivity) (by dsimp [δ]; split_ifs <;> positivity))
            (inv_nonneg.mpr (Real.sqrt_nonneg _))) (by positivity))
  have hmain := mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg ((n : ℝ) / Real.log (n : ℝ)))
  change g n * _ ≤ _; linarith [hmain, hB1, hB2, hB3]

/-! ### 2. Superdiffusive-regime summability and remainder limits -/

private lemma eventually_inv_harmonicProd_mul_le {ρ : ℝ} {k₀ : ℕ} (hρ0 : 0 < ρ)
    (hk₀ : 2 * |ρ| ≤ (k₀ : ℝ) + 1) :
    ∃ N : ℕ, k₀ ≤ N ∧ ∀ k ≥ N,
      (harmonicProd ρ k₀ (k + 1) * ((k : ℝ) + 1))⁻¹ ≤
        (2 / harmonicProdConst ρ k₀) * (2 : ℝ) ^ ρ * ((k : ℝ) + 1) ^ (ρ - 1) := by
  have hc : 0 < harmonicProdConst ρ k₀ := harmonicProdConst_pos hk₀
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((tendsto_rpow_mul_harmonicProd hk₀).eventually (lt_mem_nhds (half_lt_self hc)))
  refine ⟨max N₁ k₀, le_max_right N₁ k₀, fun k hk ↦ ?_⟩
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  have hPpos : 0 < harmonicProd ρ k₀ (k + 1) := harmonicProd_pos_of_le hk₀ le_rfl (k + 1)
  have hlb := hN₁ (k + 1) (by omega)
  rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring] at hlb
  have hPinv :
      (harmonicProd ρ k₀ (k + 1))⁻¹ ≤ (2 / harmonicProdConst ρ k₀) * ((k : ℝ) + 2) ^ ρ := by
    rw [inv_le_iff_one_le_mul₀' hPpos]
    have hmul : (harmonicProdConst ρ k₀ / 2) * (2 / harmonicProdConst ρ k₀) = 1 := by
      field_simp [hc.ne']
    nlinarith [mul_le_mul_of_nonneg_left hlb.le (show 0 ≤ 2 / harmonicProdConst ρ k₀ by positivity)]
  have hpow2 : ((k : ℝ) + 2) ^ ρ ≤ (2 : ℝ) ^ ρ * ((k : ℝ) + 1) ^ ρ := by
    rw [← Real.mul_rpow zero_le_two hk1.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hρ0.le
  rw [mul_inv, Real.rpow_sub_one hk1.ne', div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_right
    (hPinv.trans (mul_le_mul_of_nonneg_left hpow2 (by positivity)))
    (inv_nonneg.mpr hk1.le)).trans_eq (by ring)

/-- **Superdiffusive inverse-square summability.** If `0 < ρ < 1 / 2`, `2 * |ρ| ≤ k₀ + 1`,
`q : ℕ → ℝ` is nonnegative, and its partial sums satisfy `∑_{k < m} q k = O(m)`, then
`(harmonicProd ρ k₀ (k + 1) * (k + 1))⁻¹ ^ 2 * q k` is summable. -/
theorem summable_inv_sq_harmonicProd_mul_of_sum_bigO {ρ : ℝ} {k₀ : ℕ} {q : ℕ → ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (hk₀ : 2 * |ρ| ≤ (k₀ : ℝ) + 1) (hq_nn : ∀ k, 0 ≤ q k)
    (hq : (fun m : ℕ ↦ ∑ k ∈ Finset.range m, q k) =O[atTop] fun m : ℕ ↦ (m : ℝ)) :
    Summable fun k : ℕ ↦ (harmonicProd ρ k₀ (k + 1) * ((k : ℝ) + 1))⁻¹ ^ 2 * q k := by
  have hc_pos : 0 < harmonicProdConst ρ k₀ := harmonicProdConst_pos hk₀
  have h2ρ_pos : 0 < 2 - 2 * ρ := by linarith
  obtain ⟨N₁, _, hinv⟩ := eventually_inv_harmonicProd_mul_le hρ0 hk₀
  obtain ⟨C, hC_ev⟩ := hq.bound
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hC_ev
  set N : ℕ := max (max N₁ N₂) (k₀ + 1)
  have hS_bound : ∀ m ≥ N, ∑ j ∈ Finset.range m, q j ≤ C * (m : ℝ) := fun m hm ↦ by
    have h := hN₂ m (by omega)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ hq_nn _),
      abs_of_nonneg (Nat.cast_nonneg m)] at h
  have hC_nn : 0 ≤ C := by
    have h0 := hS_bound N le_rfl
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    nlinarith [Finset.sum_nonneg (s := Finset.range N) fun k _ ↦ hq_nn k]
  have hp_sum : Summable fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ (2 - 2 * ρ) :=
    ((summable_nat_add_iff 1).mpr
      ((Real.summable_one_div_nat_rpow (p := 2 - 2 * ρ)).mpr (by linarith))).congr
      fun _ ↦ by push_cast; rfl
  have hq_rpow : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (2 * ρ - 2) * q k := by
    let S : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range m, q j
    let a : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ (2 * ρ - 2)
    have hdiff_le :
        ∀ k : ℕ, a k - a (k + 1) ≤ (2 - 2 * ρ) / ((k : ℝ) + 1) ^ (3 - 2 * ρ) := fun k ↦ by
      have hk1 : 0 < (k : ℝ) + 1 := by positivity
      obtain ⟨c, hc, hmvt⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (2 * ρ - 2))
        (fun x ↦ (2 * ρ - 2) * x ^ (2 * ρ - 3)) (by linarith : (k : ℝ) + 1 < (k : ℝ) + 2)
        (fun t ht ↦
          (Real.continuousAt_rpow_const t _ (Or.inl (by linarith [ht.1]))).continuousWithinAt)
        (fun t ht ↦ by simpa [show 2 * ρ - 2 - 1 = 2 * ρ - 3 by ring] using
          Real.hasDerivAt_rpow_const (p := 2 * ρ - 2) (Or.inl (by linarith [ht.1])))
      rw [show ((k : ℝ) + 2) - ((k : ℝ) + 1) = 1 by ring, div_one] at hmvt
      have hdeq : a k - a (k + 1) = (2 - 2 * ρ) * c ^ (2 * ρ - 3) := by
        dsimp [a]; rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring]; linarith
      rw [hdeq, show (2 - 2 * ρ) / ((k : ℝ) + 1) ^ (3 - 2 * ρ) =
        (2 - 2 * ρ) * ((k : ℝ) + 1) ^ (2 * ρ - 3) by
        rw [show (3 - 2 * ρ : ℝ) = -(2 * ρ - 3) by ring, Real.rpow_neg hk1.le, div_inv_eq_mul]]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hk1 hc.1.le (by linarith))
        (by linarith)
    refine (summable_nat_add_iff N).mp (summable_of_sum_range_le
      (fun _ ↦ mul_nonneg (by positivity) (hq_nn _))
      (c := C + (2 - 2 * ρ) * C * ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 - 2 * ρ)) fun n ↦ ?_)
    rw [sum_range_add_eq_sum_Ico (fun k : ℕ ↦ a k * q k) N n]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [zero_add, Finset.Ico_self, Finset.sum_empty]
      exact add_nonneg hC_nn (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity))
    · have hrew : ∑ k ∈ Finset.Ico N (n + N), a k * q k =
          ∑ k ∈ Finset.Ico N (n + N), a k * (S (k + 1) - S k) :=
        Finset.sum_congr rfl fun _ _ ↦ by dsimp [S]; rw [Finset.sum_range_succ]; ring
      rw [hrew, sum_Ico_mul_sub_eq_abel a S (by omega)]
      have h1 : a (n + N - 1) * S (n + N) ≤ C := by
        have heq : ((n + N - 1 : ℕ) : ℝ) + 1 = ((n + N : ℕ) : ℝ) := by
          exact_mod_cast (show (n + N - 1) + 1 = n + N by omega)
        have hpos : (0 : ℝ) < ((n + N : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + N by omega)
        calc
          a (n + N - 1) * S (n + N)
            ≤ ((n + N : ℕ) : ℝ) ^ (2 * ρ - 2) * (C * ((n + N : ℕ) : ℝ)) := by
              dsimp [a]; rw [heq]
              exact mul_le_mul_of_nonneg_left (hS_bound (n + N) (by omega)) (by positivity)
          _ = C * ((n + N : ℕ) : ℝ) ^ (2 * ρ - 1) := by
            rw [show (2 * ρ - 1 : ℝ) = (2 * ρ - 2) + 1 by ring, Real.rpow_add hpos,
              Real.rpow_one]; ring
          _ ≤ C := (mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos
            (by exact_mod_cast (show 1 ≤ n + N by omega)) (by linarith)) hC_nn).trans_eq
              (mul_one _)
      have h3 : ∑ k ∈ Finset.Ico N (n + N - 1), (a k - a (k + 1)) * S (k + 1) ≤
          (2 - 2 * ρ) * C * ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 - 2 * ρ) := by
        calc
          ∑ k ∈ Finset.Ico N (n + N - 1), (a k - a (k + 1)) * S (k + 1)
            ≤ ((2 - 2 * ρ) * C) *
                ∑ k ∈ Finset.Ico N (n + N - 1), (1 : ℝ) / ((k : ℝ) + 1) ^ (2 - 2 * ρ) := by
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk1 : 0 < (k : ℝ) + 1 := by positivity
              have hSk : S (k + 1) ≤ C * ((k : ℝ) + 1) := by
                simpa [Nat.cast_add, Nat.cast_one] using
                  hS_bound (k + 1) (by have := (Finset.mem_Ico.mp hk).1; omega)
              exact (mul_le_mul (hdiff_le k) hSk (Finset.sum_nonneg fun _ _ ↦ hq_nn _)
                (by positivity)).trans_eq (by
                  rw [show (3 - 2 * ρ : ℝ) = (2 - 2 * ρ) + 1 by ring, Real.rpow_add hk1,
                    Real.rpow_one]
                  field_simp [hk1.ne', (Real.rpow_pos_of_pos hk1 (2 - 2 * ρ)).ne'])
          _ ≤ _ := mul_le_mul_of_nonneg_left (hp_sum.sum_le_tsum _ fun _ _ ↦ by positivity)
              (by positivity)
      linarith [show 0 ≤ a N * S N from
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hq_nn _)]
  refine (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (sq_nonneg _) (hq_nn _)) (fun d ↦ ?_)
    (((summable_nat_add_iff N).mpr hq_rpow).mul_left
      ((2 / harmonicProdConst ρ k₀) ^ 2 * (2 : ℝ) ^ (2 * ρ))))
  have hk1 : 0 < ((d + N : ℕ) : ℝ) + 1 := by positivity
  have hPpos : 0 < harmonicProd ρ k₀ (d + N + 1) := harmonicProd_pos_of_le hk₀ le_rfl _
  have hsq : (harmonicProd ρ k₀ (d + N + 1) * (((d + N : ℕ) : ℝ) + 1))⁻¹ ^ 2 ≤
      (2 / harmonicProdConst ρ k₀) ^ 2 * (2 : ℝ) ^ (2 * ρ) *
        (((d + N : ℕ) : ℝ) + 1) ^ (2 * ρ - 2) := by
    refine (pow_le_pow_left₀ (inv_nonneg.mpr (mul_nonneg hPpos.le hk1.le))
      (hinv (d + N) (by omega)) 2).trans_eq ?_
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ρ) 2, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast ((((d + N : ℕ) : ℝ) + 1) ^ (ρ - 1)) 2, ← Real.rpow_mul hk1.le,
      show ρ * (2 : ℕ) = 2 * ρ by push_cast; ring,
      show (ρ - 1) * (2 : ℕ) = 2 * ρ - 2 by push_cast; ring]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hsq (hq_nn (d + N))

/-- **Superdiffusive remainder convergence.** If `0 < ρ`, `ρ ≤ lam`, `2 * |lam| ≤ k₀ + 1`,
`0 < δ₀`, and `∑_{k < m} r k = o(m ^ (1 - ρ - δ₀))`, then there exists `S : ℝ` such that
`lam > ρ → S = 0` and
`n ^ ρ * ∑_{k = k₀}^{n - 1} harmonicProd lam (k + 1) n * (r k / (k + 1)) → S`. -/
theorem exists_tendsto_superdiffusive_harmonicProd_rem {ρ lam δ₀ : ℝ} {k₀ : ℕ} {r : ℕ → ℝ}
    (hρ0 : 0 < ρ) (hρlam : ρ ≤ lam) (hk₀ : 2 * |lam| ≤ (k₀ : ℝ) + 1) (hδ₀ : 0 < δ₀)
    (hr : (fun m : ℕ ↦ ∑ k ∈ Finset.range m, r k) =o[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ (1 - ρ - δ₀)) :
    ∃ S : ℝ, (lam > ρ → S = 0) ∧
      Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ρ) *
          ∑ k ∈ Finset.Ico k₀ n, harmonicProd lam (k + 1) n * (r k / ((k : ℝ) + 1)))
        atTop (𝓝 S) := by
  let A : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.range m, r k
  obtain ⟨B, hB_ev⟩ := hr.isBigO.bound
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hB_ev
  have hA_ev : ∀ m ≥ max N₀ 1, |A m| ≤ B * (m : ℝ) ^ (1 - ρ - δ₀) := fun m hm ↦ by
    have h := hN₀ m ((le_max_left N₀ 1).trans hm)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)] at h
  have hB_nn : 0 ≤ B := by
    have h0 := hA_ev (max N₀ 1) le_rfl
    have hpos : 0 < ((max N₀ 1 : ℕ) : ℝ) ^ (1 - ρ - δ₀) :=
      Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < max N₀ 1 by omega)) _
    nlinarith [abs_nonneg (A (max N₀ 1))]
  have hA_shift : ∀ k ≥ max N₀ 1, |A (k + 1)| ≤ B * ((k : ℝ) + 1) ^ (1 - ρ - δ₀) := fun k hk ↦ by
    simpa [Nat.cast_add, Nat.cast_one] using hA_ev (k + 1) (by omega)
  have hlam_pos : 0 < lam := lt_of_lt_of_le hρ0 hρlam
  rcases hρlam.eq_or_lt with rfl | hlam_gt
  · let u : ℕ → ℝ := fun k ↦ (harmonicProd ρ k₀ (k + 1) * ((k : ℝ) + 1))⁻¹
    have hc_pos : 0 < harmonicProdConst ρ k₀ := harmonicProdConst_pos hk₀
    obtain ⟨N₁, hN₁k₀, hu_le⟩ := eventually_inv_harmonicProd_mul_le hρ0 hk₀
    set C_u : ℝ := (2 / harmonicProdConst ρ k₀) * (2 : ℝ) ^ ρ
    have hCu_nn : 0 ≤ C_u := by dsimp [C_u]; positivity
    have hu_diff :
        ∀ k ≥ N₁, |u k - u (k + 1)| ≤ (C_u * (1 + ρ) * 2) * ((k : ℝ) + 1) ^ (ρ - 2) := by
      intro k hk
      have hk1 : 0 < (k : ℝ) + 1 := by positivity
      have hk2 : 0 < (k : ℝ) + 2 := by positivity
      have hP1 : 0 < harmonicProd ρ k₀ (k + 1) := harmonicProd_pos_of_le hk₀ le_rfl (k + 1)
      have hfac : 1 / 2 ≤ 1 - ρ / ((k : ℝ) + 2) := by
        have h2ρ : 2 * ρ ≤ (k₀ : ℝ) + 1 := by rwa [abs_of_pos hρ0] at hk₀
        have hk_ge : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hN₁k₀.trans hk
        have hdiv : ρ / ((k : ℝ) + 2) ≤ 1 / 2 :=
          (div_le_div_iff₀ hk2 zero_lt_two).mpr (by linarith)
        linarith
      have hfac_pos : 0 < 1 - ρ / ((k : ℝ) + 2) := by linarith
      have hstep : harmonicProd ρ k₀ (k + 2) =
          harmonicProd ρ k₀ (k + 1) * (1 - ρ / ((k : ℝ) + 2)) := by
        simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using
          harmonicProd_succ_right ρ (show k₀ ≤ k + 1 by omega)
      have hdeq : u k - u (k + 1) =
          u k * ((1 - ρ) / ((1 - ρ / ((k : ℝ) + 2)) * ((k : ℝ) + 2))) := by
        dsimp [u]; rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring, hstep]
        have hnz : (k : ℝ) + 2 - ρ ≠ 0 := by
          have := (div_le_iff₀ hk2).mp (show ρ / ((k : ℝ) + 2) ≤ 1 / 2 by linarith)
          linarith
        field_simp [hP1.ne', hk1.ne', hk2.ne', hfac_pos.ne', hnz]; ring
      rw [hdeq, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hP1 hk1)),
        abs_div, abs_of_pos (mul_pos hfac_pos hk2)]
      have habs_sub : |1 - ρ| ≤ 1 + ρ := by
        have := abs_sub (1 : ℝ) ρ; rw [abs_one, abs_of_pos hρ0] at this; exact this
      have hfrac : |1 - ρ| / ((1 - ρ / ((k : ℝ) + 2)) * ((k : ℝ) + 2)) ≤
          ((1 + ρ) * 2) / ((k : ℝ) + 1) :=
        (div_le_div₀ (by positivity) habs_sub (by positivity)
          (by nlinarith : (1 / 2) * ((k : ℝ) + 1) ≤
            (1 - ρ / ((k : ℝ) + 2)) * ((k : ℝ) + 2))).trans_eq
          (by field_simp [hk1.ne'])
      have hmul_eq : (C_u * ((k : ℝ) + 1) ^ (ρ - 1)) * (((1 + ρ) * 2) / ((k : ℝ) + 1)) =
          (C_u * (1 + ρ) * 2) * ((k : ℝ) + 1) ^ (ρ - 2) := by
        rw [show (ρ - 1 : ℝ) = (ρ - 2) + 1 by ring, Real.rpow_add_one hk1.ne']
        field_simp [hk1.ne']
      exact (mul_le_mul (hu_le k hk) hfrac (by positivity) (by positivity)).trans_eq hmul_eq
    set K₀ := max (max N₀ 1) N₁
    have htail : Summable fun k : ℕ ↦ (u k - u (k + 1)) * A (k + 1) := by
      have hp : Summable fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ (1 + δ₀) :=
        ((summable_nat_add_iff 1).mpr
          ((Real.summable_one_div_nat_rpow (p := 1 + δ₀)).mpr (by linarith))).congr
          fun _ ↦ by push_cast; rfl
      refine (summable_nat_add_iff K₀).mp (Summable.of_norm_bounded
        (((summable_nat_add_iff K₀).mpr hp).mul_left (C_u * (1 + ρ) * 2 * B)) fun d ↦ ?_)
      have hk1 : 0 < ((d + K₀ : ℕ) : ℝ) + 1 := by positivity
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hu_diff (d + K₀) (by omega)) (hA_shift (d + K₀) (by omega))
        (abs_nonneg _) (by positivity)).trans_eq (by
          rw [mul_assoc, ← mul_assoc _ B, mul_comm _ B, mul_assoc B, ← Real.rpow_add hk1,
            show (ρ - 2) + (1 - ρ - δ₀) = -(1 + δ₀) by ring, Real.rpow_neg hk1.le, one_div]; ring)
    have hub_bdry : Tendsto (fun n : ℕ ↦ (C_u * B) * (n : ℝ) ^ (-δ₀)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hδ₀).comp tendsto_natCast_atTop_atTop).const_mul
        (C_u * B)
    have hbdry : Tendsto (fun n : ℕ ↦ u (n - 1) * A n) atTop (𝓝 0) :=
      squeeze_zero_norm' (eventually_ge_atTop (K₀ + 1) |>.mono fun n hn ↦ by
        have hn_eq : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
          exact_mod_cast (show (n - 1) + 1 = n by omega)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hu_n := hu_le (n - 1) (by omega); rw [hn_eq] at hu_n
        have hP_pos := harmonicProd_pos_of_le hk₀ le_rfl (n - 1 + 1)
        have hu_pos : 0 < u (n - 1) := inv_pos.mpr (mul_pos hP_pos (by positivity))
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hu_pos]
        dsimp only [u]; rw [hn_eq]
        refine (mul_le_mul hu_n (hA_ev n (by omega)) (abs_nonneg _) (by positivity)).trans_eq ?_
        rw [show C_u * (n : ℝ) ^ (ρ - 1) * (B * (n : ℝ) ^ (1 - ρ - δ₀)) =
          (C_u * B) * ((n : ℝ) ^ (ρ - 1) * (n : ℝ) ^ (1 - ρ - δ₀)) by ring,
          ← Real.rpow_add hn_pos]; congr 2; ring) hub_bdry
    set L : ℝ := -(u k₀ * A k₀) + ((∑' k : ℕ, (u k - u (k + 1)) * A (k + 1)) -
        ∑ k ∈ Finset.range k₀, (u k - u (k + 1)) * A (k + 1))
    have hL : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Ico k₀ n, u k * r k) atTop (𝓝 L) := by
      have ht_sum : Tendsto
          (fun n : ℕ ↦ ∑ k ∈ Finset.Ico k₀ (n - 1), (u k - u (k + 1)) * A (k + 1))
          atTop (𝓝 ((∑' k : ℕ, (u k - u (k + 1)) * A (k + 1)) -
            ∑ k ∈ Finset.range k₀, (u k - u (k + 1)) * A (k + 1))) :=
        ((htail.hasSum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat 1)).sub
          tendsto_const_nhds).congr' (eventually_ge_atTop (k₀ + 1) |>.mono fun n hn ↦ by
            dsimp only [Function.comp_def]
            rw [← Finset.sum_range_add_sum_Ico _ (show k₀ ≤ n - 1 by omega)]; ring)
      have hcomb := (hbdry.sub (tendsto_const_nhds (x := u k₀ * A k₀))).add ht_sum
      rw [zero_sub] at hcomb
      exact hcomb.congr' (eventually_ge_atTop (k₀ + 1) |>.mono fun n hn ↦ by
        dsimp only; symm
        rw [show ∑ k ∈ Finset.Ico k₀ n, u k * r k =
            ∑ k ∈ Finset.Ico k₀ n, u k * (A (k + 1) - A k) from
          Finset.sum_congr rfl fun _ _ ↦ by dsimp [A]; rw [Finset.sum_range_succ]; ring,
          sum_Ico_mul_sub_eq_abel u A (by omega)])
    refine ⟨harmonicProdConst ρ k₀ * L, fun h ↦ absurd h (lt_irrefl ρ), ?_⟩
    have hP_sc : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ρ * harmonicProd ρ k₀ n) atTop
        (𝓝 (harmonicProdConst ρ k₀)) := by
      have hrat : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) ^ ρ) atTop (𝓝 1) := by
        have hc : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) ^ ρ) atTop (𝓝 ((1 : ℝ) ^ ρ)) :=
          (Real.continuousAt_rpow_const 1 ρ (Or.inl one_ne_zero)).tendsto.comp
            tendsto_nat_div_succ
        rwa [Real.one_rpow] at hc
      have hm : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) ^ ρ *
          (((n : ℝ) + 1) ^ ρ * harmonicProd ρ k₀ n)) atTop (𝓝 (harmonicProdConst ρ k₀)) := by
        simpa [one_mul] using hrat.mul (tendsto_rpow_mul_harmonicProd hk₀)
      exact hm.congr' (eventually_ge_atTop 1 |>.mono fun n _ ↦ by
        have hn1 : 0 < (n : ℝ) + 1 := by positivity
        rw [Real.div_rpow (Nat.cast_nonneg n) hn1.le, ← mul_assoc,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn1 ρ).ne'])
    exact (hP_sc.mul hL).congr' (eventually_ge_atTop k₀ |>.mono fun n _ ↦ by
      rw [mul_assoc, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨hkk₀, hkn⟩ := Finset.mem_Ico.mp hk
      have hPpos := harmonicProd_pos_of_le hk₀ le_rfl (k + 1)
      have hk1 : 0 < (k : ℝ) + 1 := by positivity
      dsimp [u]
      rw [← harmonicProd_mul ρ (hkk₀.trans k.le_succ) hkn]; field_simp [hPpos.ne', hk1.ne'])
  · refine ⟨0, fun _ ↦ rfl, ?_⟩
    obtain ⟨C₀, hC₀, hbound⟩ := exists_harmonicProd_le_div_rpow hk₀
    obtain ⟨M, hM, hdiff⟩ := exists_abs_harmonicProd_step_diff_le hk₀
    set K₀ := max (max N₀ 1) k₀
    set C_hd : ℝ := M * ∑ k ∈ Finset.Ico k₀ K₀, ((k : ℝ) + 1) ^ (lam - 2) * |A (k + 1)|
    set δ : ℝ := min δ₀ ((lam - ρ) / 2)
    have hδ : 0 < δ := lt_min hδ₀ (half_pos (sub_pos.mpr hlam_gt))
    have hα : 0 < lam - ρ - δ := by linarith [min_le_right δ₀ ((lam - ρ) / 2)]
    have hE4 : Tendsto (fun n : ℕ ↦ (M * B) * ((n : ℝ) + 1) ^ (-δ) *
        ((∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ (lam - ρ - δ - 1)) /
          ((n : ℝ) + 1) ^ (lam - ρ - δ))) atTop (𝓝 0) := by
      have hu : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (lam - ρ - δ - 1) /
          ((k : ℝ) + 1) ^ (lam - ρ - δ - 1)) atTop (𝓝 1) :=
        tendsto_const_nhds.congr fun _ ↦
          (div_self (Real.rpow_pos_of_pos (by positivity) _).ne').symm
      simpa using (((tendsto_rpow_neg_atTop hδ).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).const_mul (M * B)).mul
        (tendsto_sum_div_rpow_of_tendsto hα hu)
    have hupper : Tendsto (fun n : ℕ ↦
        (C₀ * |A k₀| * ((k₀ : ℝ) + 1) ^ (lam - 1) + C_hd) * (n : ℝ) ^ (-(lam - ρ)) +
          (C₀ * B) * (n : ℝ) ^ (-δ₀) + (M * B) * ((n : ℝ) + 1) ^ (-δ) *
            ((∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ (lam - ρ - δ - 1)) /
              ((n : ℝ) + 1) ^ (lam - ρ - δ))) atTop (𝓝 0) := by
      simpa using ((((tendsto_rpow_neg_atTop (sub_pos.mpr hlam_gt)).comp
        tendsto_natCast_atTop_atTop).const_mul _).add
        (((tendsto_rpow_neg_atTop hδ₀).comp tendsto_natCast_atTop_atTop).const_mul _)).add hE4
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [eventually_ge_atTop (K₀ + 2)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    let w : ℕ → ℝ := fun k ↦ harmonicProd lam (k + 1) n / ((k : ℝ) + 1)
    rw [show ∑ k ∈ Finset.Ico k₀ n, harmonicProd lam (k + 1) n * (r k / ((k : ℝ) + 1)) =
        ∑ k ∈ Finset.Ico k₀ n, w k * (A (k + 1) - A k) from
        Finset.sum_congr rfl fun _ _ ↦ by dsimp [w, A]; rw [Finset.sum_range_succ]; ring,
      sum_Ico_mul_sub_eq_abel w A (by omega)]
    have htri : |w (n - 1) * A n - w k₀ * A k₀ +
        ∑ k ∈ Finset.Ico k₀ (n - 1), (w k - w (k + 1)) * A (k + 1)| ≤
        |w (n - 1)| * |A n| + |w k₀| * |A k₀| +
          ∑ k ∈ Finset.Ico k₀ (n - 1), |w k - w (k + 1)| * |A (k + 1)| :=
      (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (by rw [abs_mul, abs_mul]))
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [abs_mul])))
    have hnr : (n : ℝ) ^ ρ / ((n : ℝ) + 1) ^ lam ≤ (n : ℝ) ^ (-(lam - ρ)) :=
      (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hn_pos lam)
        (Real.rpow_le_rpow hn_pos.le (by linarith) hlam_pos.le)).trans_eq
        (by rw [← Real.rpow_sub hn_pos]; congr 1; ring)
    have hT2 : (n : ℝ) ^ ρ * (|w k₀| * |A k₀|) ≤
        (C₀ * |A k₀| * ((k₀ : ℝ) + 1) ^ (lam - 1)) * (n : ℝ) ^ (-(lam - ρ)) := by
      have hk01 : 0 < (k₀ : ℝ) + 1 := by positivity
      have hw0 : |w k₀| ≤ C₀ * ((k₀ : ℝ) + 1) ^ (lam - 1) / ((n : ℝ) + 1) ^ lam := by
        rw [abs_of_pos (div_pos (harmonicProd_pos_of_le hk₀ k₀.le_succ n) hk01)]
        exact (div_le_div_of_nonneg_right (hbound k₀ le_rfl n (by omega)) hk01.le).trans_eq
          (by rw [Real.div_rpow hk01.le hn1.le, Real.rpow_sub_one hk01.ne']; ring)
      exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw0 (abs_nonneg _))
        (by positivity)).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hnr (by positivity))
    have hT1 : (n : ℝ) ^ ρ * (|w (n - 1)| * |A n|) ≤ (C₀ * B) * (n : ℝ) ^ (-δ₀) := by
      have hn_eq : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        exact_mod_cast (show (n - 1) + 1 = n by omega)
      have hw_n : |w (n - 1)| ≤ C₀ / (n : ℝ) := by
        have hb := hbound (n - 1) (by omega) n (by omega); rw [hn_eq] at hb
        change |harmonicProd lam (n - 1 + 1) n / (((n - 1 : ℕ) : ℝ) + 1)| ≤ C₀ / (n : ℝ)
        rw [hn_eq, abs_of_pos (div_pos (harmonicProd_pos_of_le hk₀ (by omega) n) hn_pos)]
        exact div_le_div_of_nonneg_right (hb.trans ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_one (by positivity) ((div_le_one hn1).mpr (by linarith)) hlam_pos.le)
          hC₀.le).trans_eq (mul_one _))) hn_pos.le
      exact (mul_le_mul_of_nonneg_left (mul_le_mul hw_n (hA_ev n (by omega)) (abs_nonneg _)
        (by positivity)) (by positivity)).trans_eq (by
          rw [show (n : ℝ) ^ ρ * (C₀ / (n : ℝ) * (B * (n : ℝ) ^ (1 - ρ - δ₀))) =
            (C₀ * B) * ((n : ℝ) ^ ρ * (n : ℝ) ^ (1 - ρ - δ₀) / (n : ℝ)) by ring,
            ← Real.rpow_add hn_pos, ← Real.rpow_sub_one hn_pos.ne']; congr 2; ring)
    have hdw : ∀ k ∈ Finset.Ico k₀ (n - 1),
        |w k - w (k + 1)| ≤ M * ((k : ℝ) + 1) ^ (lam - 2) / ((n : ℝ) + 1) ^ lam := fun k hk ↦ by
      have hk1 : 0 < (k : ℝ) + 1 := by positivity
      rw [show w (k + 1) = harmonicProd lam (k + 2) n / ((k : ℝ) + 2) by
        dsimp [w]; push_cast; ring_nf]
      exact (hdiff k (Finset.mem_Ico.mp hk).1 n
        (by have := (Finset.mem_Ico.mp hk).2; omega)).trans_eq
        (by rw [Real.div_rpow hk1.le hn1.le, Real.rpow_sub hk1, Real.rpow_two]; ring)
    have hHead : (n : ℝ) ^ ρ * ∑ k ∈ Finset.Ico k₀ K₀, |w k - w (k + 1)| * |A (k + 1)| ≤
        C_hd * (n : ℝ) ^ (-(lam - ρ)) := by
      have h1 : (n : ℝ) ^ ρ * ∑ k ∈ Finset.Ico k₀ K₀, |w k - w (k + 1)| * |A (k + 1)| ≤
          C_hd * ((n : ℝ) ^ ρ / ((n : ℝ) + 1) ^ lam) := by
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
          (hdw k (Finset.Ico_subset_Ico_right (by omega) hk)) (abs_nonneg _))
          (by positivity)).trans_eq ?_
        dsimp [C_hd]; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      exact h1.trans (mul_le_mul_of_nonneg_left hnr
        (mul_nonneg hM.le (Finset.sum_nonneg fun _ _ ↦ by positivity)))
    have hTail : (n : ℝ) ^ ρ * ∑ k ∈ Finset.Ico K₀ (n - 1), |w k - w (k + 1)| * |A (k + 1)| ≤
        (M * B) * ((n : ℝ) + 1) ^ (-δ) *
          ((∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ (lam - ρ - δ - 1)) /
            ((n : ℝ) + 1) ^ (lam - ρ - δ)) := by
      have hs : ∑ k ∈ Finset.Ico K₀ (n - 1), |w k - w (k + 1)| * |A (k + 1)| ≤
          (M * B / ((n : ℝ) + 1) ^ lam) *
            ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ (lam - ρ - δ - 1) := by
        calc
          ∑ k ∈ Finset.Ico K₀ (n - 1), |w k - w (k + 1)| * |A (k + 1)|
            ≤ ∑ k ∈ Finset.Ico K₀ (n - 1),
                (M * B / ((n : ℝ) + 1) ^ lam) * ((k : ℝ) + 1) ^ (lam - ρ - δ - 1) :=
              Finset.sum_le_sum fun k hk ↦ by
                have hk1 : 0 < (k : ℝ) + 1 := by positivity
                have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
                have hAk : |A (k + 1)| ≤ B * ((k : ℝ) + 1) ^ (1 - ρ - δ) :=
                  (hA_shift k (by have := (Finset.mem_Ico.mp hk).1; omega)).trans
                    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith)
                      (by linarith [min_le_left δ₀ ((lam - ρ) / 2)])) hB_nn)
                refine (mul_le_mul (hdw k (Finset.Ico_subset_Ico_left (by omega) hk)) hAk
                  (abs_nonneg _) (by positivity)).trans_eq ?_
                rw [show M * ((k : ℝ) + 1) ^ (lam - 2) / ((n : ℝ) + 1) ^ lam *
                    (B * ((k : ℝ) + 1) ^ (1 - ρ - δ)) =
                  (M * B / ((n : ℝ) + 1) ^ lam) *
                    (((k : ℝ) + 1) ^ (lam - 2) * ((k : ℝ) + 1) ^ (1 - ρ - δ)) by ring,
                  ← Real.rpow_add hk1]; congr 2; ring
          _ ≤ (M * B / ((n : ℝ) + 1) ^ lam) *
                ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ (lam - ρ - δ - 1) := by
              rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                (fun _ hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hk).2; omega))
                fun _ _ _ ↦ by positivity) (by positivity)
      exact (mul_le_mul
        (Real.rpow_le_rpow hn_pos.le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1) hρ0.le) hs
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).trans_eq (by
          have hexp : ((n : ℝ) + 1) ^ ρ / ((n : ℝ) + 1) ^ lam =
              ((n : ℝ) + 1) ^ (-δ) / ((n : ℝ) + 1) ^ (lam - ρ - δ) := by
            rw [← Real.rpow_sub hn1, ← Real.rpow_sub hn1]; congr 1; ring
          rw [← mul_assoc, show ((n : ℝ) + 1) ^ ρ * (M * B / ((n : ℝ) + 1) ^ lam) =
            (M * B) * (((n : ℝ) + 1) ^ ρ / ((n : ℝ) + 1) ^ lam) by ring, hexp]; ring)
    have hsplit : ∑ k ∈ Finset.Ico k₀ (n - 1), |w k - w (k + 1)| * |A (k + 1)| =
        ∑ k ∈ Finset.Ico k₀ K₀, |w k - w (k + 1)| * |A (k + 1)| +
          ∑ k ∈ Finset.Ico K₀ (n - 1), |w k - w (k + 1)| * |A (k + 1)| :=
      (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
    have hmain := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ (n : ℝ) ^ ρ)
    rw [hsplit] at hmain; simp only [mul_add] at hmain; linarith [hmain, hT1, hT2, hHead, hTail]

/-! ### 3. Concrete witnesses and threshold sharpness -/

/-- Explicit critical integral witness at `a = 1`: `T⁻¹ * ∫_{0}^{T} 1 du → 1`. -/
theorem tendsto_critical_exp_integral_one :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ _ in (0 : ℝ)..T, (1 : ℝ)) atTop (𝓝 1) := by
  simpa using tendsto_critical_exp_integral (a := 1) le_rfl

/-- Explicit sub-critical integral witness at `a = 2`: `T⁻¹ * ∫_{0}^{T} exp(-u) du → 0`. -/
theorem tendsto_critical_exp_integral_two :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ u in (0 : ℝ)..T, Real.exp (-u)) atTop (𝓝 0) := by
  simpa only [show -(2 - (1 : ℝ)) = -1 by norm_num, neg_one_mul, ↓reduceIte,
    (by norm_num : (2 : ℝ) ≠ 1)] using tendsto_critical_exp_integral (a := 2) (by norm_num)

/-- Sharpness of the superdiffusive threshold `ρ < 1 / 2`: at `ρ = 1 / 2` with `q k = 1`,
`(harmonicProd (1 / 2) k₀ (k + 1) * (k + 1))⁻¹ ^ 2` is not summable for any `k₀ : ℕ`. -/
theorem not_summable_inv_sq_harmonicProd_half (k₀ : ℕ) :
    ¬ Summable fun k : ℕ ↦ (harmonicProd (1 / 2) k₀ (k + 1) * ((k : ℝ) + 1))⁻¹ ^ 2 := by
  have hk₀ : 2 * |(1 : ℝ) / 2| ≤ (k₀ : ℝ) + 1 := by
    rw [abs_of_pos (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) k₀]
  set B : ℝ := harmonicProdConst (1 / 2) k₀ + 1
  have hB : 0 < B := add_pos (harmonicProdConst_pos hk₀) zero_lt_one
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_rpow_mul_harmonicProd hk₀).eventually (gt_mem_nhds (lt_add_one _)))
  intro hsum; have hdiv : Summable fun d : ℕ ↦ (1 / B ^ 2) * (1 / (((d + N : ℕ) : ℝ) + 1)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun d ↦ by
      set k := d + N; have hk1 : 0 < (k : ℝ) + 1 := by positivity
      have hPpos : 0 < harmonicProd (1 / 2) k₀ (k + 1) := harmonicProd_pos_of_le hk₀ le_rfl (k + 1)
      have hlt := hN (k + 1) (by omega)
      rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring] at hlt
      have h1 : harmonicProd (1 / 2) k₀ (k + 1) ≤ B / ((k : ℝ) + 2) ^ ((1 : ℝ) / 2) :=
        (le_div_iff₀' (by positivity)).mpr hlt.le
      have h2 :
          ((k : ℝ) + 1) / ((k : ℝ) + 2) ^ ((1 : ℝ) / 2) ≤ ((k : ℝ) + 1) ^ ((1 : ℝ) / 2) := by
        rw [div_le_iff₀ (by positivity)]
        calc (k : ℝ) + 1 = ((k : ℝ) + 1) ^ ((1 : ℝ) / 2) * ((k : ℝ) + 1) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_add hk1]; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hk1.le (by linarith) (by norm_num)) (by positivity)
      have hP_le : harmonicProd (1 / 2) k₀ (k + 1) * ((k : ℝ) + 1) ≤
          B * ((k : ℝ) + 1) ^ ((1 : ℝ) / 2) :=
        ((mul_le_mul_of_nonneg_right h1 hk1.le).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_left h2 (by positivity))
      have hsq : (harmonicProd (1 / 2) k₀ (k + 1) * ((k : ℝ) + 1)) ^ 2 ≤ B ^ 2 * ((k : ℝ) + 1) :=
        (pow_le_pow_left₀ (by positivity) hP_le 2).trans_eq (by
          rw [mul_pow, ← Real.rpow_natCast (((k : ℝ) + 1) ^ ((1 : ℝ) / 2)) 2,
            ← Real.rpow_mul hk1.le]; norm_num)
      rw [show 1 / B ^ 2 * (1 / ((k : ℝ) + 1)) = (B ^ 2 * ((k : ℝ) + 1))⁻¹ by
        rw [one_div, one_div, ← mul_inv], inv_pow]
      exact inv_anti₀ (pow_pos (mul_pos hPpos hk1) 2) hsq) ((summable_nat_add_iff N).mpr hsum)
  have hharm : Summable fun d : ℕ ↦ (((d + N : ℕ) : ℝ) + 1)⁻¹ :=
    (hdiv.mul_left (B ^ 2)).congr fun _ ↦ by
      rw [one_div, one_div, ← mul_assoc, mul_inv_cancel₀ (pow_pos (by positivity) 2).ne', one_mul]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp
    (((summable_nat_add_iff N).mp hharm).congr fun _ ↦ by push_cast; rfl))

end ProbabilityTheory
