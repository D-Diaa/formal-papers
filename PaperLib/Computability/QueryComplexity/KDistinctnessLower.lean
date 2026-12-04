module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Computability.QueryComplexity.ApproxDegBenchmarks
public import PaperLib.Computability.QueryComplexity.ApproximateDegreeDual

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import PaperLib.Computability.QueryComplexity.FrequencyDualTruncation
import PaperLib.Computability.QueryComplexity.FrequencySymmetrization
import PaperLib.Computability.QueryComplexity.LagrangeGridDual
import PaperLib.Computability.QueryComplexity.SurjectivityLower
import PaperLib.Computability.QueryComplexity.ThresholdGridDual

/-!
# Approximate Degree Lower Bound for $k$-Element Distinctness

This module proves unconditionally (under standard Lean axioms) the Mande–Thaler–Zhu approximate
degree lower bound $\widetilde{\deg}_{1/3}(k\mathrm{ED}_{2^b, 2^b}) \ge
C (2^b)^{3/4 - 1/(4k)}$ uniformly for every integer $k \ge 2$ and all $b \ge b_0$, combining
uniform $S_N \times S_N$ power-sum frequency symmetrization, the scaled symmetric outer dual,
Family B, one-sided Sherstov reweighting, and high-weight truncation.

## Main results

* `PaperLib.QueryComplexity.mtz_kED_apdeg_lower`: $\Omega_k((2^b)^{3/4 - 1/(4k)})$ approximate
  degree lower bound for $k\mathrm{ED}_{2^b, 2^b}$ for all $k \ge 2$.

## References

* [N. S. Mande, J. Thaler, S. Zhu, *Improved approximate degree bounds for $k$-distinctness*,
  15th Conference on the Theory of Quantum Computation, Communication and Cryptography (TQC 2020),
  LIPIcs 158, pp. 2:1–2:22; DOI: 10.4230/LIPIcs.TQC.2020.2]
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.BitString Polynomial

namespace PaperLib.QueryComplexity

/-! ### Helper 1: Sherstov reweighting normalization ratio -/

private lemma kED_sherstov_ratio {R' ell : ℕ} {ηp : ℝ} (hηp_nn : 0 ≤ ηp) (hηp_half : ηp ≤ 1 / 2)
    (hRη_ratio : Real.exp 1 * (R' : ℝ) * ηp ≤ (1 / 1000 : ℝ) * ((2 * ell + 1 : ℕ) : ℝ)) :
    let Z : ℝ := (Nat.factorial (2 * ell) : ℝ) * (1 - ηp) ^ R'
    1 ≤ sherstovWeightPoly (2 * ell) (fun _ : Fin R' => 1 - 2 * ηp) / Z ∧
    sherstovWeightPoly (2 * ell) (fun _ : Fin R' => 1 - 2 * ηp) / Z ≤ 1 + 1 / 100 := by
  intro Z
  have h1mη_pos : 0 < (1 - ηp) ^ R' := pow_pos (by linarith) R'
  have hZ_pos : 0 < Z := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) h1mη_pos
  have h1mη_ge : Real.exp (-(2 * (R' : ℝ) * ηp)) ≤ (1 - ηp) ^ R' := by
    have h1 := exp_neg_two_mul_le_one_sub hηp_nn hηp_half
    calc Real.exp (-(2 * (R' : ℝ) * ηp)) = (Real.exp (-2 * ηp)) ^ R' := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 - ηp) ^ R' := pow_le_pow_left₀ (Real.exp_nonneg _) h1 R'
  obtain ⟨_, _, _, hsw_const⟩ := sherstovWeightPoly_spec (m := R') (k := 2 * ell) (even_two_mul ell)
  obtain ⟨hlo, hhi⟩ := hsw_const ηp hηp_nn (by linarith)
  constructor
  · rw [le_div_iff₀ hZ_pos, one_mul]; exact hlo
  · have hchoose_le : ηp ^ (2 * ell + 1) * (Nat.choose R' (2 * ell + 1) : ℝ) ≤
        (Real.exp 1 * (R' : ℝ) * ηp / ((2 * ell + 1 : ℕ) : ℝ)) ^ (2 * ell + 1) := by
      have hch : (Nat.choose R' (2 * ell + 1) : ℝ) ≤
          (R' : ℝ) ^ (2 * ell + 1) / ((2 * ell + 1).factorial : ℝ) := by
        have hdesc : (Nat.choose R' (2 * ell + 1) : ℝ) * ((2 * ell + 1).factorial : ℝ) =
            (R'.descFactorial (2 * ell + 1) : ℝ) := by
          have := Nat.descFactorial_eq_factorial_mul_choose R' (2 * ell + 1)
          exact_mod_cast (by linarith : Nat.choose R' (2 * ell + 1) * (2 * ell + 1).factorial =
            R'.descFactorial (2 * ell + 1))
        have hle : (R'.descFactorial (2 * ell + 1) : ℝ) ≤ (R' : ℝ) ^ (2 * ell + 1) := by
          exact_mod_cast Nat.descFactorial_le_pow R' (2 * ell + 1)
        rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]; linarith
      have hfac : ((2 * ell + 1 : ℕ) : ℝ) ^ (2 * ell + 1) / ((2 * ell + 1).factorial : ℝ) ≤
          (Real.exp 1) ^ (2 * ell + 1) := by
        have h1 := Real.pow_div_factorial_le_exp ((2 * ell + 1 : ℕ) : ℝ)
          (Nat.cast_nonneg _) (2 * ell + 1)
        rwa [show Real.exp ((2 * ell + 1 : ℕ) : ℝ) = (Real.exp 1) ^ (2 * ell + 1) by
          rw [← Real.exp_nat_mul, mul_one]] at h1
      have hne : ((2 * ell + 1 : ℕ) : ℝ) ^ (2 * ell + 1) ≠ 0 := by positivity
      calc ηp ^ (2 * ell + 1) * (Nat.choose R' (2 * ell + 1) : ℝ)
          ≤ ηp ^ (2 * ell + 1) * ((R' : ℝ) ^ (2 * ell + 1) / ((2 * ell + 1).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hch (pow_nonneg hηp_nn _)
        _ = ((R' : ℝ) * ηp / ((2 * ell + 1 : ℕ) : ℝ)) ^ (2 * ell + 1) *
              (((2 * ell + 1 : ℕ) : ℝ) ^ (2 * ell + 1) / ((2 * ell + 1).factorial : ℝ)) := by
            rw [div_pow, mul_pow]; field_simp [hne]
        _ ≤ ((R' : ℝ) * ηp / ((2 * ell + 1 : ℕ) : ℝ)) ^ (2 * ell + 1) *
              (Real.exp 1) ^ (2 * ell + 1) :=
            mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = (Real.exp 1 * (R' : ℝ) * ηp / ((2 * ell + 1 : ℕ) : ℝ)) ^ (2 * ell + 1) := by
            rw [← mul_pow]; congr 1; ring
    have herr_small : ηp ^ (2 * ell + 1) / (1 - ηp) ^ R' * (Nat.choose R' (2 * ell + 1) : ℝ) ≤
        1 / 100 := by
      have hrat : Real.exp 1 * (R' : ℝ) * ηp / ((2 * ell + 1 : ℕ) : ℝ) ≤ 1 / 1000 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos _))]; linarith
      have h2Rη : 2 * (R' : ℝ) * ηp ≤ ((2 * ell + 1 : ℕ) : ℝ) := by
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h1 : 2 * (R' : ℝ) * ηp ≤ Real.exp 1 * (R' : ℝ) * ηp :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he2 (Nat.cast_nonneg R')) hηp_nn
        linarith
      have hinv_le : ((1 - ηp) ^ R')⁻¹ ≤ (Real.exp 1) ^ (2 * ell + 1) := by
        calc ((1 - ηp) ^ R')⁻¹ ≤ (Real.exp (-(2 * (R' : ℝ) * ηp)))⁻¹ :=
              inv_anti₀ (Real.exp_pos _) h1mη_ge
          _ = Real.exp (2 * (R' : ℝ) * ηp) := by rw [Real.exp_neg, inv_inv]
          _ ≤ Real.exp ((2 * ell + 1 : ℕ) : ℝ) := Real.exp_le_exp.mpr h2Rη
          _ = (Real.exp 1) ^ (2 * ell + 1) := by rw [← Real.exp_nat_mul, mul_one]
      have hexp3 : Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num)
      calc ηp ^ (2 * ell + 1) / (1 - ηp) ^ R' * (Nat.choose R' (2 * ell + 1) : ℝ)
          = (ηp ^ (2 * ell + 1) * (Nat.choose R' (2 * ell + 1) : ℝ)) * ((1 - ηp) ^ R')⁻¹ := by ring
        _ ≤ (1 / 1000 : ℝ) ^ (2 * ell + 1) * (Real.exp 1) ^ (2 * ell + 1) :=
            mul_le_mul (hchoose_le.trans (pow_le_pow_left₀ (by positivity) hrat _))
              hinv_le (inv_nonneg.mpr h1mη_pos.le) (by positivity)
        _ = (Real.exp 1 / 1000) ^ (2 * ell + 1) := by rw [← mul_pow]; congr 1; ring
        _ ≤ (1 / 100 : ℝ) ^ (2 * ell + 1) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ (1 / 100 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 100 := pow_one _
    rw [div_le_iff₀ hZ_pos, mul_comm (1 + 1 / 100 : ℝ) Z]
    change sherstovWeightPoly (2 * ell) (fun _ : Fin R' => 1 - 2 * ηp) ≤
      Z * (1 + ηp ^ (2 * ell + 1) / (1 - ηp) ^ R' * (Nat.choose R' (2 * ell + 1) : ℝ)) at hhi
    exact hhi.trans (mul_le_mul_of_nonneg_left
      (show 1 + ηp ^ (2 * ell + 1) / (1 - ηp) ^ R' * (Nat.choose R' (2 * ell + 1) : ℝ) ≤
        1 + 1 / 100 by linarith) hZ_pos.le)

/-! ### Helper 2: Per-slice correlation bound for `kED` -/

private lemma kED_slice_corr {k R' T ell K : ℕ} {ω : Fin (T + 1) → ℝ} {ηp ηm : ℝ}
    (hK : 1 ≤ K) (hω_l1 : ∑ t : Fin (T + 1), |ω t| = 1) (hω_bal : ∑ t : Fin (T + 1), ω t = 0)
    (hηp_eq : ηp = ∑ t : Fin (T + 1), signedComponent ω false t * (if k ≤ t.1 then (1 : ℝ) else 0))
    (hηm_eq : ηm = ∑ t : Fin (T + 1), signedComponent ω true t * (if k ≤ t.1 then (1 : ℝ) else 0))
    (hηp_nn : 0 ≤ ηp) (hηp_half : ηp ≤ 1 / 2)
    (hηm_le1 : ηm ≤ 1) (hKηm : 20 ≤ (K : ℝ) * ηm)
    (hsw_ratio :
      let Z : ℝ := (Nat.factorial (2 * ell) : ℝ) * (1 - ηp) ^ R'
      1 ≤ sherstovWeightPoly (2 * ell) (fun _ : Fin R' => 1 - 2 * ηp) / Z ∧
      sherstovWeightPoly (2 * ell) (fun _ : Fin R' => 1 - 2 * ηp) / Z ≤ 1 + 1 / 100)
    (y : BitString R') (hy_supp : weight y = 0 ∨ K ≤ weight y) :
    let Z : ℝ := (Nat.factorial (2 * ell) : ℝ) * (1 - ηp) ^ R'
    let α : Bool → Fin (T + 1) → ℝ := fun b_sign t =>
      if b_sign then 1 - 2 * ηp else (if t.1 < k then 1 else -1)
    let F : (Fin R' → Fin (T + 1)) → Bool := fun w => decide (∀ r : Fin R', (w r).1 < k)
    |Z⁻¹ * (∑ w : Fin R' → Fin (T + 1), (∏ r : Fin R', signedComponent ω (y r) (w r)) *
        sherstovWeightPoly (2 * ell) (fun r => α (y r) (w r)) * signVal (F w)) -
      (-signVal (threshold R' 1 y))| ≤ 3 / 100 := by
  intro Z α F
  have h1mη_pos : 0 < (1 - ηp) ^ R' := pow_pos (by linarith) R'
  have hZ_pos : 0 < Z := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) h1mη_pos
  have hα_bd : ∀ b_sign t, -1 ≤ α b_sign t ∧ α b_sign t ≤ 1 := fun b_sign t => by
    cases b_sign <;> simp only [α, ↓reduceIte, Bool.false_eq_true]
    · split_ifs <;> norm_num
    · constructor <;> linarith
  have hα_mean : ∀ b_sign,
      ∑ t : Fin (T + 1), signedComponent ω b_sign t * α b_sign t = 1 - 2 * ηp := by
    intro b_sign; cases b_sign
    · have h1 : ∑ t : Fin (T + 1), signedComponent ω false t * (if t.1 < k then (1 : ℝ) else -1) =
          (∑ t : Fin (T + 1), signedComponent ω false t) - 2 * ηp := by
        rw [hηp_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => by
          by_cases htk : t.1 < k
          · have hnot : ¬ k ≤ t.1 := by omega
            simp [htk, hnot]
          · have hge : k ≤ t.1 := by omega
            simp [htk, hge]; ring
      simpa only [α, Bool.false_eq_true, ↓reduceIte,
        sum_signedComponent hω_l1 hω_bal false] using h1
    · simp only [α, ↓reduceIte, ← Finset.sum_mul,
        sum_signedComponent hω_l1 hω_bal true, one_mul]
  obtain ⟨hsw_nn, _, hsw_one, _⟩ :=
    sherstovWeightPoly_spec (m := R') (k := 2 * ell) (even_two_mul ell)
  set S_tot := Z⁻¹ * ∑ w : Fin R' → Fin (T + 1),
    (∏ r : Fin R', signedComponent ω (y r) (w r)) *
      sherstovWeightPoly (2 * ell) (fun r => α (y r) (w r))
  set S_true := Z⁻¹ * ∑ w : Fin R' → Fin (T + 1) with F w = true,
    (∏ r : Fin R', signedComponent ω (y r) (w r)) *
      sherstovWeightPoly (2 * ell) (fun r => α (y r) (w r))
  set S_false := Z⁻¹ * ∑ w : Fin R' → Fin (T + 1) with F w = false,
    (∏ r : Fin R', signedComponent ω (y r) (w r)) *
      sherstovWeightPoly (2 * ell) (fun r => α (y r) (w r))
  have hStot_eq : S_tot = sherstovWeightPoly (2 * ell) (fun _ : Fin R' => 1 - 2 * ηp) / Z := by
    simp only [S_tot]
    rw [sherstovWeightPoly_expect_prob (fun r t => signedComponent ω (y r) t)
      (fun r => sum_signedComponent hω_l1 hω_bal (y r)) (fun r t => α (y r) t)]
    simp_rw [hα_mean]; ring
  have hsplit_tot : S_tot = S_true + S_false := by
    simp only [S_tot, S_true, S_false, ← mul_add]
    congr 1
    have hfilt : (Finset.univ.filter fun w : Fin R' → Fin (T + 1) => ¬ F w = true) =
        Finset.univ.filter (fun w => F w = false) := by ext w; simp
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w => F w = true), hfilt]
  have hsplit_corr : Z⁻¹ * (∑ w : Fin R' → Fin (T + 1),
        (∏ r : Fin R', signedComponent ω (y r) (w r)) *
          sherstovWeightPoly (2 * ell) (fun r => α (y r) (w r)) * signVal (F w)) =
      S_false - S_true := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w => F w = true)]
    have hA : ∑ w : Fin R' → Fin (T + 1) with F w = true,
          (∏ r : Fin R', signedComponent ω (y r) (w r)) *
            sherstovWeightPoly (2 * ell) (fun r => α (y r) (w r)) * signVal (F w) =
        -(∑ w : Fin R' → Fin (T + 1) with F w = true,
          (∏ r : Fin R', signedComponent ω (y r) (w r)) *
            sherstovWeightPoly (2 * ell) (fun r => α (y r) (w r))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]; simp
    have hB : ∑ w : Fin R' → Fin (T + 1) with ¬ F w = true,
          (∏ r : Fin R', signedComponent ω (y r) (w r)) *
            sherstovWeightPoly (2 * ell) (fun r => α (y r) (w r)) * signVal (F w) =
        ∑ w : Fin R' → Fin (T + 1) with F w = false,
          (∏ r : Fin R', signedComponent ω (y r) (w r)) *
            sherstovWeightPoly (2 * ell) (fun r => α (y r) (w r)) := by
      have hfilt : (Finset.univ.filter fun w : Fin R' → Fin (T + 1) => ¬ F w = true) =
          Finset.univ.filter (fun w => F w = false) := by ext w; simp
      rw [hfilt]
      refine Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]; simp
    rw [hA, hB]; simp only [S_true, S_false]; ring
  have hStot_bd : 1 ≤ S_tot ∧ S_tot ≤ 1 + 1 / 100 := by rwa [hStot_eq]
  have hStr_nn : 0 ≤ S_true := mul_nonneg (inv_nonneg.mpr hZ_pos.le) <|
    Finset.sum_nonneg fun w _ => mul_nonneg
      (Finset.prod_nonneg fun r _ => signedComponent_nonneg _ _ _) (hsw_nn _ fun r => hα_bd _ _)
  have hSfa_nn : 0 ≤ S_false := mul_nonneg (inv_nonneg.mpr hZ_pos.le) <|
    Finset.sum_nonneg fun w _ => mul_nonneg
      (Finset.prod_nonneg fun r _ => signedComponent_nonneg _ _ _) (hsw_nn _ fun r => hα_bd _ _)
  rcases hy_supp with hw0 | hwK
  · have hy0 : ∀ r : Fin R', y r = false := by
      intro r; by_contra ht
      have htr : y r = true := Bool.eq_true_of_not_eq_false ht
      have hpos : 0 < weight y :=
        Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩⟩
      omega
    have hthr : threshold R' 1 y = false := by simp [threshold_apply, hw0]
    have hStr_eq : S_true = 1 := by
      simp only [S_true]
      have hcongr : ∑ w : Fin R' → Fin (T + 1) with F w = true,
            (∏ r : Fin R', signedComponent ω (y r) (w r)) *
              sherstovWeightPoly (2 * ell) (fun r => α (y r) (w r)) =
          (Nat.factorial (2 * ell) : ℝ) *
            ∑ w : Fin R' → Fin (T + 1) with F w = true,
              ∏ r : Fin R', signedComponent ω false (w r) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hall := of_decide_eq_true (Finset.mem_filter.mp hw).2
        have hα1 : (fun r : Fin R' => α (y r) (w r)) = fun _ => (1 : ℝ) := by
          funext r; simp [α, hy0 r, hall r]
        rw [hα1, hsw_one, mul_comm]
        congr 1; exact Finset.prod_congr rfl fun r _ => by rw [hy0 r]
      have hprob_lt : ∑ w : Fin R' → Fin (T + 1) with F w = true,
            ∏ r : Fin R', signedComponent ω false (w r) = (1 - ηp) ^ R' := by
        rw [Finset.sum_filter]
        have hstep : ∀ w : Fin R' → Fin (T + 1),
            (if F w = true then ∏ r : Fin R', signedComponent ω false (w r) else 0) =
              ∏ r : Fin R', (signedComponent ω false (w r) *
                if (w r).1 < k then (1 : ℝ) else 0) := by
          intro w; rw [Finset.prod_mul_distrib]
          by_cases hFw : F w = true
          · have hall := of_decide_eq_true hFw
            simp only [hFw, ↓reduceIte]
            have h1 : ∏ r : Fin R', (if (w r).1 < k then (1 : ℝ) else 0) = 1 :=
              Finset.prod_eq_one fun r _ => by simp [hall r]
            rw [h1, mul_one]
          · rw [ite_eq_right_iff.mpr fun h => absurd h hFw]
            have hex : ∃ r₀ : Fin R', ¬ (w r₀).1 < k := by
              simp only [F, decide_eq_true_eq, not_forall] at hFw; exact hFw
            obtain ⟨r₀, hr₀⟩ := hex
            have h0 : (∏ r : Fin R', if (w r).1 < k then (1 : ℝ) else 0) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
            rw [h0, mul_zero]
        simp_rw [hstep]
        rw [← Fintype.prod_sum (fun (_ : Fin R') t => signedComponent ω false t *
          if t.1 < k then (1 : ℝ) else 0)]
        have hterm :
            ∑ t : Fin (T + 1), signedComponent ω false t * (if t.1 < k then (1 : ℝ) else 0) =
              1 - ηp := by
          have h1 : (∑ t : Fin (T + 1), signedComponent ω false t *
                (if t.1 < k then (1 : ℝ) else 0)) + ηp =
              ∑ t : Fin (T + 1), signedComponent ω false t := by
            rw [hηp_eq, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ => by
              by_cases htk : t.1 < k
              · have hnot : ¬ k ≤ t.1 := by omega
                simp [htk, hnot]
              · have hge : k ≤ t.1 := by omega
                simp [htk, hge]
          rw [sum_signedComponent hω_l1 hω_bal false] at h1; linarith
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hterm]
      rw [hcongr, hprob_lt]
      exact inv_mul_cancel₀ hZ_pos.ne'
    rw [hsplit_corr, hthr, signVal_false, abs_le]
    constructor <;> linarith
  · have hthr : threshold R' 1 y = true := by
      simp only [threshold_apply, decide_eq_true_eq]; omega
    have hStr_le : S_true ≤ (1 - ηm) ^ weight y * S_tot := by
      simp only [S_true, S_tot]
      rw [← mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hZ_pos.le)
      let Tset : Finset (Fin R') := Finset.univ.filter (fun r => y r = true)
      let Fset : Finset (Fin R') := Finset.univ.filter (fun r => y r = false)
      let splitE : (Fin R' → Fin (T + 1)) ≃
          ((Tset → Fin (T + 1)) × (Fset → Fin (T + 1))) :=
        { toFun := fun w => (fun r => w r.1, fun r => w r.1)
          invFun := fun p r =>
            if h : y r = true then p.1 ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
            else p.2 ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr h⟩⟩
          left_inv := fun w => funext fun r => by dsimp only; split_ifs <;> rfl
          right_inv := fun ⟨u, v⟩ => Prod.ext
            (funext fun ⟨r, hr⟩ => by simp [(Finset.mem_filter.mp hr).2])
            (funext fun ⟨r, hr⟩ => by simp [(Finset.mem_filter.mp hr).2]) }
      have hconst_sw : ∀ (u : Tset → Fin (T + 1)) (v : Fset → Fin (T + 1)),
          sherstovWeightPoly (2 * ell) (fun r => α (y r) (splitE.symm (u, v) r)) =
          sherstovWeightPoly (2 * ell) (fun r =>
            if h : y r = true then 1 - 2 * ηp
            else α false (v ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Bool.eq_false_iff.mpr h⟩⟩)) := fun u v => by
        congr 1; funext r; dsimp only [splitE, Equiv.coe_fn_symm_mk]
        split_ifs with hr
        · simp [α, hr]
        · simp [α, Bool.eq_false_iff.mpr hr]
      have hprod_split : ∀ (u : Tset → Fin (T + 1)) (v : Fset → Fin (T + 1)),
          ∏ r : Fin R', signedComponent ω (y r) (splitE.symm (u, v) r) =
            (∏ r : Tset, signedComponent ω true (u r)) *
            (∏ r : Fset, signedComponent ω false (v r)) := by
        intro u v
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin R' => y r = true)]
        congr 1
        · rw [← Finset.prod_coe_sort Tset]
          refine Finset.prod_congr rfl fun r _ => ?_
          have hr := (Finset.mem_filter.mp r.2).2; simp [splitE, hr]
        · have hEqF : Finset.univ.filter (fun r : Fin R' => ¬ y r = true) = Fset := by
            ext r; simp [Fset]
          rw [hEqF, ← Finset.prod_coe_sort Fset]
          refine Finset.prod_congr rfl fun r _ => ?_
          have hr := (Finset.mem_filter.mp r.2).2; simp [splitE, hr]
      have hlhs_le : ∑ w : Fin R' → Fin (T + 1) with F w = true,
            (∏ r : Fin R', signedComponent ω (y r) (w r)) *
              sherstovWeightPoly (2 * ell) (fun r => α (y r) (w r)) ≤
          ∑ w : Fin R' → Fin (T + 1) with ∀ r : Fin R', y r = true → (w r).1 < k,
            (∏ r : Fin R', signedComponent ω (y r) (w r)) *
              sherstovWeightPoly (2 * ell) (fun r => α (y r) (w r)) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r _ =>
            of_decide_eq_true (Finset.mem_filter.mp hw).2 r⟩)
          fun w _ _ => mul_nonneg (Finset.prod_nonneg fun r _ => signedComponent_nonneg _ _ _)
            (hsw_nn _ fun r => hα_bd _ _)
      refine hlhs_le.trans (le_of_eq ?_)
      let swV : (Fset → Fin (T + 1)) → ℝ := fun v =>
        sherstovWeightPoly (2 * ell) (fun r =>
          if h : y r = true then 1 - 2 * ηp
          else α false (v ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Bool.eq_false_iff.mpr h⟩⟩))
      have hprob_u : ∑ u : Tset → Fin (T + 1),
          (if ∀ r : Tset, (u r).1 < k then (1 : ℝ) else 0) *
            ∏ r : Tset, signedComponent ω true (u r) = (1 - ηm) ^ weight y := by
        have hstep : ∀ u : Tset → Fin (T + 1),
            (if ∀ r : Tset, (u r).1 < k then (1 : ℝ) else 0) *
              ∏ r : Tset, signedComponent ω true (u r) =
            ∏ r : Tset, (signedComponent ω true (u r) *
              if (u r).1 < k then (1 : ℝ) else 0) := by
          intro u; rw [Finset.prod_mul_distrib]
          by_cases hu : ∀ r : Tset, (u r).1 < k
          · rw [ite_eq_left_iff.mpr fun h => absurd hu h, one_mul]
            have h1 : (∏ r : Tset, if (u r).1 < k then (1 : ℝ) else 0) = 1 :=
              Finset.prod_eq_one fun r _ => by simp [hu r]
            rw [h1, mul_one]
          · rw [ite_eq_right_iff.mpr fun h => absurd h hu, zero_mul]
            push Not at hu; obtain ⟨r₀, hr₀⟩ := hu
            have hnot : ¬ (u r₀).1 < k := by omega
            have h0 : (∏ r : Tset, if (u r).1 < k then (1 : ℝ) else 0) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hnot])
            rw [h0, mul_zero]
        simp_rw [hstep]
        rw [← Fintype.prod_sum (fun (_ : Tset) t => signedComponent ω true t *
          if t.1 < k then (1 : ℝ) else 0)]
        have hterm :
            ∑ t : Fin (T + 1), signedComponent ω true t * (if t.1 < k then (1 : ℝ) else 0) =
              1 - ηm := by
          have h1 : (∑ t : Fin (T + 1), signedComponent ω true t *
                (if t.1 < k then (1 : ℝ) else 0)) + ηm =
              ∑ t : Fin (T + 1), signedComponent ω true t := by
            rw [hηm_eq, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ => by
              by_cases htk : t.1 < k
              · have hnot : ¬ k ≤ t.1 := by omega
                simp [htk, hnot]
              · have hge : k ≤ t.1 := by omega
                simp [htk, hge]
          rw [sum_signedComponent hω_l1 hω_bal true] at h1; linarith
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hterm]; rfl
      have hprob_u_all :
          ∑ u : Tset → Fin (T + 1), ∏ r : Tset, signedComponent ω true (u r) = 1 := by
        rw [← Fintype.prod_sum (fun (_ : Tset) t => signedComponent ω true t)]
        exact Finset.prod_eq_one fun _ _ => sum_signedComponent hω_l1 hω_bal true
      have hL : ∑ w : Fin R' → Fin (T + 1) with ∀ r : Fin R', y r = true → (w r).1 < k,
            (∏ r : Fin R', signedComponent ω (y r) (w r)) *
              sherstovWeightPoly (2 * ell) (fun r => α (y r) (w r)) =
          (1 - ηm) ^ weight y *
            ∑ v : Fset → Fin (T + 1), (∏ r : Fset, signedComponent ω false (v r)) * swV v := by
        rw [Finset.sum_filter]
        rw [Fintype.sum_equiv splitE _
          (fun p : (Tset → Fin (T + 1)) × (Fset → Fin (T + 1)) =>
            ((if ∀ r : Tset, (p.1 r).1 < k then (1 : ℝ) else 0) *
              ∏ r : Tset, signedComponent ω true (p.1 r)) *
            ((∏ r : Fset, signedComponent ω false (p.2 r)) * swV p.2))
          (fun w => by
            have hweq : splitE.symm (splitE w) = w := splitE.symm_apply_apply w
            have hcond : (∀ r : Fin R', y r = true → (w r).1 < k) ↔
                ∀ r : Tset, ((splitE w).1 r).1 < k :=
              ⟨fun h r => h r.1 (Finset.mem_filter.mp r.2).2,
                fun h r hr => h ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩⟩
            have hp := hprod_split (splitE w).1 (splitE w).2
            have hsw := hconst_sw (splitE w).1 (splitE w).2
            rw [hweq] at hp hsw; rw [hp, hsw]
            change _ = ((if ∀ r : Tset, ((splitE w).1 r).1 < k then (1 : ℝ) else 0) *
              ∏ r : Tset, signedComponent ω true ((splitE w).1 r)) *
              ((∏ r : Fset, signedComponent ω false ((splitE w).2 r)) * swV (splitE w).2)
            by_cases hcnd : ∀ r : Fin R', y r = true → (w r).1 < k
            · have hcnd' := hcond.mp hcnd
              rw [ite_eq_left_iff.mpr fun h => absurd hcnd h,
                ite_eq_left_iff.mpr fun h => absurd hcnd' h, one_mul]; ring
            · have hcnd' : ¬ ∀ r : Tset, ((splitE w).1 r).1 < k := fun h => hcnd (hcond.mpr h)
              rw [ite_eq_right_iff.mpr fun h => absurd h hcnd,
                ite_eq_right_iff.mpr fun h => absurd h hcnd', zero_mul, zero_mul])]
        calc ∑ p : (Tset → Fin (T + 1)) × (Fset → Fin (T + 1)),
              ((if ∀ r : Tset, (p.1 r).1 < k then (1 : ℝ) else 0) *
                ∏ r : Tset, signedComponent ω true (p.1 r)) *
              ((∏ r : Fset, signedComponent ω false (p.2 r)) * swV p.2)
            = ∑ u : Tset → Fin (T + 1), ∑ v : Fset → Fin (T + 1),
                ((if ∀ r : Tset, (u r).1 < k then (1 : ℝ) else 0) *
                  ∏ r : Tset, signedComponent ω true (u r)) *
                ((∏ r : Fset, signedComponent ω false (v r)) * swV v) :=
              Fintype.sum_prod_type _
          _ = ∑ u : Tset → Fin (T + 1),
                ((if ∀ r : Tset, (u r).1 < k then (1 : ℝ) else 0) *
                  ∏ r : Tset, signedComponent ω true (u r)) *
                ∑ v : Fset → Fin (T + 1),
                  (∏ r : Fset, signedComponent ω false (v r)) * swV v := by
              refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
          _ = (1 - ηm) ^ weight y *
                ∑ v : Fset → Fin (T + 1), (∏ r : Fset, signedComponent ω false (v r)) * swV v := by
              rw [← Finset.sum_mul, hprob_u]
      have hR : ∑ w : Fin R' → Fin (T + 1),
            (∏ r : Fin R', signedComponent ω (y r) (w r)) *
              sherstovWeightPoly (2 * ell) (fun r => α (y r) (w r)) =
          ∑ v : Fset → Fin (T + 1), (∏ r : Fset, signedComponent ω false (v r)) * swV v := by
        rw [Fintype.sum_equiv splitE _
          (fun p : (Tset → Fin (T + 1)) × (Fset → Fin (T + 1)) =>
            (∏ r : Tset, signedComponent ω true (p.1 r)) *
            ((∏ r : Fset, signedComponent ω false (p.2 r)) * swV p.2))
          (fun w => by
            have hweq : splitE.symm (splitE w) = w := splitE.symm_apply_apply w
            have hp := hprod_split (splitE w).1 (splitE w).2
            have hsw := hconst_sw (splitE w).1 (splitE w).2
            rw [hweq] at hp hsw; rw [hp, hsw]; ring)]
        rw [Fintype.sum_prod_type]
        dsimp only
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, hprob_u_all, one_mul]
      rw [hL, hR]
    have hpow_small : (1 - ηm) ^ weight y ≤ 1 / 200 := by
      have h1 : 1 - ηm ≤ Real.exp (-ηm) := by linarith [Real.add_one_le_exp (-ηm)]
      have h2 : (1 - ηm) ^ weight y ≤ Real.exp (-(weight y : ℝ) * ηm) := by
        calc (1 - ηm) ^ weight y ≤ (Real.exp (-ηm)) ^ weight y :=
              pow_le_pow_left₀ (by linarith) h1 _
          _ = Real.exp (-(weight y : ℝ) * ηm) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hηm_nn : 0 ≤ ηm := by
        rw [hηm_eq]
        exact Finset.sum_nonneg fun t _ =>
          mul_nonneg (signedComponent_nonneg _ _ _) (by split_ifs <;> norm_num)
      have h3 : (20 : ℝ) ≤ (weight y : ℝ) * ηm :=
        hKηm.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hwK) hηm_nn)
      have h4 : Real.exp (-(weight y : ℝ) * ηm) ≤ Real.exp (-20 : ℝ) :=
        Real.exp_le_exp.mpr (by linarith)
      have h5 : Real.exp (-20 : ℝ) ≤ ((2 : ℝ) ^ 20)⁻¹ := by
        rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.exp_neg]
        exact inv_anti₀ (by positivity) (two_pow_le_exp_nat 20)
      exact h2.trans (h4.trans (h5.trans (by norm_num)))
    have hStr_small : S_true ≤ 1 / 100 := by
      calc S_true ≤ (1 - ηm) ^ weight y * S_tot := hStr_le
        _ ≤ (1 / 200 : ℝ) * (1 + 1 / 100) :=
            mul_le_mul hpow_small hStot_bd.2 (by linarith) (by norm_num)
        _ ≤ 1 / 100 := by norm_num
    rw [hsplit_corr, hthr, signVal_true, neg_neg, abs_le]
    constructor <;> linarith

/-! ### Helper 3: Frequency-dual tail bound for `kED` -/

private lemma kED_tail_bound {k R' T ell N : ℕ} {ψ : BitString R' → ℝ} {ω : Fin (T + 1) → ℝ}
    {ηp mu : ℝ} (hψ_l1 : l1Norm ψ = 1) (hηp_nn : 0 ≤ ηp) (hηp_half : ηp ≤ 1 / 2)
    (hmu_pos : 0 < mu) (h4kR'_le : 4 * k * R' ≤ N)
    (hmgf_coord : ∀ b_sign : Bool,
      ∑ t : Fin (T + 1), signedComponent ω b_sign t * Real.exp (mu * (t.1 : ℝ)) ≤
        Real.exp ((6 / 5 : ℝ) * (k : ℝ) * mu)) :
    let Z : ℝ := (Nat.factorial (2 * ell) : ℝ) * (1 - ηp) ^ R'
    let α : Bool → Fin (T + 1) → ℝ := fun b_sign t =>
      if b_sign then 1 - 2 * ηp else (if t.1 < k then 1 else -1)
    let Φ₀ : (Fin R' → Fin (T + 1)) → ℝ := fun w =>
      Z⁻¹ * ∑ y : BitString R', ψ y * (∏ r : Fin R', signedComponent ω (y r) (w r)) *
        sherstovWeightPoly (2 * ell) (fun r => α (y r) (w r))
    let A : ℝ := ((R' + 1 : ℕ) : ℝ) ^ (2 * ell) / (1 - ηp) ^ R'
    ∀ W : ℕ, N < W →
      ∑ w : Fin R' → Fin (T + 1) with mvWeight w = W, |Φ₀ w| ≤
        A * Real.exp (-(mu / 2) * (W : ℝ)) := by
  intro Z α Φ₀ A W hW
  have h1mη_pos : 0 < (1 - ηp) ^ R' := pow_pos (by linarith) R'
  have hZ_pos : 0 < Z := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) h1mη_pos
  have hA_nn : 0 ≤ A := by positivity
  have hα_bd : ∀ b_sign t, -1 ≤ α b_sign t ∧ α b_sign t ≤ 1 := fun b_sign t => by
    cases b_sign <;> simp only [α, ↓reduceIte, Bool.false_eq_true]
    · split_ifs <;> norm_num
    · constructor <;> linarith
  obtain ⟨hsw_nn, hsw_pt, _, _⟩ :=
    sherstovWeightPoly_spec (m := R') (k := 2 * ell) (even_two_mul ell)
  have hmgf_y : ∀ y : BitString R',
      ∑ w : Fin R' → Fin (T + 1),
        (∏ r : Fin R', signedComponent ω (y r) (w r)) * Real.exp (mu * (mvWeight w : ℝ)) ≤
      Real.exp ((6 / 5 : ℝ) * (k : ℝ) * mu * (R' : ℝ)) := by
    intro y
    rw [sum_prod_exp_mvWeight]
    calc ∏ r : Fin R', ∑ t : Fin (T + 1),
            signedComponent ω (y r) t * Real.exp (mu * (t.1 : ℝ))
        ≤ ∏ _r : Fin R', Real.exp ((6 / 5 : ℝ) * (k : ℝ) * mu) :=
          Finset.prod_le_prod₀ (fun r _ => Finset.sum_nonneg fun t _ =>
            mul_nonneg (signedComponent_nonneg _ _ _) (Real.exp_nonneg _))
            (fun r _ => hmgf_coord (y r))
      _ = Real.exp ((6 / 5 : ℝ) * (k : ℝ) * mu * (R' : ℝ)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          congr 1; ring
  have hmarkov_y : ∀ y : BitString R',
      ∑ w : Fin R' → Fin (T + 1) with mvWeight w = W,
        ∏ r : Fin R', signedComponent ω (y r) (w r) ≤ Real.exp (-(mu / 2) * (W : ℝ)) := by
    intro y
    have hm := mvWeight_markov_tail (W := W) (μ := mu)
      (fun w => ∏ r : Fin R', signedComponent ω (y r) (w r))
      (fun w => Finset.prod_nonneg fun r _ => signedComponent_nonneg _ _ _)
    have h1 := hm.trans (mul_le_mul_of_nonneg_left (hmgf_y y) (Real.exp_nonneg _))
    rw [← Real.exp_add] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have h4kR : 4 * (k : ℝ) * (R' : ℝ) ≤ (W : ℝ) := by exact_mod_cast (h4kR'_le.trans hW.le)
    nlinarith
  have hpt_A : ∀ (y : BitString R') (w : Fin R' → Fin (T + 1)),
      Z⁻¹ * sherstovWeightPoly (2 * ell) (fun r => α (y r) (w r)) ≤ A := by
    intro y w
    have h1 := hsw_pt (fun r => α (y r) (w r)) (fun r => hα_bd _ _)
    have hfac_ne : (Nat.factorial (2 * ell) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    calc Z⁻¹ * sherstovWeightPoly (2 * ell) (fun r => α (y r) (w r))
        ≤ Z⁻¹ * ((Nat.factorial (2 * ell) : ℝ) * ((R' + 1 : ℕ) : ℝ) ^ (2 * ell)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hZ_pos.le)
      _ = A := by simp only [Z, A]; field_simp [hfac_ne, h1mη_pos.ne']
  calc ∑ w : Fin R' → Fin (T + 1) with mvWeight w = W, |Φ₀ w|
      ≤ ∑ w : Fin R' → Fin (T + 1) with mvWeight w = W, ∑ y : BitString R',
          |ψ y| * (A * ∏ r : Fin R', signedComponent ω (y r) (w r)) := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [abs_mul, abs_of_pos (inv_pos.mpr hZ_pos)]
        refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
          (inv_nonneg.mpr hZ_pos.le)).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [abs_mul, abs_mul,
          abs_of_nonneg (Finset.prod_nonneg fun r _ => signedComponent_nonneg _ _ _),
          abs_of_nonneg (hsw_nn _ fun r => hα_bd _ _)]
        have h1 := hpt_A y w
        have h2 : Z⁻¹ * (|ψ y| * (∏ r : Fin R', signedComponent ω (y r) (w r)) *
              sherstovWeightPoly (2 * ell) (fun r => α (y r) (w r))) =
            |ψ y| * ((Z⁻¹ * sherstovWeightPoly (2 * ell) (fun r => α (y r) (w r))) *
              ∏ r : Fin R', signedComponent ω (y r) (w r)) := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1
          (Finset.prod_nonneg fun r _ => signedComponent_nonneg _ _ _)) (abs_nonneg _)
    _ = A * ∑ y : BitString R', |ψ y| *
          ∑ w : Fin R' → Fin (T + 1) with mvWeight w = W,
            ∏ r : Fin R', signedComponent ω (y r) (w r) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by ring
    _ ≤ A * ∑ y : BitString R', |ψ y| * Real.exp (-(mu / 2) * (W : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hmarkov_y y) (abs_nonneg _))
          hA_nn
    _ = A * Real.exp (-(mu / 2) * (W : ℝ)) := by
        rw [← Finset.sum_mul, ← l1Norm_eq_sum, hψ_l1, one_mul]

/-! ### Helper 4: Parameter arithmetic for `kED` -/

private lemma kED_param_ineqs {k b : ℕ} (hk : 2 ≤ k) (hb : 4 * k * (2 * k + 40) ≤ b) :
    let s_R := k + 2
    let s_out := k + 12
    let s_c := 2 * k + 20
    let s_in := s_c + 10
    let q := b / (4 * k)
    let N := 2 ^ b
    let R' := 2 ^ (4 * k * q - s_R)
    let K := 20 * 2 ^ k
    let d_out := 2 ^ (2 * k * q - s_out)
    let ell := d_out / 4
    let c_in := 2 ^ (2 * q + s_c)
    let d_in := 2 ^ ((k - 1) * q - s_in)
    let T := c_in * d_in ^ 2
    let D := (d_out + 1 - 2 * ell) * (d_in + k) - 1
    (2 * k + 40 ≤ q) ∧ (4 * k * q ≤ b) ∧ (b ≤ 4 * k * (q + 1)) ∧
    (4 ≤ d_out) ∧ (2 * ell ≤ d_out) ∧ (2 ^ (2 * k * q - s_out - 1) ≤ 2 * ell + 1) ∧
    (100 * k ^ 2 ≤ c_in) ∧ (4 * k * R' ≤ N) ∧ (10000 * K * d_out ^ 2 ≤ R') ∧
    (1 ≤ D) ∧ (3 * D * (16 * c_in * d_in) ≤ N) ∧
    ((4 * k * q * (2 * ell) + (2 * ell + 1) + (6 * k * q + 2) + 10) * (16 * c_in * d_in) ≤ N) ∧
    (2 * (R' * T + 1) ≤ 2 ^ (6 * k * q + 2)) ∧
    (2 ^ ((3 * k - 1) * q - s_out - s_in - 1) ≤ D) := by
  intro s_R s_out s_c s_in q N R' K d_out ell c_in d_in T D
  have hq0 : 2 * k + 40 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  have h4kq_le : 4 * k * q ≤ b := Nat.mul_div_le b (4 * k)
  have hb_lt : b ≤ 4 * k * (q + 1) := by
    have hdiv := Nat.div_add_mod b (4 * k)
    have hmod := Nat.mod_lt b (show 0 < 4 * k by omega)
    have hqeq : 4 * k * (b / (4 * k)) = 4 * k * q := rfl
    nlinarith
  have hkq_ge_2q : 2 * q ≤ k * q := Nat.mul_le_mul_right q hk
  have hkq_ge_4k : 4 * k + 80 ≤ k * q := by nlinarith
  have h2kq_eq : 2 * k * q = 2 * (k * q) := by ring
  have h4kq_eq : 4 * k * q = 4 * (k * q) := by ring
  have hkm1q_eq : (k - 1) * q = k * q - q := by rw [Nat.sub_mul, one_mul]
  have hkm1q_ge : 3 * k + 30 ≤ (k - 1) * q := by
    rcases eq_or_lt_of_le hk with rfl | h3
    · omega
    · have : 2 * q ≤ (k - 1) * q := Nat.mul_le_mul_right q (by omega)
      omega
  have hd_out_ge4 : 4 ≤ d_out := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * k * q - s_out) := Nat.pow_le_pow_right (by norm_num) (by
          simp only [s_out]; omega)
  have hd_out_div4 : 4 ∣ d_out := by
    have heq : 2 * k * q - s_out = (2 * k * q - s_out - 2) + 2 := by
      simp only [s_out]; omega
    rw [show d_out = 2 ^ (2 * k * q - s_out) from rfl, heq, pow_add]
    exact dvd_mul_left (2 ^ 2) _
  have h2ell_eq : 2 * ell = d_out / 2 := by omega
  have h2ell_le : 2 * ell ≤ d_out := by omega
  have hhalf_eq : d_out = 2 * 2 ^ (2 * k * q - s_out - 1) := by
    simp only [d_out]; rw [← pow_succ']; congr 1; simp only [s_out]; omega
  have h2ell_ge : 2 ^ (2 * k * q - s_out - 1) ≤ 2 * ell + 1 := by omega
  have hc_in_ge : 100 * k ^ 2 ≤ c_in := by
    have hk2 : k ^ 2 ≤ 2 ^ (2 * k) := by
      calc k ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left (nat_le_two_pow k) 2
        _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
    calc 100 * k ^ 2 ≤ 2 ^ 7 * 2 ^ (2 * k) := Nat.mul_le_mul (by norm_num) hk2
      _ = 2 ^ (2 * k + 7) := by rw [← pow_add, add_comm]
      _ ≤ 2 ^ (2 * q + s_c) := Nat.pow_le_pow_right (by norm_num) (by simp only [s_c]; omega)
  have h4kR'_le : 4 * k * R' ≤ N := by
    have h4k : 4 * k ≤ 2 ^ s_R := by
      have := nat_le_two_pow k; simp only [s_R]; rw [pow_add]; nlinarith
    calc 4 * k * R' ≤ 2 ^ s_R * 2 ^ (4 * k * q - s_R) := Nat.mul_le_mul_right R' h4k
      _ = 2 ^ (4 * k * q) := by rw [← pow_add]; congr 1; simp only [s_R]; omega
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h4kq_le
  have hR'_ge_out : 10000 * K * d_out ^ 2 ≤ R' := by
    have hK_le : 10000 * K ≤ 2 ^ (k + 18) := by
      calc 10000 * K = 200000 * 2 ^ k := by simp only [K]; ring
        _ ≤ 2 ^ 18 * 2 ^ k := Nat.mul_le_mul_right _ (by norm_num)
        _ = 2 ^ (k + 18) := by rw [← pow_add, add_comm]
    have hsq : d_out ^ 2 = 2 ^ (4 * k * q - 2 * s_out) := by
      simp only [d_out, ← pow_mul]; congr 1; simp only [s_out] at *; omega
    rw [hsq]
    calc 10000 * K * 2 ^ (4 * k * q - 2 * s_out)
        ≤ 2 ^ (k + 18) * 2 ^ (4 * k * q - 2 * s_out) := Nat.mul_le_mul_right _ hK_le
      _ = 2 ^ (4 * k * q - (k + 6)) := by
          rw [← pow_add]; congr 1; simp only [s_out]; omega
      _ ≤ 2 ^ (4 * k * q - s_R) := Nat.pow_le_pow_right (by norm_num) (by simp only [s_R]; omega)
  have hd_in_ge_k : k ≤ d_in := by
    calc k ≤ 2 ^ k := nat_le_two_pow k
      _ ≤ 2 ^ ((k - 1) * q - s_in) := Nat.pow_le_pow_right (by norm_num) (by
          simp only [s_in, s_c]; omega)
  have hD_pos : 1 ≤ D := by
    have h1 : 2 ≤ d_out + 1 - 2 * ell := by omega
    have h2 : 3 ≤ d_in + k := by omega
    have := Nat.mul_le_mul h1 h2; simp only [D]; omega
  have hD_le_prod : D ≤ 2 * d_out * d_in := by
    have h1 : d_out + 1 - 2 * ell ≤ d_out := by omega
    have h2 : d_in + k ≤ 2 * d_in := by omega
    have h3 : (d_out + 1 - 2 * ell) * (d_in + k) ≤ d_out * (2 * d_in) := Nat.mul_le_mul h1 h2
    have h4 : d_out * (2 * d_in) = 2 * d_out * d_in := by ring
    simp only [D]; omega
  have hstep_nat : 3 * D * (16 * c_in * d_in) ≤ N := by
    have h3D : 3 * D ≤ 6 * d_out * d_in := by
      calc 3 * D ≤ 3 * (2 * d_out * d_in) := Nat.mul_le_mul_left 3 hD_le_prod
        _ = 6 * d_out * d_in := by ring
    have h1 : 3 * D * (16 * c_in * d_in) ≤ 96 * (d_out * c_in * d_in ^ 2) := by
      calc 3 * D * (16 * c_in * d_in) ≤ (6 * d_out * d_in) * (16 * c_in * d_in) :=
            Nat.mul_le_mul_right _ h3D
        _ = 96 * (d_out * c_in * d_in ^ 2) := by ring
    have hpow : d_out * c_in * d_in ^ 2 = 2 ^ (4 * k * q - s_out - s_c - 20) := by
      simp only [d_out, c_in, d_in, ← pow_mul, ← pow_add]; congr 1
      simp only [s_out, s_in, s_c] at *; omega
    have h96 : 96 ≤ 2 ^ (s_out + s_c + 20) :=
      (show 96 ≤ 2 ^ 7 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [hpow] at h1
    have h2 : 2 ^ (s_out + s_c + 20) * 2 ^ (4 * k * q - s_out - s_c - 20) = 2 ^ (4 * k * q) := by
      rw [← pow_add]; congr 1; simp only [s_out, s_c]; omega
    calc 3 * D * (16 * c_in * d_in) ≤ 96 * 2 ^ (4 * k * q - s_out - s_c - 20) := h1
      _ ≤ 2 ^ (s_out + s_c + 20) * 2 ^ (4 * k * q - s_out - s_c - 20) := Nat.mul_le_mul_right _ h96
      _ = 2 ^ (4 * k * q) := h2
      _ ≤ N := Nat.pow_le_pow_right (by norm_num) h4kq_le
  have hgap_nat : (4 * k * q * (2 * ell) + (2 * ell + 1) + (6 * k * q + 2) + 10) *
      (16 * c_in * d_in) ≤ N := by
    have hsum_le : 4 * k * q * (2 * ell) + (2 * ell + 1) + (6 * k * q + 2) + 10 ≤
        (4 * k * q + 15) * d_out := by
      have h4ell : 2 * (2 * ell) = d_out := by omega
      have h1 : 4 * k * q * (2 * ell) = 2 * k * q * d_out := by
        calc 4 * k * q * (2 * ell) = 2 * k * q * (2 * (2 * ell)) := by ring
          _ = 2 * k * q * d_out := by rw [h4ell]
      have h2 : 6 * k * q ≤ 2 * k * q * d_out := by
        calc 6 * k * q = 2 * k * q * 3 := by ring
          _ ≤ 2 * k * q * d_out := Nat.mul_le_mul_left _ (by omega)
      have h3 : (2 * ell + 1) + 2 + 10 ≤ 15 * d_out := by omega
      have h4 : (4 * k * q + 15) * d_out = 2 * k * q * d_out + 2 * k * q * d_out + 15 * d_out := by
        ring
      omega
    have hlin : 4 * k * q + 15 ≤ 2 ^ (q + k + 4) := by
      have h1 := nat_le_two_pow k
      have h2 := nat_le_two_pow q
      have h3 : 2 ^ (q + k + 4) = 16 * 2 ^ q * 2 ^ k := by rw [pow_add, pow_add]; ring
      have h4 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
      have h5 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h6 : k * q ≤ 2 ^ k * 2 ^ q := Nat.mul_le_mul h1 h2
      have h7 : 1 ≤ 2 ^ k * 2 ^ q := Nat.mul_le_mul h5 h4
      linarith
    have hpow_prod : 2 ^ (q + k + 4) * d_out * (16 * c_in * d_in) ≤ 2 ^ (4 * k * q) := by
      have heq : 2 ^ (q + k + 4) * d_out * (16 * c_in * d_in) =
          2 ^ (q + k + 8 + (2 * k * q - s_out) + (2 * q + s_c) + ((k - 1) * q - s_in)) := by
        simp only [d_out, c_in, d_in]; rw [show 16 = 2 ^ 4 by norm_num]
        simp only [← pow_add]; congr 1; omega
      rw [heq]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      simp only [s_out, s_in, s_c] at *; omega
    calc (4 * k * q * (2 * ell) + (2 * ell + 1) + (6 * k * q + 2) + 10) * (16 * c_in * d_in)
        ≤ ((4 * k * q + 15) * d_out) * (16 * c_in * d_in) := Nat.mul_le_mul_right _ hsum_le
      _ ≤ (2 ^ (q + k + 4) * d_out) * (16 * c_in * d_in) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right d_out hlin)
      _ ≤ 2 ^ (4 * k * q) := hpow_prod
      _ ≤ N := Nat.pow_le_pow_right (by norm_num) h4kq_le
  have hRT_nat : 2 * (R' * T + 1) ≤ 2 ^ (6 * k * q + 2) := by
    have hT_le : T ≤ 2 ^ (2 * k * q) := by
      have h1 : T = 2 ^ (2 * q + s_c + 2 * ((k - 1) * q - s_in)) := by
        simp only [T, c_in, d_in, ← pow_mul, ← pow_add]; congr 1; ring
      rw [h1]; exact Nat.pow_le_pow_right (by norm_num) (by simp only [s_in, s_c] at *; omega)
    have hR_lt : R' < 2 ^ (4 * k * q) :=
      Nat.pow_lt_pow_right (by norm_num) (by simp only [s_R]; omega)
    have hlt : R' * T < 2 ^ (4 * k * q) * 2 ^ (2 * k * q) :=
      Nat.mul_lt_mul_of_lt_of_le' hR_lt hT_le (by positivity)
    rw [← pow_add] at hlt
    have h2 : 2 ^ (6 * k * q + 2) = 4 * 2 ^ (4 * k * q + 2 * k * q) := by
      rw [show 6 * k * q + 2 = (4 * k * q + 2 * k * q) + 2 by ring, pow_add]; ring
    omega
  have hD_lo : 2 ^ ((3 * k - 1) * q - s_out - s_in - 1) ≤ D := by
    have hhalf : 2 ^ (2 * k * q - s_out - 1) ≤ d_out + 1 - 2 * ell := by omega
    have hmul : 2 ^ ((3 * k - 1) * q - s_out - s_in - 1) ≤ 2 ^ (2 * k * q - s_out - 1) * d_in := by
      simp only [d_in, ← pow_add]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have h31 : (3 * k - 1) * q = 2 * k * q + (k - 1) * q := by
        rw [Nat.sub_mul, Nat.sub_mul, one_mul]
        have : 3 * k * q = 2 * k * q + k * q := by ring
        omega
      simp only [s_out, s_in, s_c] at *; omega
    have h2 : 2 ^ (2 * k * q - s_out - 1) * d_in ≤ D := by
      have hge := Nat.mul_le_mul hhalf (show d_in + 1 ≤ d_in + k by omega)
      have hpos : 1 ≤ 2 ^ (2 * k * q - s_out - 1) := Nat.one_le_two_pow
      have h3 : 2 ^ (2 * k * q - s_out - 1) * d_in + 1 ≤
          2 ^ (2 * k * q - s_out - 1) * (d_in + 1) := by
        rw [mul_add, mul_one]; omega
      simp only [D]; omega
    exact hmul.trans h2
  exact ⟨hq0, h4kq_le, hb_lt, hd_out_ge4, h2ell_le, h2ell_ge, hc_in_ge, h4kR'_le, hR'_ge_out,
    hD_pos, hstep_nat, hgap_nat, hRT_nat, hD_lo⟩

/-! ### Helper 5: Abstract dual assembly for `kED` -/

private lemma kED_dual_assembly {k N b R' K d_out ell c_in d_in T D : ℕ}
    (hk : 2 ≤ k) (hN_eq : N = 2 ^ b) (hK1 : 1 ≤ K) (hK_eq : K = 20 * 2 ^ k)
    (hd_out_ge4 : 4 ≤ d_out) (h2ell_le : 2 * ell ≤ d_out)
    (hc_in_ge : 100 * k ^ 2 ≤ c_in) (hd_in_ge : 1 ≤ d_in)
    (h4kR'_le : 4 * k * R' ≤ N) (hR'_ge_out : 10000 * K * d_out ^ 2 ≤ R')
    (hT_eq : T = c_in * d_in ^ 2) (hD_eq : D = (d_out + 1 - 2 * ell) * (d_in + k) - 1)
    (hD_pos : 1 ≤ D) (hstep_nat : 3 * D * (16 * c_in * d_in) ≤ N)
    (h2ell_le_R' : 2 * ell + 1 ≤ R')
    (hRη_bound : Real.exp 1 * (R' : ℝ) *
      ((12 * (k.factorial : ℝ) / (2 : ℝ) ^ k) / (c_in : ℝ) ^ k) ≤
      (1 / 1000 : ℝ) * ((2 * ell + 1 : ℕ) : ℝ))
    (herr_bound : ∀ ηp : ℝ, 0 ≤ ηp → ηp ≤ 1 / 2 →
      Real.exp 1 * (R' : ℝ) * ηp ≤ (1 / 1000 : ℝ) * ((2 * ell + 1 : ℕ) : ℝ) →
      2 * (((R' + 1 : ℕ) : ℝ) ^ (2 * ell) / (1 - ηp) ^ R') * ((R' * T + 1 : ℕ) : ℝ) *
        Real.exp (-((1 / (4 * (c_in : ℝ) * (d_in : ℝ)) / 2) / 2) * (N : ℝ)) ≤ 1 / 100) :
    D < signApproxDegree (1 / 3) (kEDFun k N b) := by
  have hc_in_pos : 0 < c_in := by
    have : 1 ≤ k ^ 2 := by nlinarith
    omega
  have hR'_pos : 0 < R' := by omega
  have hN_pos : 0 < N := by rw [hN_eq]; positivity
  -- Outer dual `ψ = -scaledOuterDual K d_out R'`
  let ψ_OR := scaledOuterDual K d_out R'
  obtain ⟨hψ_l1, hψ_phd, hψ_supp, _, hψ_corr⟩ :=
    scaledOuterDual_spec (K := K) hK1 (by omega) hR'_ge_out
  let ψ : BitString R' → ℝ := fun y => -ψ_OR y
  have hψ_l1' : l1Norm ψ = 1 := by simpa [ψ] using hψ_l1
  have hψ_phd' : PureHighDegree ψ d_out := pureHighDegree_neg hψ_phd
  have hψ_supp' : ∀ y, ψ y ≠ 0 → weight y = 0 ∨ K ≤ weight y := fun y hy =>
    hψ_supp y (fun h0 => hy (by simp [ψ, ψ_OR, h0]))
  have hψ_corr' : 98 / 100 ≤ innerSum ψ (fun y => -signVal (threshold R' 1 y)) := by
    have heq : innerSum ψ (fun y => -signVal (threshold R' 1 y)) =
        innerSum ψ_OR (fun y => signVal (threshold R' 1 y)) := by
      simp only [innerSum_eq_sum, ψ, neg_mul_neg]
    rw [heq]; exact hψ_corr
  -- Inner dual `ω` from Family B
  set S_in := familyBSupport k c_in d_in
  set ω_nat := familyBDual k c_in d_in
  obtain ⟨hω_l1, hω_orth, hω_err, hω_hit, hω_mgf_pos, hω_mgf_neg⟩ :=
    familyBDual_spec (r := k) (c := c_in) (d := d_in) hk hc_in_ge hd_in_ge
  have hrc : k < c_in := by
    have : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
    omega
  have hS_sub : S_in ⊆ Finset.range (T + 1) := by
    rw [hT_eq]; exact familyBSupport_subset_range hrc hd_in_ge
  have hω_zero : ∀ t, t ∉ S_in → ω_nat t = 0 := fun t ht =>
    familyBDual_eq_zero_of_not_mem k c_in d_in t ht
  let ω : Fin (T + 1) → ℝ := fun t => ω_nat t.1
  have hω_l1_fin : ∑ t : Fin (T + 1), |ω t| = 1 := by
    rw [fin_sum_of_support_subset hS_sub (fun t => |ω_nat t|) (fun t ht => by simp [hω_zero t ht])]
    exact hω_l1
  have hω_orth_fin : ∀ u : Polynomial ℝ, u.natDegree ≤ d_in + k - 1 →
      ∑ t : Fin (T + 1), ω t * u.eval (t.1 : ℝ) = 0 := fun u hu => by
    rw [fin_sum_of_support_subset hS_sub (fun t => ω_nat t * u.eval (t : ℝ))
      (fun t ht => by simp [hω_zero t ht])]
    exact hω_orth u hu
  have hω_bal_fin : ∑ t : Fin (T + 1), ω t = 0 := by simpa using hω_orth_fin 1 (by simp)
  -- Error rates `ηp`, `ηm`
  set ηp : ℝ := ∑ t : Fin (T + 1), signedComponent ω false t * (if k ≤ t.1 then (1 : ℝ) else 0)
  set ηm : ℝ := ∑ t : Fin (T + 1), signedComponent ω true t * (if k ≤ t.1 then (1 : ℝ) else 0)
  have hηp_nn : 0 ≤ ηp := Finset.sum_nonneg fun t _ =>
    mul_nonneg (signedComponent_nonneg _ _ _) (by split_ifs <;> norm_num)
  have hηp_le : ηp ≤ (12 * (k.factorial : ℝ) / (2 : ℝ) ^ k) / (c_in : ℝ) ^ k := by
    have hηp_S : ηp = 2 * ∑ t ∈ S_in with k ≤ t ∧ 0 < ω_nat t, ω_nat t := by
      simp only [ηp]
      rw [signedComponent_pos_sum_eq hS_sub hω_zero (fun t => if k ≤ t then (1 : ℝ) else 0)]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not
        (S_in.filter fun t => 0 < ω_nat t) (fun t => k ≤ t)]
      have h0 : ∑ t ∈ (S_in.filter fun t => 0 < ω_nat t).filter (fun t => ¬ k ≤ t),
          ω_nat t * (if k ≤ t then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun t ht => by simp [(Finset.mem_filter.mp ht).2]
      rw [h0, add_zero]
      have hf : (S_in.filter fun t => 0 < ω_nat t).filter (fun t => k ≤ t) =
          S_in.filter (fun t => k ≤ t ∧ 0 < ω_nat t) := by
        ext t; simp only [Finset.mem_filter]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, c, b⟩,
          fun ⟨a, c, b⟩ => ⟨⟨a, b⟩, c⟩⟩
      rw [hf]; exact Finset.sum_congr rfl fun t ht => by simp [(Finset.mem_filter.mp ht).2.1]
    rw [hηp_S]; exact hω_err
  have hηm_ge : 1 / (2 : ℝ) ^ k ≤ ηm := by
    have hηm_S : ηm = 2 * ∑ t ∈ S_in with k ≤ t ∧ ω_nat t < 0, |ω_nat t| := by
      simp only [ηm]
      rw [signedComponent_neg_sum_eq hS_sub hω_zero (fun t => if k ≤ t then (1 : ℝ) else 0)]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not
        (S_in.filter fun t => ω_nat t < 0) (fun t => k ≤ t)]
      have h0 : ∑ t ∈ (S_in.filter fun t => ω_nat t < 0).filter (fun t => ¬ k ≤ t),
          |ω_nat t| * (if k ≤ t then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun t ht => by simp [(Finset.mem_filter.mp ht).2]
      rw [h0, add_zero]
      have hf : (S_in.filter fun t => ω_nat t < 0).filter (fun t => k ≤ t) =
          S_in.filter (fun t => k ≤ t ∧ ω_nat t < 0) := by
        ext t; simp only [Finset.mem_filter]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, c, b⟩,
          fun ⟨a, c, b⟩ => ⟨⟨a, b⟩, c⟩⟩
      rw [hf]; exact Finset.sum_congr rfl fun t ht => by simp [(Finset.mem_filter.mp ht).2.1]
    rw [hηm_S]; exact hω_hit
  have hηm_le1 : ηm ≤ 1 := by
    calc ηm ≤ ∑ t : Fin (T + 1), signedComponent ω true t * 1 :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
            (signedComponent_nonneg _ _ _)
      _ = 1 := by simpa using sum_signedComponent hω_l1_fin hω_bal_fin true
  have hKηm : 20 ≤ (K : ℝ) * ηm := by
    calc (20 : ℝ) = (K : ℝ) * (1 / (2 : ℝ) ^ k) := by
          rw [hK_eq]; push_cast; field_simp
      _ ≤ (K : ℝ) * ηm := mul_le_mul_of_nonneg_left hηm_ge (Nat.cast_nonneg K)
  have hRη_ratio : Real.exp 1 * (R' : ℝ) * ηp ≤ (1 / 1000 : ℝ) * ((2 * ell + 1 : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_left hηp_le (by positivity)).trans hRη_bound
  have hηp_half : ηp ≤ 1 / 2 := by
    have hRpos : (0 : ℝ) < (R' : ℝ) := Nat.cast_pos.mpr hR'_pos
    have hcast : ((2 * ell + 1 : ℕ) : ℝ) ≤ (R' : ℝ) := by exact_mod_cast h2ell_le_R'
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : 2 * ((R' : ℝ) * ηp) ≤ Real.exp 1 * (R' : ℝ) * ηp := by
      have : 0 ≤ (R' : ℝ) * ηp := mul_nonneg (Nat.cast_nonneg _) hηp_nn
      nlinarith
    nlinarith
  -- Assemble Sherstov-reweighted dual `Φ₀`
  have hsw_ratio := kED_sherstov_ratio (R' := R') (ell := ell) hηp_nn hηp_half hRη_ratio
  set Z : ℝ := (Nat.factorial (2 * ell) : ℝ) * (1 - ηp) ^ R'
  have h1mη_pos : 0 < (1 - ηp) ^ R' := pow_pos (by linarith) R'
  have hZ_pos : 0 < Z := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) h1mη_pos
  let α : Bool → Fin (T + 1) → ℝ := fun b_sign t =>
    if b_sign then 1 - 2 * ηp else (if t.1 < k then 1 else -1)
  have hα_bd : ∀ b_sign t, -1 ≤ α b_sign t ∧ α b_sign t ≤ 1 := fun b_sign t => by
    cases b_sign <;> simp only [α, ↓reduceIte, Bool.false_eq_true]
    · split_ifs <;> norm_num
    · constructor <;> linarith
  have hα_mean : ∀ b_sign,
      ∑ t : Fin (T + 1), signedComponent ω b_sign t * α b_sign t = 1 - 2 * ηp := by
    intro b_sign; cases b_sign
    · have h1 : ∑ t : Fin (T + 1), signedComponent ω false t * (if t.1 < k then (1 : ℝ) else -1) =
          (∑ t : Fin (T + 1), signedComponent ω false t) - 2 * ηp := by
        simp only [ηp]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => by
          by_cases htk : t.1 < k
          · have hnot : ¬ k ≤ t.1 := by omega
            simp [htk, hnot]
          · have hge : k ≤ t.1 := by omega
            simp [htk, hge]; ring
      simpa only [α, Bool.false_eq_true, ↓reduceIte,
        sum_signedComponent hω_l1_fin hω_bal_fin false] using h1
    · simp only [α, ↓reduceIte, ← Finset.sum_mul,
        sum_signedComponent hω_l1_fin hω_bal_fin true, one_mul]
  let Φ₀ : (Fin R' → Fin (T + 1)) → ℝ := fun w =>
    Z⁻¹ * ∑ y : BitString R', ψ y * (∏ r : Fin R', signedComponent ω (y r) (w r)) *
      sherstovWeightPoly (2 * ell) (fun r => α (y r) (w r))
  have hΦ₀_phd : mvPureHighDegree Φ₀ D := by
    have h := mvPureHighDegree_sherstovReweight_one (k := 2 * ell) h2ell_le ψ hψ_phd'
      ω hω_orth_fin α
    have heq : (d_out + 1 - 2 * ell) * (d_in + k - 1 + 1) - 1 = D := by
      rw [hD_eq]; congr 2; omega
    rw [heq] at h
    exact mvPureHighDegree_smul Z⁻¹ h
  obtain ⟨hsw_nn, _, _, _⟩ := sherstovWeightPoly_spec (m := R') (k := 2 * ell) (even_two_mul ell)
  have hΦ₀_l1 : ∑ w : Fin R' → Fin (T + 1), |Φ₀ w| ≤ 101 / 100 := by
    have hslice_mass : ∀ y : BitString R',
        Z⁻¹ * ∑ w : Fin R' → Fin (T + 1),
          (∏ r : Fin R', signedComponent ω (y r) (w r)) *
            sherstovWeightPoly (2 * ell) (fun r => α (y r) (w r)) =
        sherstovWeightPoly (2 * ell) (fun _ : Fin R' => 1 - 2 * ηp) / Z := fun y => by
      rw [sherstovWeightPoly_expect_prob (fun r t => signedComponent ω (y r) t)
        (fun r => sum_signedComponent hω_l1_fin hω_bal_fin (y r)) (fun r t => α (y r) t)]
      simp_rw [hα_mean]; ring
    calc ∑ w : Fin R' → Fin (T + 1), |Φ₀ w|
        ≤ ∑ w : Fin R' → Fin (T + 1), Z⁻¹ * ∑ y : BitString R', |ψ y| *
            ((∏ r : Fin R', signedComponent ω (y r) (w r)) *
              sherstovWeightPoly (2 * ell) (fun r => α (y r) (w r))) := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [abs_mul, abs_of_pos (inv_pos.mpr hZ_pos)]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
            (inv_nonneg.mpr hZ_pos.le)
          refine Finset.sum_le_sum fun y _ => ?_
          rw [abs_mul, abs_mul,
            abs_of_nonneg (Finset.prod_nonneg fun r _ => signedComponent_nonneg _ _ _),
            abs_of_nonneg (hsw_nn _ fun r => hα_bd _ _), mul_assoc]
      _ = ∑ y : BitString R', |ψ y| * (Z⁻¹ * ∑ w : Fin R' → Fin (T + 1),
            (∏ r : Fin R', signedComponent ω (y r) (w r)) *
              sherstovWeightPoly (2 * ell) (fun r => α (y r) (w r))) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => by ring
      _ = ∑ y : BitString R', |ψ y| * (sherstovWeightPoly (2 * ell) (fun _ => 1 - 2 * ηp) / Z) :=
          Finset.sum_congr rfl fun y _ => by rw [hslice_mass y]
      _ = sherstovWeightPoly (2 * ell) (fun _ => 1 - 2 * ηp) / Z := by
          rw [← Finset.sum_mul, ← l1Norm_eq_sum, hψ_l1', one_mul]
      _ ≤ 101 / 100 := by linarith [hsw_ratio.2]
  let F : (Fin R' → Fin (T + 1)) → Bool := fun w => decide (∀ r : Fin R', (w r).1 < k)
  have hΦ₀_corr : 94 / 100 ≤ ∑ w : Fin R' → Fin (T + 1), Φ₀ w * signVal (F w) := by
    have hdiff_corr : |∑ w : Fin R' → Fin (T + 1), Φ₀ w * signVal (F w) -
          innerSum ψ (fun y => -signVal (threshold R' 1 y))| ≤ 3 / 100 := by
      have hrew : ∑ w : Fin R' → Fin (T + 1), Φ₀ w * signVal (F w) -
            innerSum ψ (fun y => -signVal (threshold R' 1 y)) =
          ∑ y : BitString R', ψ y * (Z⁻¹ * (∑ w : Fin R' → Fin (T + 1),
            (∏ r : Fin R', signedComponent ω (y r) (w r)) *
              sherstovWeightPoly (2 * ell) (fun r => α (y r) (w r)) * signVal (F w)) -
            (-signVal (threshold R' 1 y))) := by
        simp only [Φ₀, innerSum_eq_sum, Finset.mul_sum, Finset.sum_mul, mul_sub]
        rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        have h1 : ∑ x : Fin R' → Fin (T + 1), Z⁻¹ * (ψ y *
              (∏ r : Fin R', signedComponent ω (y r) (x r)) *
                sherstovWeightPoly (2 * ell) (fun r => α (y r) (x r))) * signVal (F x) =
            ψ y * (Z⁻¹ * ∑ w : Fin R' → Fin (T + 1),
              (∏ r : Fin R', signedComponent ω (y r) (w r)) *
                sherstovWeightPoly (2 * ell) (fun r => α (y r) (w r)) * signVal (F w)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => by ring
        rw [h1, Finset.mul_sum, Finset.mul_sum]
      rw [hrew]
      calc |∑ y : BitString R', ψ y * _|
          ≤ ∑ y : BitString R', |ψ y * _| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y : BitString R', |ψ y| * |_| := Finset.sum_congr rfl fun y _ => abs_mul _ _
        _ ≤ ∑ y : BitString R', |ψ y| * (3 / 100) := by
            refine Finset.sum_le_sum fun y _ => ?_
            by_cases hy : ψ y = 0
            · simp [hy]
            · exact mul_le_mul_of_nonneg_left
                (kED_slice_corr hK1 hω_l1_fin hω_bal_fin rfl rfl hηp_nn hηp_half hηm_le1 hKηm
                  hsw_ratio y (hψ_supp' y hy)) (abs_nonneg _)
        _ = l1Norm ψ * (3 / 100) := by rw [← Finset.sum_mul, l1Norm_eq_sum]
        _ = 3 / 100 := by rw [hψ_l1', one_mul]
    linarith [(abs_le.mp hdiff_corr).1]
  -- Truncate `Φ₀` at weight `N`
  set mu : ℝ := 1 / (4 * (c_in : ℝ) * (d_in : ℝ))
  set γ : ℝ := mu / 2
  set A : ℝ := ((R' + 1 : ℕ) : ℝ) ^ (2 * ell) / (1 - ηp) ^ R'
  have htail : ∀ W : ℕ, N < W →
      ∑ w : Fin R' → Fin (T + 1) with mvWeight w = W, |Φ₀ w| ≤ A * Real.exp (-γ * (W : ℝ)) :=
    kED_tail_bound hψ_l1' hηp_nn hηp_half (by positivity) h4kR'_le fun b_sign => by
      cases b_sign
      · rw [signedComponent_pos_sum_eq hS_sub hω_zero (fun t => Real.exp (mu * (t : ℝ)))]
        exact hω_mgf_pos
      · rw [signedComponent_neg_sum_eq hS_sub hω_zero (fun t => Real.exp (mu * (t : ℝ)))]
        exact hω_mgf_neg
  have hDW : 2 * D ≤ N := by
    have : 1 ≤ 16 * c_in * d_in := Nat.mul_pos (Nat.mul_pos (by norm_num) hc_in_pos) hd_in_ge
    nlinarith
  have hstep : 3 * (D : ℝ) / (N : ℝ) ≤ γ / 2 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hcast : 3 * (D : ℝ) * (16 * (c_in : ℝ) * (d_in : ℝ)) ≤ (N : ℝ) := by
      exact_mod_cast hstep_nat
    have hγeq : γ / 2 = 1 / (16 * (c_in : ℝ) * (d_in : ℝ)) := by simp only [γ, mu]; ring
    rw [hγeq, div_le_div_iff₀ hNpos (by positivity)]; linarith
  obtain ⟨Φ, hΦ_supp, hΦ_phd, hΦ_err⟩ :=
    truncate_frequency_dual hD_pos hDW (by positivity) (by positivity) hstep Φ₀ hΦ₀_phd htail
  have hΦ_err_small : ∑ w, |Φ w - Φ₀ w| ≤ 1 / 100 :=
    hΦ_err.trans (herr_bound ηp hηp_nn hηp_half hRη_ratio)
  -- Weak duality against uniform `kED` frequency reduction
  by_contra hle; push Not at hle
  subst hN_eq
  obtain ⟨p, hp_deg, hp_err⟩ :=
    exists_mem_lowDegree_signApproxDegree (by norm_num : (0 : ℝ) ≤ 1 / 3) (kEDFun k (2 ^ b) b)
  obtain ⟨Q, hQ_deg, hQ_err⟩ :=
    kED_mvPoly_of_lowDegree (R' := R') (T := T) hk (lowDegree_mono hle hp_deg) hp_err
  have hΦ_l1 : ∑ w, |Φ w| ≤ 102 / 100 := by
    have htri : ∑ w, |Φ w| ≤ ∑ w, |Φ₀ w| + ∑ w, |Φ w - Φ₀ w| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ => ?_
      have := abs_add_le (Φ₀ w) (Φ w - Φ₀ w); simpa [add_sub_cancel] using this
    linarith
  have hΦ_corr : 93 / 100 ≤ ∑ w, Φ w * signVal (F w) := by
    have hdiff : |∑ w, Φ w * signVal (F w) - ∑ w, Φ₀ w * signVal (F w)| ≤ 1 / 100 := by
      have hrew : ∑ w, Φ w * signVal (F w) - ∑ w, Φ₀ w * signVal (F w) =
          ∑ w, (Φ w - Φ₀ w) * signVal (F w) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun w _ => by ring
      rw [hrew]
      calc |∑ w, (Φ w - Φ₀ w) * signVal (F w)|
          ≤ ∑ w, |(Φ w - Φ₀ w) * signVal (F w)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ w, |Φ w - Φ₀ w| := Finset.sum_congr rfl fun w _ => by simp [abs_mul]
        _ ≤ 1 / 100 := hΦ_err_small
    linarith [(abs_le.mp hdiff).1]
  exact mvDual_contradicts_mvApprox hΦ_supp hΦ_phd hQ_deg hQ_err
    (by linarith : (1 / 3 : ℝ) * ∑ w, |Φ w| < _)

/-! ### Main theorem: Mande–Thaler–Zhu lower bound for `kED` -/

/-- **Mande–Thaler–Zhu approximate degree lower bound for $k$-element distinctness**:
for every integer $k \ge 2$, there exist constants $C > 0$, $p \in \mathbb{N}$, and $b_0 \ge 1$
such that for all $b \ge b_0$,
$\widetilde{\deg}_{1/3}(k\mathrm{ED}_{2^b, 2^b}) \ge C (2^b)^{3/4 - 1/(4k)} / b^p$. -/
theorem mtz_kED_apdeg_lower :
    ∀ (k : ℕ), 2 ≤ k →
      ∃ (C : ℝ) (p b₀ : ℕ), 0 < C ∧ 1 ≤ b₀ ∧
        ∀ b : ℕ, b₀ ≤ b →
          C * ((2 : ℝ) ^ b) ^ (3 / 4 - 1 / (4 * (k : ℝ))) / ((b : ℝ) ^ p) ≤
            (signApproxDegree (1 / 3) (kEDFun k (2 ^ b) b) : ℝ) := by
  intro k hk
  set s_R := k + 2
  set s_out := k + 12
  set s_c := 2 * k + 20
  set s_in := s_c + 10
  set q₀ := 2 * k + 40
  set shift := s_out + s_in + 3 * k
  refine ⟨(2 : ℝ) ^ (-(shift : ℤ)), 0, 4 * k * q₀, by positivity, by simp only [q₀]; nlinarith, ?_⟩
  intro b hb
  simp only [pow_zero, div_one]
  set q := b / (4 * k)
  let N := 2 ^ b
  set R' := 2 ^ (4 * k * q - s_R)
  set K := 20 * 2 ^ k
  set d_out := 2 ^ (2 * k * q - s_out)
  set ell := d_out / 4
  set c_in := 2 ^ (2 * q + s_c)
  set d_in := 2 ^ ((k - 1) * q - s_in)
  set T := c_in * d_in ^ 2
  set D := (d_out + 1 - 2 * ell) * (d_in + k) - 1
  obtain ⟨hq0, h4kq_le, hb_lt, hd_out_ge4, h2ell_le, h2ell_ge, hc_in_ge, h4kR'_le, hR'_ge_out,
    hD_pos, hstep_nat, hgap_nat, hRT_nat, hD_lo⟩ := kED_param_ineqs hk hb
  have hq0' : 2 * k + 40 ≤ q := hq0
  have hd_out_ge4' : 4 ≤ d_out := hd_out_ge4
  have hkq_ge_4k : 4 * k + 80 ≤ k * q := by
    have h1 : k * (2 * k + 40) ≤ k * q := Nat.mul_le_mul_left k hq0'
    have h2 : 2 * (2 * k + 40) ≤ k * (2 * k + 40) := Nat.mul_le_mul_right _ hk
    omega
  have h2kq_eq : 2 * k * q = 2 * (k * q) := by ring
  have h4kq_eq : 4 * k * q = 4 * (k * q) := by ring
  have hd_in_ge : 1 ≤ d_in := Nat.one_le_two_pow
  have hK1 : 1 ≤ K := by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; simp only [K]; omega
  have h2ell_le_R' : 2 * ell + 1 ≤ R' := by
    have hdR : d_out ≤ R' := Nat.pow_le_pow_right (by norm_num) (by simp only [s_R, s_out]; omega)
    have h2ell_lt : 2 * ell < d_out := by simp only [ell]; omega
    omega
  have hRη_bound : Real.exp 1 * (R' : ℝ) *
      ((12 * (k.factorial : ℝ) / (2 : ℝ) ^ k) / (c_in : ℝ) ^ k) ≤
      (1 / 1000 : ℝ) * ((2 * ell + 1 : ℕ) : ℝ) := by
    have hfac_le : (k.factorial : ℝ) ≤ (2 : ℝ) ^ (k ^ 2) := by
      have h1 : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
      have h2 : k ^ k ≤ (2 ^ k) ^ k := Nat.pow_le_pow_left (nat_le_two_pow k) k
      rw [← pow_mul, ← sq] at h2; exact_mod_cast h1.trans h2
    have hexp3 : Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num)
    have hcin_pow : (c_in : ℝ) ^ k = (2 : ℝ) ^ (2 * k * q + k * s_c) := by
      simp only [c_in, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]; congr 1; ring
    have hR'_eq : (R' : ℝ) = (2 : ℝ) ^ (4 * k * q - s_R) := by simp [R']
    have hpow_cmp : 36000 * (2 : ℝ) ^ (k ^ 2) * (2 : ℝ) ^ (4 * k * q - s_R) ≤
        (2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k * q + k * s_c) * (2 : ℝ) ^ (2 * k * q - s_out - 1) := by
      have h36 : (36000 : ℝ) ≤ (2 : ℝ) ^ 16 := by norm_num
      have h1 : 36000 * (2 : ℝ) ^ (k ^ 2) * (2 : ℝ) ^ (4 * k * q - s_R) ≤
          (2 : ℝ) ^ (16 + k ^ 2 + (4 * k * q - s_R)) := by rw [pow_add, pow_add]; gcongr
      rw [← pow_add, ← pow_add]
      refine h1.trans (pow_le_pow_right₀ (by norm_num) ?_)
      have hks : k * s_c = 2 * k ^ 2 + 20 * k := by simp only [s_c]; ring
      have hk2_ge : 4 ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul hk hk
      simp only [s_R, s_out] at *; omega
    have hnum_le : Real.exp 1 * (R' : ℝ) *
        ((12 * (k.factorial : ℝ) / (2 : ℝ) ^ k) / (c_in : ℝ) ^ k) ≤
        36 * (2 : ℝ) ^ (k ^ 2) * (2 : ℝ) ^ (4 * k * q - s_R) /
          ((2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k * q + k * s_c)) := by
      calc Real.exp 1 * (R' : ℝ) * ((12 * (k.factorial : ℝ) / (2 : ℝ) ^ k) / (c_in : ℝ) ^ k)
          ≤ 3 * (2 : ℝ) ^ (4 * k * q - s_R) *
              ((12 * (2 : ℝ) ^ (k ^ 2) / (2 : ℝ) ^ k) / (2 : ℝ) ^ (2 * k * q + k * s_c)) := by
            rw [hR'_eq, hcin_pow]; gcongr
        _ = 36 * (2 : ℝ) ^ (k ^ 2) * (2 : ℝ) ^ (4 * k * q - s_R) /
              ((2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k * q + k * s_c)) := by ring
    refine hnum_le.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h2ell_R : (2 : ℝ) ^ (2 * k * q - s_out - 1) ≤ ((2 * ell + 1 : ℕ) : ℝ) := by
      exact_mod_cast h2ell_ge
    calc 36 * (2 : ℝ) ^ (k ^ 2) * (2 : ℝ) ^ (4 * k * q - s_R)
        = (1 / 1000 : ℝ) * (36000 * (2 : ℝ) ^ (k ^ 2) * (2 : ℝ) ^ (4 * k * q - s_R)) := by ring
      _ ≤ (1 / 1000 : ℝ) * ((2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k * q + k * s_c) *
            (2 : ℝ) ^ (2 * k * q - s_out - 1)) := by gcongr
      _ ≤ (1 / 1000 : ℝ) * ((2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k * q + k * s_c) *
            ((2 * ell + 1 : ℕ) : ℝ)) := by gcongr
      _ = (1 / 1000 : ℝ) * ((2 * ell + 1 : ℕ) : ℝ) *
            ((2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k * q + k * s_c)) := by ring
  have herr_bound : ∀ ηp : ℝ, 0 ≤ ηp → ηp ≤ 1 / 2 →
      Real.exp 1 * (R' : ℝ) * ηp ≤ (1 / 1000 : ℝ) * ((2 * ell + 1 : ℕ) : ℝ) →
      2 * (((R' + 1 : ℕ) : ℝ) ^ (2 * ell) / (1 - ηp) ^ R') * ((R' * T + 1 : ℕ) : ℝ) *
        Real.exp (-((1 / (4 * (c_in : ℝ) * (d_in : ℝ)) / 2) / 2) * (N : ℝ)) ≤ 1 / 100 := by
    intro ηp hηp_nn hηp_half hRη_ratio
    have h1mη_pos : 0 < (1 - ηp) ^ R' := pow_pos (by linarith) R'
    have h1mη_ge : Real.exp (-(2 * (R' : ℝ) * ηp)) ≤ (1 - ηp) ^ R' := by
      have h1 := exp_neg_two_mul_le_one_sub hηp_nn hηp_half
      calc Real.exp (-(2 * (R' : ℝ) * ηp)) = (Real.exp (-2 * ηp)) ^ R' := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (1 - ηp) ^ R' := pow_le_pow_left₀ (Real.exp_nonneg _) h1 R'
    have h2Rη : 2 * (R' : ℝ) * ηp ≤ ((2 * ell + 1 : ℕ) : ℝ) := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h1 : 2 * (R' : ℝ) * ηp ≤ Real.exp 1 * (R' : ℝ) * ηp :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he2 (Nat.cast_nonneg R')) hηp_nn
      linarith
    have hA_exp : ((R' + 1 : ℕ) : ℝ) ^ (2 * ell) / (1 - ηp) ^ R' ≤
        Real.exp ((4 * k * q * (2 * ell) + (2 * ell + 1) : ℕ) : ℝ) := by
      have hRp1 : ((R' + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (4 * k * q) := by
        have h1 : R' < 2 ^ (4 * k * q) :=
          Nat.pow_lt_pow_right (by norm_num) (by simp only [s_R]; omega)
        exact_mod_cast (by omega : R' + 1 ≤ 2 ^ (4 * k * q))
      have hnum : ((R' + 1 : ℕ) : ℝ) ^ (2 * ell) ≤ Real.exp ((4 * k * q * (2 * ell) : ℕ) : ℝ) := by
        calc ((R' + 1 : ℕ) : ℝ) ^ (2 * ell)
            ≤ ((2 : ℝ) ^ (4 * k * q)) ^ (2 * ell) := pow_le_pow_left₀ (by positivity) hRp1 _
          _ = (2 : ℝ) ^ (4 * k * q * (2 * ell)) := by rw [← pow_mul]
          _ ≤ Real.exp ((4 * k * q * (2 * ell) : ℕ) : ℝ) := two_pow_le_exp_nat _
      have hden : ((1 - ηp) ^ R')⁻¹ ≤ Real.exp ((2 * ell + 1 : ℕ) : ℝ) := by
        calc ((1 - ηp) ^ R')⁻¹ ≤ (Real.exp (-(2 * (R' : ℝ) * ηp)))⁻¹ :=
              inv_anti₀ (Real.exp_pos _) h1mη_ge
          _ = Real.exp (2 * (R' : ℝ) * ηp) := by rw [Real.exp_neg, inv_inv]
          _ ≤ Real.exp ((2 * ell + 1 : ℕ) : ℝ) := Real.exp_le_exp.mpr h2Rη
      rw [div_eq_mul_inv]
      rw [Nat.cast_add (4 * k * q * (2 * ell)) (2 * ell + 1), Real.exp_add]
      exact mul_le_mul hnum hden (inv_nonneg.mpr h1mη_pos.le) (Real.exp_nonneg _)
    have hRT_exp : 2 * ((R' * T + 1 : ℕ) : ℝ) ≤ Real.exp ((6 * k * q + 2 : ℕ) : ℝ) :=
      (by exact_mod_cast hRT_nat : 2 * ((R' * T + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (6 * k * q + 2)).trans
        (two_pow_le_exp_nat _)
    have hgap : ((4 * k * q * (2 * ell) + (2 * ell + 1) : ℕ) : ℝ) + ((6 * k * q + 2 : ℕ) : ℝ) +
        10 ≤ ((1 / (4 * (c_in : ℝ) * (d_in : ℝ)) / 2) / 2) * (N : ℝ) := by
      have hγeq : (1 / (4 * (c_in : ℝ) * (d_in : ℝ)) / 2) / 2 =
          1 / (16 * (c_in : ℝ) * (d_in : ℝ)) := by ring
      rw [hγeq, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      have hcast : ((4 * k * q * (2 * ell) + (2 * ell + 1) + (6 * k * q + 2) + 10 : ℕ) : ℝ) *
          (16 * (c_in : ℝ) * (d_in : ℝ)) ≤ (N : ℝ) := by exact_mod_cast hgap_nat
      push_cast at hcast ⊢; linarith
    have hexp10 : Real.exp (-10 : ℝ) ≤ 1 / 100 := by
      rw [show (-10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num, Real.exp_neg]
      exact (inv_anti₀ (by positivity) (two_pow_le_exp_nat 10)).trans (by norm_num)
    calc 2 * (((R' + 1 : ℕ) : ℝ) ^ (2 * ell) / (1 - ηp) ^ R') * ((R' * T + 1 : ℕ) : ℝ) *
          Real.exp (-((1 / (4 * (c_in : ℝ) * (d_in : ℝ)) / 2) / 2) * (N : ℝ))
        = (((R' + 1 : ℕ) : ℝ) ^ (2 * ell) / (1 - ηp) ^ R') * (2 * ((R' * T + 1 : ℕ) : ℝ)) *
            Real.exp (-((1 / (4 * (c_in : ℝ) * (d_in : ℝ)) / 2) / 2) * (N : ℝ)) := by ring
      _ ≤ Real.exp ((4 * k * q * (2 * ell) + (2 * ell + 1) : ℕ) : ℝ) *
            Real.exp ((6 * k * q + 2 : ℕ) : ℝ) *
            Real.exp (-((1 / (4 * (c_in : ℝ) * (d_in : ℝ)) / 2) / 2) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hA_exp hRT_exp (by positivity) (Real.exp_nonneg _))
            (Real.exp_nonneg _)
      _ = Real.exp (((4 * k * q * (2 * ell) + (2 * ell + 1) : ℕ) : ℝ) +
            ((6 * k * q + 2 : ℕ) : ℝ) -
            ((1 / (4 * (c_in : ℝ) * (d_in : ℝ)) / 2) / 2) * (N : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-10 : ℝ) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 100 := hexp10
  have hD_lt : D < signApproxDegree (1 / 3) (kEDFun k N b) :=
    kED_dual_assembly hk rfl hK1 rfl hd_out_ge4 h2ell_le hc_in_ge hd_in_ge h4kR'_le hR'_ge_out
      rfl rfl hD_pos hstep_nat h2ell_le_R' hRη_bound herr_bound
  -- Final asymptotic comparison
  have hD_ge : (2 : ℝ) ^ ((3 * k - 1) * q - s_out - s_in - 1) ≤ (D : ℝ) := by exact_mod_cast hD_lo
  have hrpow : ((2 : ℝ) ^ b) ^ (3 / 4 - 1 / (4 * (k : ℝ))) ≤ (2 : ℝ) ^ ((3 * k - 1) * (q + 1)) := by
    have hexp_nn : (0 : ℝ) ≤ 3 / 4 - 1 / (4 * (k : ℝ)) := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h8 : 1 / (4 * (k : ℝ)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hle : ((2 : ℝ) ^ b) ≤ (2 : ℝ) ^ (4 * k * (q + 1)) := pow_le_pow_right₀ (by norm_num) hb_lt
    calc ((2 : ℝ) ^ b) ^ (3 / 4 - 1 / (4 * (k : ℝ)))
        ≤ ((2 : ℝ) ^ (4 * k * (q + 1))) ^ (3 / 4 - 1 / (4 * (k : ℝ))) :=
          Real.rpow_le_rpow (by positivity) hle hexp_nn
      _ = (2 : ℝ) ^ (((4 * k * (q + 1) : ℕ) : ℝ) * (3 / 4 - 1 / (4 * (k : ℝ)))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ (((3 * k - 1) * (q + 1) : ℕ) : ℝ) := by
          congr 1
          have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [Nat.cast_mul (3 * k - 1) (q + 1), Nat.cast_sub (by omega : 1 ≤ 3 * k)]
          push_cast; field_simp [hkne]
      _ = (2 : ℝ) ^ ((3 * k - 1) * (q + 1)) := Real.rpow_natCast 2 _
  have hscale : (2 : ℝ) ^ (-(shift : ℤ)) * (2 : ℝ) ^ ((3 * k - 1) * (q + 1)) =
      (2 : ℝ) ^ ((3 * k - 1) * q - s_out - s_in - 1) := by
    have hsplit : (2 : ℝ) ^ ((3 * k - 1) * (q + 1)) =
        (2 : ℝ) ^ shift * (2 : ℝ) ^ ((3 * k - 1) * q - s_out - s_in - 1) := by
      rw [← pow_add]; congr 1
      have h1 : (3 * k - 1) * (q + 1) = (3 * k - 1) * q + (3 * k - 1) := by ring
      have h2 : s_out + s_in + 1 ≤ (3 * k - 1) * q := by
        have : 5 * q ≤ (3 * k - 1) * q := Nat.mul_le_mul_right q (by omega)
        simp only [s_out, s_in, s_c]; omega
      simp only [shift]; omega
    rw [hsplit, zpow_neg, zpow_natCast]; field_simp
  have hD_lt_r : (D : ℝ) ≤ (signApproxDegree (1 / 3) (kEDFun k N b) : ℝ) := by
    exact_mod_cast hD_lt.le
  calc (2 : ℝ) ^ (-(shift : ℤ)) * ((2 : ℝ) ^ b) ^ (3 / 4 - 1 / (4 * (k : ℝ)))
      ≤ (2 : ℝ) ^ (-(shift : ℤ)) * (2 : ℝ) ^ ((3 * k - 1) * (q + 1)) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = (2 : ℝ) ^ ((3 * k - 1) * q - s_out - s_in - 1) := hscale
    _ ≤ (D : ℝ) := hD_ge
    _ ≤ (signApproxDegree (1 / 3) (kEDFun k N b) : ℝ) := hD_lt_r

end PaperLib.QueryComplexity
