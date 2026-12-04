module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.Order.PartialSups
public import TauCeti.Probability.Martingale.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Order.SuccPred.Nat

/-!
# Martingale and Volterra–Gronwall Estimates for Shiga's Parabolic SPDE

This module provides (under standard Lean axioms) discrete martingale and weakly-singular
Volterra–Gronwall
estimates supporting Shiga's 1D non-Lipschitz tempered parabolic SPDE weak-existence proof:

1. Discrete $L^q$ Doob maximal inequality (`partialSups_pow_le_sub_sum`,
   `integral_pow_partialSups_le`) and even-order discrete Rademacher BDG inequality
   (`rademacher_bdg_even`).
2. Discrete singular Riemann-sum estimates (`sum_step_rpow_neg_le`,
   `sum_step_inv_sqrt_mul_exp_le`) and discrete weakly-singular Volterra–Gronwall inequality
   (`discrete_volterra_gronwall`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Real Set Topology
open scoped ENNReal NNReal Topology unitInterval

namespace ProbabilityTheory.Shiga

/-! ### Section 1: Discrete $L^q$ Doob Maximal Inequality and Rademacher BDG -/

section DoobAndBDG

/-- Elementary polynomial Young inequality: for `a, b ≥ 0` and integer `q ≥ 2`,
`q * a ^ (q - 1) * b ≤ b ^ q + (q - 1) * a ^ q`. -/
lemma mul_pow_pred_le_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {q : ℕ} (hq : 2 ≤ q) :
    (q : ℝ) * a ^ (q - 1) * b ≤ b ^ q + ((q : ℝ) - 1) * a ^ q := by
  have hsum_nonneg :
      0 ≤ (b - a) * ∑ j ∈ range (q - 1), (b ^ (q - 1 - j) * a ^ j - a ^ (q - 1)) := by
    rcases le_total a b with hab | hba
    · refine mul_nonneg (sub_nonneg.2 hab) (sum_nonneg fun j hj ↦ ?_)
      have hj' : j < q - 1 := mem_range.1 hj
      have h1 : a ^ (q - 1 - j) ≤ b ^ (q - 1 - j) := pow_le_pow_left₀ ha hab _
      have h2 : a ^ (q - 1 - j) * a ^ j = a ^ (q - 1) := by
        rw [← pow_add, Nat.sub_add_cancel hj'.le]
      nlinarith [pow_nonneg ha j]
    · have hnonpos : ∑ j ∈ range (q - 1), (b ^ (q - 1 - j) * a ^ j - a ^ (q - 1)) ≤ 0 := by
        refine sum_nonpos fun j hj ↦ ?_
        have hj' : j < q - 1 := mem_range.1 hj
        have h1 : b ^ (q - 1 - j) ≤ a ^ (q - 1 - j) := pow_le_pow_left₀ hb hba _
        have h2 : a ^ (q - 1 - j) * a ^ j = a ^ (q - 1) := by
          rw [← pow_add, Nat.sub_add_cancel hj'.le]
        nlinarith [pow_nonneg ha j]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hba) hnonpos
  have hid : (b - a) * ∑ j ∈ range (q - 1), (b ^ (q - 1 - j) * a ^ j - a ^ (q - 1)) =
      b ^ q - (q : ℝ) * a ^ (q - 1) * b + ((q : ℝ) - 1) * a ^ q := by
    have hsplit : ∑ j ∈ range (q - 1), (b ^ (q - 1 - j) * a ^ j - a ^ (q - 1)) =
        (∑ j ∈ range (q - 1), b ^ (q - 1 - j) * a ^ j) - ((q - 1 : ℕ) : ℝ) * a ^ (q - 1) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    have hgeom : (b - a) * ∑ j ∈ range (q - 1), b ^ (q - 1 - j) * a ^ j =
        b ^ q - b * a ^ (q - 1) := by
      have hfac : ∑ j ∈ range (q - 1), b ^ (q - 1 - j) * a ^ j =
          b * ∑ j ∈ range (q - 1), b ^ (q - 2 - j) * a ^ j := by
        rw [mul_sum]
        refine sum_congr rfl fun j hj ↦ ?_
        have hj' : j < q - 1 := Finset.mem_range.1 hj
        have hexp : q - 1 - j = (q - 2 - j) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [hfac, ← mul_assoc, mul_comm (b - a) b, mul_assoc]
      have hcomm : (b - a) * ∑ j ∈ range (q - 1), b ^ (q - 2 - j) * a ^ j =
          b ^ (q - 1) - a ^ (q - 1) := by
        have hpow := geom_sum₂_mul b a (q - 1)
        have hrev : ∑ j ∈ range (q - 1), b ^ (q - 2 - j) * a ^ j =
            ∑ j ∈ range (q - 1), b ^ j * a ^ (q - 1 - 1 - j) := by
          rw [← sum_range_reflect (fun j ↦ b ^ j * a ^ (q - 1 - 1 - j)) (q - 1)]
          refine sum_congr rfl fun j hj ↦ ?_
          have hj' : j < q - 1 := Finset.mem_range.1 hj
          have h1 : q - 1 - 1 - (q - 1 - 1 - j) = j := by omega
          have h2 : q - 1 - 1 - j = q - 2 - j := by omega
          rw [h1, h2]
        rw [hrev, mul_comm]
        simpa [Nat.sub_sub] using hpow
      rw [hcomm, mul_sub, ← pow_succ']
      have hq1 : q - 1 + 1 = q := by omega
      rw [hq1]
    have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsplit, mul_sub, hgeom, hcast]
    have hpow_a : a * a ^ (q - 1) = a ^ q := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hexp2 : (b - a) * (((q : ℝ) - 1) * a ^ (q - 1)) =
        ((q : ℝ) - 1) * b * a ^ (q - 1) - ((q : ℝ) - 1) * a ^ q := by
      rw [← hpow_a]; ring
    rw [hexp2]
    ring
  linarith

/-- Pathwise Acciaio–Beiglböck–Penkner–Schachermayer–Temme inequality for integer `q ≥ 2` and
nonnegative sequence `x : ℕ → ℝ`. -/
theorem partialSups_pow_le_sub_sum {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) {q : ℕ} (hq : 2 ≤ q)
    (n : ℕ) :
    (partialSups x n) ^ q ≤ ((q : ℝ) / ((q : ℝ) - 1)) ^ q * (x n) ^ q -
      ((q : ℝ) ^ 2 / ((q : ℝ) - 1)) *
        ∑ k ∈ range n, (partialSups x k) ^ (q - 1) * (x (k + 1) - x k) := by
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hM_nn : ∀ k, 0 ≤ partialSups x k := fun k ↦ (hx k).trans (le_partialSups x k)
  have hstep : ∀ m : ℕ, ((q : ℝ) - 1) / (q : ℝ) * (partialSups x m) ^ q ≤
      (partialSups x m) ^ (q - 1) * x m -
        ∑ k ∈ range m, (partialSups x k) ^ (q - 1) * (x (k + 1) - x k) := by
    intro m
    induction m with
    | zero =>
      simp only [partialSups_zero, range_zero, sum_empty, sub_zero]
      have hmul : x 0 ^ (q - 1) * x 0 = x 0 ^ q := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hmul]
      have hle1 : ((q : ℝ) - 1) / (q : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith [pow_nonneg (hx 0) q]
    | succ m ih =>
      have hmax := partialSups_succ x m
      simp only [Order.succ_eq_add_one] at hmax
      rw [sum_range_succ, hmax]
      rcases le_total (x (m + 1)) (partialSups x m) with hle | hle
      · rw [sup_eq_left.2 hle]
        linarith
      · rw [sup_eq_right.2 hle]
        have hkey := mul_pow_pred_le_add_pow (hM_nn m) (hx (m + 1)) hq
        have hmul : (x (m + 1)) ^ (q - 1) * x (m + 1) = (x (m + 1)) ^ q := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
        have hdiv : ((q : ℝ) - 1) / (q : ℝ) * ((x (m + 1)) ^ q - (partialSups x m) ^ q) ≤
            ((x (m + 1)) ^ (q - 1) - (partialSups x m) ^ (q - 1)) * x (m + 1) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hq_pos]
          nlinarith [hmul, hkey]
        linarith
  have hmain := hstep n
  have hB_nn : 0 ≤ ((q : ℝ) / ((q : ℝ) - 1)) * x n := mul_nonneg (by positivity) (hx n)
  have hyoung := mul_pow_pred_le_add_pow (hM_nn n) hB_nn hq
  rw [mul_pow] at hyoung
  have hmul_q : ((q : ℝ) ^ 2 / ((q : ℝ) - 1)) * (((q : ℝ) - 1) / (q : ℝ)) = (q : ℝ) := by
    field_simp [hq1_pos.ne']
  have hmul_c : ((q : ℝ) ^ 2 / ((q : ℝ) - 1)) * ((partialSups x n) ^ (q - 1) * x n) =
      (q : ℝ) * (partialSups x n) ^ (q - 1) * (((q : ℝ) / ((q : ℝ) - 1)) * x n) := by
    field_simp [hq1_pos.ne']
  have hscaled : (q : ℝ) * (partialSups x n) ^ q ≤
      (q : ℝ) * (partialSups x n) ^ (q - 1) * (((q : ℝ) / ((q : ℝ) - 1)) * x n) -
        ((q : ℝ) ^ 2 / ((q : ℝ) - 1)) *
          ∑ k ∈ range n, (partialSups x k) ^ (q - 1) * (x (k + 1) - x k) := by
    have hpos : 0 ≤ (q : ℝ) ^ 2 / ((q : ℝ) - 1) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hmain hpos
    rw [← mul_assoc, hmul_q, mul_sub, hmul_c] at h1
    exact h1
  linarith

/-- **Doob's `L^q` maximal inequality** for a nonnegative discrete submartingale and any integer
`q ≥ 2`. -/
theorem integral_pow_partialSups_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    (hf : Submartingale f ℱ μ) (hpos : ∀ k, 0 ≤ f k) {q : ℕ} (hq : 2 ≤ q) (n : ℕ)
    (hn : MemLp (f n) q μ) :
    ∫ ω, (partialSups f n ω) ^ q ∂μ ≤
      ((q : ℝ) / ((q : ℝ) - 1)) ^ q * ∫ ω, (f n ω) ^ q ∂μ := by
  have hq1_en : (1 : ℝ≥0∞) ≤ (q : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ q)
  have hq0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hL : ∀ k ≤ n, MemLp (f k) q μ := fun k hk ↦
    hf.memLp_of_le hk (.of_forall (hpos k)) hq1_en hn
  have hM : ∀ k ≤ n, MemLp (partialSups f k) q μ := fun k hk ↦ by
    rw [partialSups_apply]
    exact Finset.sup'_induction _ _ (p := fun g ↦ MemLp g q μ)
      (fun _ ha _ hb ↦ ha.sup hb) (fun j hj ↦ hL j ((Finset.mem_Iic.1 hj).trans hk))
  have hint_pow : ∀ {g : Ω → ℝ}, MemLp g q μ → Integrable (fun ω ↦ (g ω) ^ q) μ := by
    intro g hg
    have hg' := hg.integrable_norm_rpow hq0 (ENNReal.natCast_ne_top q)
    refine hg'.mono' (hg.aestronglyMeasurable.pow q) (.of_forall fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast, abs_pow, le_rfl]
  have hprod : ∀ {g h : Ω → ℝ}, (∀ ω, 0 ≤ g ω) → (∀ ω, 0 ≤ h ω) →
      MemLp g q μ → MemLp h q μ →
      Integrable (fun ω ↦ (g ω) ^ (q - 1) * h ω) μ := by
    intro g h hg0 hh0 hg hh
    refine ((hint_pow hg).add (hint_pow hh)).mono'
      ((hg.aestronglyMeasurable.pow (q - 1)).mul hh.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ (g ω) ^ (q - 1) * h ω := mul_nonneg (pow_nonneg (hg0 ω) _) (hh0 ω)
    rw [Real.norm_of_nonneg hnn]
    simp only [Pi.add_apply]
    rcases le_total (g ω) (h ω) with hle | hle
    · have h1 : (g ω) ^ (q - 1) * h ω ≤ (h ω) ^ q := by
        calc (g ω) ^ (q - 1) * h ω ≤ (h ω) ^ (q - 1) * h ω :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hg0 ω) hle _) (hh0 ω)
          _ = (h ω) ^ q := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      linarith [pow_nonneg (hg0 ω) q]
    · have h1 : (g ω) ^ (q - 1) * h ω ≤ (g ω) ^ q := by
        calc (g ω) ^ (q - 1) * h ω ≤ (g ω) ^ (q - 1) * g ω :=
              mul_le_mul_of_nonneg_left hle (pow_nonneg (hg0 ω) _)
          _ = (g ω) ^ q := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      linarith [pow_nonneg (hh0 ω) q]
  have hMa : ∀ k, StronglyMeasurable[ℱ k] (partialSups f k) := fun k ↦ by
    let : MeasurableSpace Ω := ℱ k
    rw [partialSups_apply]
    exact Finset.sup'_induction _ _ (fun _ ha _ hb ↦ ha.sup hb)
      (fun j hj ↦ (hf.stronglyAdapted j).mono (ℱ.mono (Finset.mem_Iic.1 hj)))
  have hM0 : ∀ k ω, 0 ≤ partialSups f k ω := fun k ω ↦ (hpos k ω).trans (le_partialSups f k ω)
  have hG_int : ∀ k < n,
      Integrable (fun ω ↦ (partialSups f k ω) ^ (q - 1) * (f (k + 1) ω - f k ω)) μ := by
    intro k hk
    have h1 := hprod (hM0 k) (hpos (k + 1)) (hM k (by omega)) (hL (k + 1) (by omega))
    have h2 := hprod (hM0 k) (hpos k) (hM k (by omega)) (hL k (by omega))
    exact (h1.sub h2).congr (.of_forall fun ω ↦ by simp only [Pi.sub_apply, mul_sub])
  have hG_nonneg : ∀ k < n,
      0 ≤ ∫ ω, (partialSups f k ω) ^ (q - 1) * (f (k + 1) ω - f k ω) ∂μ := by
    intro k hk
    have h1 := hprod (hM0 k) (hpos (k + 1)) (hM k (by omega)) (hL (k + 1) (by omega))
    have h2 := hprod (hM0 k) (hpos k) (hM k (by omega)) (hL k (by omega))
    have hle := hf.integral_mul_le (Nat.le_succ k) ((hMa k).pow (q - 1))
      (.of_forall fun ω ↦ pow_nonneg (hM0 k ω) _) h2 h1
    simp only [Pi.pow_apply, Nat.succ_eq_add_one] at hle
    simp_rw [mul_sub]
    rw [integral_sub h1 h2]
    linarith
  have hsum_int : Integrable
      (fun ω ↦ ∑ k ∈ range n, (partialSups f k ω) ^ (q - 1) * (f (k + 1) ω - f k ω)) μ :=
    integrable_finsetSum _ fun k hk ↦ hG_int k (mem_range.1 hk)
  have hsum_nonneg : 0 ≤ ∫ ω, ∑ k ∈ range n,
      (partialSups f k ω) ^ (q - 1) * (f (k + 1) ω - f k ω) ∂μ := by
    rw [integral_finsetSum _ fun k hk ↦ hG_int k (mem_range.1 hk)]
    exact sum_nonneg fun k hk ↦ hG_nonneg k (mem_range.1 hk)
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hbound := integral_mono (hint_pow (hM n le_rfl))
    (((hint_pow (hL n le_rfl)).const_mul (((q : ℝ) / ((q : ℝ) - 1)) ^ q)).sub
      (hsum_int.const_mul ((q : ℝ) ^ 2 / ((q : ℝ) - 1))))
    (fun ω ↦ by
      simpa only [Pi.partialSups_apply, Pi.sub_apply] using
        partialSups_pow_le_sub_sum (fun k ↦ hpos k ω) hq n)
  simp only [Pi.sub_apply] at hbound
  rw [integral_sub ((hint_pow (hL n le_rfl)).const_mul _) (hsum_int.const_mul _),
    integral_const_mul, integral_const_mul] at hbound
  have hc_nn : 0 ≤ (q : ℝ) ^ 2 / ((q : ℝ) - 1) := by positivity
  nlinarith

/-- Elementary integer Young inequality with parameter `ε ∈ (0, 1]`:
for `a, b ≥ 0` and `1 ≤ j ≤ p`, `a ^ (p - j) * b ^ j ≤ ε * a ^ p + ε⁻¹ ^ p * b ^ p`. -/
lemma pow_sub_mul_pow_le_eps {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {p j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p) :
    a ^ (p - j) * b ^ j ≤ ε * a ^ p + ε⁻¹ ^ p * b ^ p := by
  have hinv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).2 hε1
  rcases le_total a (ε⁻¹ * b) with hle | hle
  · have h1 : a ^ (p - j) ≤ (ε⁻¹ * b) ^ (p - j) := pow_le_pow_left₀ ha hle _
    have h2 : ε⁻¹ ^ (p - j) ≤ ε⁻¹ ^ p := pow_le_pow_right₀ hinv1 (Nat.sub_le p j)
    have h3 : a ^ (p - j) * b ^ j ≤ ε⁻¹ ^ p * b ^ p := by
      calc a ^ (p - j) * b ^ j ≤ (ε⁻¹ * b) ^ (p - j) * b ^ j :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg hb j)
        _ = ε⁻¹ ^ (p - j) * b ^ p := by
            rw [mul_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel hjp]
        _ ≤ ε⁻¹ ^ p * b ^ p := mul_le_mul_of_nonneg_right h2 (pow_nonneg hb p)
    linarith [mul_nonneg hε0.le (pow_nonneg ha p)]
  · have hba : b ≤ ε * a := by
      calc b = ε * (ε⁻¹ * b) := by field_simp [hε0.ne']
        _ ≤ ε * a := mul_le_mul_of_nonneg_left hle hε0.le
    have h1 : b ^ j ≤ (ε * a) ^ j := pow_le_pow_left₀ hb hba _
    have h2 : ε ^ j ≤ ε := by
      simpa using pow_le_pow_of_le_one hε0.le hε1 (by omega : 1 ≤ j)
    have h3 : a ^ (p - j) * b ^ j ≤ ε * a ^ p := by
      calc a ^ (p - j) * b ^ j ≤ a ^ (p - j) * (ε * a) ^ j :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg ha _)
        _ = ε ^ j * a ^ p := by
            rw [mul_pow, ← mul_assoc, mul_comm (a ^ (p - j)) (ε ^ j), mul_assoc, ← pow_add,
              Nat.sub_add_cancel hjp]
        _ ≤ ε * a ^ p := mul_le_mul_of_nonneg_right h2 (pow_nonneg ha p)
    linarith [mul_nonneg (pow_nonneg (inv_nonneg.2 hε0.le) p) (pow_nonneg hb p)]

/-- Explicit constant in the discrete even-order Rademacher BDG inequality. -/
def rademacherBdgConst (p : ℕ) : ℝ :=
  2 * (4 : ℝ) ^ p * (2 * (16 : ℝ) ^ p) ^ p

lemma rademacherBdgConst_pos (p : ℕ) : 0 < rademacherBdgConst p := by
  unfold rademacherBdgConst; positivity

/-- For nonnegative reals `a i` and `j ≥ 1`, `∑ a_i ^ j ≤ (∑ a_i) ^ j`. -/
lemma sum_pow_le_pow_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i)
    {j : ℕ} (hj : 1 ≤ j) :
    ∑ i ∈ s, a i ^ j ≤ (∑ i ∈ s, a i) ^ j := by
  have hsum_nn : 0 ≤ ∑ i ∈ s, a i := sum_nonneg ha
  calc ∑ i ∈ s, a i ^ j
      = ∑ i ∈ s, a i * a i ^ (j - 1) := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [← pow_succ', Nat.sub_add_cancel hj]
    _ ≤ ∑ i ∈ s, a i * (∑ k ∈ s, a k) ^ (j - 1) := by
        refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (ha i hi) (single_le_sum ha hi) _) (ha i hi)
    _ = (∑ i ∈ s, a i) * (∑ i ∈ s, a i) ^ (j - 1) := by rw [← sum_mul]
    _ = (∑ i ∈ s, a i) ^ j := by rw [← pow_succ', Nat.sub_add_cancel hj]

/-- **Discrete Rademacher BDG inequality for even powers `2p`** (`p ≥ 1`). -/
theorem rademacher_bdg_even {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (𝒢 : Filtration ℕ mΩ) (L : ℕ) (X ε : ℕ → Ω → ℝ)
    (hX_meas : ∀ r < L, StronglyMeasurable[𝒢 r] (X r))
    (hX_bdd : ∀ r < L, ∃ C, ∀ ω, |X r ω| ≤ C)
    (hε_meas : ∀ r < L, StronglyMeasurable[𝒢 (r + 1)] (ε r))
    (hε_sq : ∀ r < L, ∀ ω, (ε r ω) ^ 2 = 1)
    (hε_orth : ∀ r < L, P[ε r | 𝒢 r] =ᵐ[P] 0)
    {p : ℕ} (hp : 1 ≤ p) :
    ∫ ω, (∑ r ∈ range L, X r ω * ε r ω) ^ (2 * p) ∂P ≤
      rademacherBdgConst p * ∫ ω, (∑ r ∈ range L, (X r ω) ^ 2) ^ p ∂P := by
  have hε_abs : ∀ r < L, ∀ ω, |ε r ω| = 1 := fun r hr ω ↦ by
    have h1 : |ε r ω| ^ 2 = 1 := by rw [sq_abs, hε_sq r hr ω]
    nlinarith [abs_nonneg (ε r ω)]
  let B : ℕ → ℝ := fun r ↦ if hr : r < L then max 0 (Classical.choose (hX_bdd r hr)) else 0
  have hB_bound : ∀ r < L, ∀ ω, |X r ω| ≤ B r := fun r hr ω ↦ by
    simp only [B, hr, ↓reduceDIte]
    exact (Classical.choose_spec (hX_bdd r hr) ω).trans (le_max_right _ _)
  let S : ℕ → Ω → ℝ := fun m ω ↦ ∑ r ∈ range (min m L), X r ω * ε r ω
  have hS_meas : ∀ m, StronglyMeasurable[𝒢 m] (S m) := fun m ↦ by
    refine Finset.stronglyMeasurable_fun_sum (range (min m L)) fun r hr ↦ ?_
    have hr' : r < min m L := Finset.mem_range.1 hr
    have hrL : r < L := lt_of_lt_of_le hr' (min_le_right m L)
    have hrm : r + 1 ≤ m := by omega
    exact ((hX_meas r hrL).mono (𝒢.mono (by omega))).mul ((hε_meas r hrL).mono (𝒢.mono hrm))
  have hS_bdd : ∀ m, ∃ C, ∀ ω, |S m ω| ≤ C := fun m ↦ by
    refine ⟨∑ r ∈ range (min m L), B r, fun ω ↦ ?_⟩
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr ↦ ?_)
    have hrL : r < L := lt_of_lt_of_le (Finset.mem_range.1 hr) (min_le_right m L)
    rw [abs_mul, hε_abs r hrL ω, mul_one]
    exact hB_bound r hrL ω
  have hInt_of_bdd : ∀ {f : Ω → ℝ}, StronglyMeasurable f → (∃ C, ∀ ω, |f ω| ≤ C) →
      Integrable f P := fun {f} hf ⟨C, hC⟩ ↦
    (integrable_const C).mono' hf.aestronglyMeasurable (.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using hC ω)
  have hMemLp_of_bdd : ∀ {f : Ω → ℝ} {q : ℝ≥0∞}, StronglyMeasurable f → (∃ C, ∀ ω, |f ω| ≤ C) →
      MemLp f q P := fun {f} {q} hf ⟨C, hC⟩ ↦
    MemLp.of_bound hf.aestronglyMeasurable C (.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using hC ω)
  have hS_int : ∀ m, Integrable (S m) P := fun m ↦
    hInt_of_bdd ((hS_meas m).mono (𝒢.le m)) (hS_bdd m)
  have hε_int : ∀ r < L, Integrable (ε r) P := fun r hr ↦
    hInt_of_bdd ((hε_meas r hr).mono (𝒢.le (r + 1))) ⟨1, fun ω ↦ (hε_abs r hr ω).le⟩
  have hS_succ : ∀ m, P[S (m + 1) | 𝒢 m] =ᵐ[P] S m := by
    intro m
    by_cases hm : m < L
    · have hmin1 : min (m + 1) L = m + 1 := by omega
      have hmin0 : min m L = m := by omega
      have hfun : S (m + 1) = S m + X m * ε m := by
        ext ω
        simp only [S, Pi.add_apply, Pi.mul_apply, hmin1, hmin0, sum_range_succ]
      have hXε_int : Integrable (X m * ε m) P := by
        refine hInt_of_bdd (((hX_meas m hm).mono (𝒢.le m)).mul
          ((hε_meas m hm).mono (𝒢.le (m + 1)))) ⟨B m, fun ω ↦ ?_⟩
        simp only [Pi.mul_apply, abs_mul, hε_abs m hm ω, mul_one]
        exact hB_bound m hm ω
      have h1 : P[S m + X m * ε m | 𝒢 m] =ᵐ[P] P[S m | 𝒢 m] + P[X m * ε m | 𝒢 m] :=
        condExp_add (hS_int m) hXε_int (𝒢 m)
      have h2 : P[S m | 𝒢 m] = S m := condExp_of_stronglyMeasurable (𝒢.le m) (hS_meas m) (hS_int m)
      have h3 : P[X m * ε m | 𝒢 m] =ᵐ[P] X m * P[ε m | 𝒢 m] :=
        condExp_mul_of_stronglyMeasurable_left (hX_meas m hm) hXε_int (hε_int m hm)
      rw [hfun]
      filter_upwards [h1, h3, hε_orth m hm] with ω h1ω h3ω h0ω
      rw [h1ω, h2, Pi.add_apply, h3ω, Pi.mul_apply, h0ω, Pi.zero_apply, mul_zero, add_zero]
    · have hmin : min (m + 1) L = min m L := by omega
      have hfun : S (m + 1) = S m := by ext ω; simp only [S, hmin]
      rw [hfun, condExp_of_stronglyMeasurable (𝒢.le m) (hS_meas m) (hS_int m)]
  have hS_mart : Martingale S 𝒢 P := by
    refine ⟨hS_meas, fun i j hij ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    clear hij
    induction d with
    | zero =>
      simpa using (condExp_of_stronglyMeasurable (𝒢.le i) (hS_meas i) (hS_int i)).eventuallyEq
    | succ d ih =>
      have htower : P[P[S (i + d + 1) | 𝒢 (i + d)] | 𝒢 i] =ᵐ[P] P[S (i + d + 1) | 𝒢 i] :=
        condExp_condExp_of_le (𝒢.mono (by omega)) (𝒢.le (i + d))
      have hcongr : P[P[S (i + d + 1) | 𝒢 (i + d)] | 𝒢 i] =ᵐ[P] P[S (i + d) | 𝒢 i] :=
        condExp_congr_ae (hS_succ (i + d))
      exact (htower.symm.trans hcongr).trans ih
  have h_orth_mul : ∀ r < L, ∀ (Y : Ω → ℝ), StronglyMeasurable[𝒢 r] Y →
      (∃ C, ∀ ω, |Y ω| ≤ C) → ∫ ω, Y ω * ε r ω ∂P = 0 := by
    intro r hr Y hY ⟨CY, hCY⟩
    have hYε_int : Integrable (Y * ε r) P :=
      hInt_of_bdd ((hY.mono (𝒢.le r)).mul ((hε_meas r hr).mono (𝒢.le (r + 1))))
        ⟨CY, fun ω ↦ by
          simp only [Pi.mul_apply, abs_mul, hε_abs r hr ω, mul_one]
          exact hCY ω⟩
    have hce := condExp_mul_of_stronglyMeasurable_left hY hYε_int (hε_int r hr)
    calc ∫ ω, Y ω * ε r ω ∂P
        = ∫ ω, P[Y * ε r | 𝒢 r] ω ∂P := (integral_condExp (𝒢.le r)).symm
      _ = ∫ ω, (Y * P[ε r | 𝒢 r]) ω ∂P := integral_congr_ae hce
      _ = ∫ ω, (0 : ℝ) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hε_orth r hr] with ω hω
          simp [Pi.mul_apply, hω]
      _ = 0 := by simp
  have h_step_exp : ∀ r < L,
      ∫ ω, (S (r + 1) ω) ^ (2 * p) ∂P - ∫ ω, (S r ω) ^ (2 * p) ∂P =
        ∑ j ∈ Finset.Icc 1 p, ((2 * p).choose (2 * j) : ℝ) *
          ∫ ω, (S r ω) ^ (2 * (p - j)) * (X r ω) ^ (2 * j) ∂P := by
    intro r hr
    have hmin1 : min (r + 1) L = r + 1 := by omega
    have hmin0 : min r L = r := by omega
    have hSr1 : ∀ ω, S (r + 1) ω = X r ω * ε r ω + S r ω := fun ω ↦ by
      simp only [S, hmin1, hmin0, sum_range_succ, add_comm]
    have hterm_int : ∀ k ∈ range (2 * p + 1), Integrable
        (fun ω ↦ (X r ω * ε r ω) ^ k * (S r ω) ^ (2 * p - k) * ((2 * p).choose k : ℝ)) P := by
      intro k _
      obtain ⟨CS, hCS⟩ := hS_bdd r
      have hmeas : StronglyMeasurable
          (fun ω ↦ (X r ω * ε r ω) ^ k * (S r ω) ^ (2 * p - k) * ((2 * p).choose k : ℝ)) :=
        (((((hX_meas r hr).mono (𝒢.le r)).mul
          ((hε_meas r hr).mono (𝒢.le (r + 1)))).pow k).mul
          (((hS_meas r).mono (𝒢.le r)).pow (2 * p - k))).mul stronglyMeasurable_const
      refine hInt_of_bdd hmeas
        ⟨(max 0 (B r)) ^ k * (max 0 CS) ^ (2 * p - k) * ((2 * p).choose k : ℝ), fun ω ↦ ?_⟩
      rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_mul, hε_abs r hr ω, mul_one,
        Nat.abs_cast ((2 * p).choose k)]
      have h1 : |X r ω| ^ k ≤ (max 0 (B r)) ^ k :=
        pow_le_pow_left₀ (abs_nonneg _) ((hB_bound r hr ω).trans (le_max_right _ _)) k
      have h2 : |S r ω| ^ (2 * p - k) ≤ (max 0 CS) ^ (2 * p - k) :=
        pow_le_pow_left₀ (abs_nonneg _) ((hCS ω).trans (le_max_right _ _)) _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul h1 h2 (pow_nonneg (abs_nonneg _) _) (pow_nonneg (le_max_left _ _) _))
        (Nat.cast_nonneg _)
    have hexpand : ∫ ω, (S (r + 1) ω) ^ (2 * p) ∂P =
        ∑ k ∈ range (2 * p + 1),
          ∫ ω, (X r ω * ε r ω) ^ k * (S r ω) ^ (2 * p - k) * ((2 * p).choose k : ℝ) ∂P := by
      have hpt : (fun ω ↦ (S (r + 1) ω) ^ (2 * p)) = fun ω ↦
          ∑ k ∈ range (2 * p + 1),
            (X r ω * ε r ω) ^ k * (S r ω) ^ (2 * p - k) * ((2 * p).choose k : ℝ) := by
        ext ω; rw [hSr1 ω, add_pow]
      rw [hpt, integral_finsetSum _ hterm_int]
    rw [hexpand, sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_cancel_right]
    have hsplit_ev_od : ∀ k ∈ range (2 * p),
        ∫ ω, (X r ω * ε r ω) ^ (k + 1) * (S r ω) ^ (2 * p - (k + 1)) *
          ((2 * p).choose (k + 1) : ℝ) ∂P =
        if Even (k + 1) then
          ((2 * p).choose (k + 1) : ℝ) *
            ∫ ω, (S r ω) ^ (2 * p - (k + 1)) * (X r ω) ^ (k + 1) ∂P
        else 0 := by
      intro k _
      split_ifs with hev
      · obtain ⟨j, hj⟩ := hev
        have hεpow : ∀ ω, (ε r ω) ^ (k + 1) = 1 := fun ω ↦ by
          rw [hj, ← two_mul, pow_mul, hε_sq r hr ω, one_pow]
        have hcongr : (fun ω ↦ (X r ω * ε r ω) ^ (k + 1) * (S r ω) ^ (2 * p - (k + 1)) *
            ((2 * p).choose (k + 1) : ℝ)) =
            fun ω ↦ ((2 * p).choose (k + 1) : ℝ) *
              ((S r ω) ^ (2 * p - (k + 1)) * (X r ω) ^ (k + 1)) := by
          ext ω; rw [mul_pow, hεpow ω, mul_one]; ring
        rw [hcongr, integral_const_mul]
      · have hodd : Odd (k + 1) := Nat.not_even_iff_odd.1 hev
        obtain ⟨j, hj⟩ := hodd
        have hεpow : ∀ ω, (ε r ω) ^ (k + 1) = ε r ω := fun ω ↦ by
          rw [hj, pow_add, pow_one, pow_mul, hε_sq r hr ω, one_pow, one_mul]
        have hcongr : (fun ω ↦ (X r ω * ε r ω) ^ (k + 1) * (S r ω) ^ (2 * p - (k + 1)) *
            ((2 * p).choose (k + 1) : ℝ)) =
            fun ω ↦ (((2 * p).choose (k + 1) : ℝ) *
              ((S r ω) ^ (2 * p - (k + 1)) * (X r ω) ^ (k + 1))) * ε r ω := by
          ext ω; rw [mul_pow, hεpow ω]; ring
        rw [hcongr]
        obtain ⟨CS, hCS⟩ := hS_bdd r
        refine h_orth_mul r hr _ (stronglyMeasurable_const.mul
          (((hS_meas r).pow _).mul ((hX_meas r hr).pow _)))
          ⟨((2 * p).choose (k + 1) : ℝ) *
              ((max 0 CS) ^ (2 * p - (k + 1)) * (max 0 (B r)) ^ (k + 1)),
            fun ω ↦ ?_⟩
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
        refine mul_le_mul_of_nonneg_left (mul_le_mul
          (pow_le_pow_left₀ (abs_nonneg _) ((hCS ω).trans (le_max_right _ _)) _)
          (pow_le_pow_left₀ (abs_nonneg _) ((hB_bound r hr ω).trans (le_max_right _ _)) _)
          (pow_nonneg (abs_nonneg _) _) (pow_nonneg (le_max_left _ _) _)) (Nat.cast_nonneg _)
    rw [sum_congr rfl hsplit_ev_od, ← sum_filter]
    refine Finset.sum_bij (fun k _ ↦ (k + 1) / 2) ?_ ?_ ?_ ?_
    · intro k hk
      rw [mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      obtain ⟨j, hj⟩ := hk.2
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [mem_filter, Finset.mem_range] at hk₁ hk₂
      obtain ⟨j₁, hj₁⟩ := hk₁.2
      obtain ⟨j₂, hj₂⟩ := hk₂.2
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨2 * j - 1, ?_, by omega⟩
      rw [mem_filter, Finset.mem_range]
      exact ⟨by omega, ⟨j, by omega⟩⟩
    · intro k hk
      rw [mem_filter, Finset.mem_range] at hk
      obtain ⟨j, hj⟩ := hk.2
      have h2j : 2 * ((k + 1) / 2) = k + 1 := by omega
      have hsub : 2 * (p - (k + 1) / 2) = 2 * p - (k + 1) := by omega
      rw [h2j, hsub]
  have h_tele : ∫ ω, (S L ω) ^ (2 * p) ∂P =
      ∑ j ∈ Finset.Icc 1 p, ((2 * p).choose (2 * j) : ℝ) *
        ∫ ω, (∑ r ∈ range L, (S r ω) ^ (2 * (p - j)) * (X r ω) ^ (2 * j)) ∂P := by
    have hS0 : ∫ ω, (S 0 ω) ^ (2 * p) ∂P = 0 := by
      have hzero : (fun ω ↦ (S 0 ω) ^ (2 * p)) = 0 := by
        ext ω; simp [S, zero_pow (by omega : 2 * p ≠ 0)]
      simp [hzero]
    have hsum_tele : ∫ ω, (S L ω) ^ (2 * p) ∂P - ∫ ω, (S 0 ω) ^ (2 * p) ∂P =
        ∑ r ∈ range L, (∫ ω, (S (r + 1) ω) ^ (2 * p) ∂P - ∫ ω, (S r ω) ^ (2 * p) ∂P) :=
      (sum_range_sub (fun m ↦ ∫ ω, (S m ω) ^ (2 * p) ∂P) L).symm
    rw [hS0, sub_zero] at hsum_tele
    rw [hsum_tele, sum_congr rfl fun r hr ↦ h_step_exp r (Finset.mem_range.1 hr), sum_comm]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [← mul_sum]
    congr 1
    rw [← integral_finsetSum]
    intro r hr
    have hrL : r < L := Finset.mem_range.1 hr
    obtain ⟨CS, hCS⟩ := hS_bdd r
    refine hInt_of_bdd ((((hS_meas r).mono (𝒢.le r)).pow _).mul
      (((hX_meas r hrL).mono (𝒢.le r)).pow _))
      ⟨(max 0 CS) ^ (2 * (p - j)) * (max 0 (B r)) ^ (2 * j), fun ω ↦ ?_⟩
    rw [abs_mul, abs_pow, abs_pow]
    exact mul_le_mul
      (pow_le_pow_left₀ (abs_nonneg _) ((hCS ω).trans (le_max_right _ _)) _)
      (pow_le_pow_left₀ (abs_nonneg _) ((hB_bound r hrL ω).trans (le_max_right _ _)) _)
      (pow_nonneg (abs_nonneg _) _) (pow_nonneg (le_max_left _ _) _)
  -- Apply pointwise Young + Doob L^(2p) maximal inequality
  let M : Ω → ℝ := partialSups (fun m ω ↦ |S m ω|) L
  let Q : Ω → ℝ := fun ω ↦ ∑ r ∈ range L, (X r ω) ^ 2
  have hM_nn : ∀ ω, 0 ≤ M ω := fun ω ↦ by
    dsimp only [M]
    rw [Pi.partialSups_apply]
    exact (abs_nonneg (S L ω)).trans (le_partialSups (fun m ↦ |S m ω|) L)
  have hQ_nn : ∀ ω, 0 ≤ Q ω := fun ω ↦ sum_nonneg fun r _ ↦ sq_nonneg _
  have hM_meas : StronglyMeasurable M := by
    dsimp only [M]
    rw [partialSups_apply]
    exact Finset.sup'_induction _ _ (fun _ ha _ hb ↦ ha.sup hb)
      (fun j _ ↦ continuous_abs.comp_stronglyMeasurable ((hS_meas j).mono (𝒢.le j)))
  have hM_bdd : ∃ C, ∀ ω, |M ω| ≤ C := by
    let CM : ℝ := ∑ m ∈ range (L + 1), max 0 (Classical.choose (hS_bdd m))
    refine ⟨CM, fun ω ↦ ?_⟩
    rw [abs_of_nonneg (hM_nn ω)]
    dsimp only [M]
    rw [Pi.partialSups_apply, partialSups_apply, Finset.sup'_le_iff]
    intro m hm
    have hm' : m ∈ range (L + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_Iic.1 hm))
    exact ((Classical.choose_spec (hS_bdd m) ω).trans (le_max_right _ _)).trans
      (single_le_sum (f := fun k ↦ max 0 (Classical.choose (hS_bdd k)))
        (fun k _ ↦ le_max_left 0 _) hm')
  have hQ_meas : StronglyMeasurable Q :=
    Finset.stronglyMeasurable_fun_sum (range L) fun r hr ↦
      ((hX_meas r (Finset.mem_range.1 hr)).mono (𝒢.le r)).pow 2
  have hQ_bdd : ∃ C, ∀ ω, |Q ω| ≤ C := by
    refine ⟨∑ r ∈ range L, (max 0 (B r)) ^ 2, fun ω ↦ ?_⟩
    rw [abs_of_nonneg (hQ_nn ω)]
    refine sum_le_sum fun r hr ↦ ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((hB_bound r (Finset.mem_range.1 hr) ω).trans (le_max_right _ _)) 2
  have hM_int : Integrable (fun ω ↦ (M ω) ^ (2 * p)) P := by
    obtain ⟨C, hC⟩ := hM_bdd
    exact hInt_of_bdd (hM_meas.pow (2 * p))
      ⟨(max 0 C) ^ (2 * p), fun ω ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((hC ω).trans (le_max_right _ _)) _⟩
  have hQ_int : Integrable (fun ω ↦ (Q ω) ^ p) P := by
    obtain ⟨C, hC⟩ := hQ_bdd
    exact hInt_of_bdd (hQ_meas.pow p)
      ⟨(max 0 C) ^ p, fun ω ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((hC ω).trans (le_max_right _ _)) _⟩
  let eps : ℝ := (2 * (16 : ℝ) ^ p)⁻¹
  have heps_pos : 0 < eps := by unfold eps; positivity
  have heps_le : eps ≤ 1 := by
    unfold eps
    refine inv_le_one_of_one_le₀ ?_
    have h1 : (1 : ℝ) ≤ (16 : ℝ) ^ p := one_le_pow₀ (by norm_num)
    linarith
  have hj_bound : ∀ j ∈ Finset.Icc 1 p,
      ∫ ω, (∑ r ∈ range L, (S r ω) ^ (2 * (p - j)) * (X r ω) ^ (2 * j)) ∂P ≤
        eps * ∫ ω, (M ω) ^ (2 * p) ∂P + eps⁻¹ ^ p * ∫ ω, (Q ω) ^ p ∂P := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hint_lhs : Integrable
        (fun ω ↦ ∑ r ∈ range L, (S r ω) ^ (2 * (p - j)) * (X r ω) ^ (2 * j)) P := by
      refine integrable_finsetSum (range L) fun r hr ↦ ?_
      have hrL : r < L := Finset.mem_range.1 hr
      obtain ⟨CS, hCS⟩ := hS_bdd r
      refine hInt_of_bdd ((((hS_meas r).mono (𝒢.le r)).pow _).mul
        (((hX_meas r hrL).mono (𝒢.le r)).pow _))
        ⟨(max 0 CS) ^ (2 * (p - j)) * (max 0 (B r)) ^ (2 * j), fun ω ↦ ?_⟩
      rw [abs_mul, abs_pow, abs_pow]
      exact mul_le_mul
        (pow_le_pow_left₀ (abs_nonneg _) ((hCS ω).trans (le_max_right _ _)) _)
        (pow_le_pow_left₀ (abs_nonneg _) ((hB_bound r hrL ω).trans (le_max_right _ _)) _)
        (pow_nonneg (abs_nonneg _) _) (pow_nonneg (le_max_left _ _) _)
    have hpt : ∀ ω, ∑ r ∈ range L, (S r ω) ^ (2 * (p - j)) * (X r ω) ^ (2 * j) ≤
        eps * (M ω) ^ (2 * p) + eps⁻¹ ^ p * (Q ω) ^ p := by
      intro ω
      have h1 : ∑ r ∈ range L, (S r ω) ^ (2 * (p - j)) * (X r ω) ^ (2 * j) ≤
          ((M ω) ^ 2) ^ (p - j) * (Q ω) ^ j := by
        calc ∑ r ∈ range L, (S r ω) ^ (2 * (p - j)) * (X r ω) ^ (2 * j)
            ≤ ∑ r ∈ range L, ((M ω) ^ 2) ^ (p - j) * ((X r ω) ^ 2) ^ j := by
              refine sum_le_sum fun r hr ↦ ?_
              have hrL : r ≤ L := (Finset.mem_range.1 hr).le
              rw [pow_mul, pow_mul, ← sq_abs (S r ω)]
              have hleM : |S r ω| ≤ M ω := by
                dsimp only [M]
                rw [Pi.partialSups_apply]
                exact le_partialSups_of_le (fun m ↦ |S m ω|) hrL
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hleM 2) _)
                (pow_nonneg (sq_nonneg _) _)
          _ = ((M ω) ^ 2) ^ (p - j) * ∑ r ∈ range L, ((X r ω) ^ 2) ^ j := by rw [← mul_sum]
          _ ≤ ((M ω) ^ 2) ^ (p - j) * (Q ω) ^ j :=
              mul_le_mul_of_nonneg_left
                (sum_pow_le_pow_sum (range L) (fun r _ ↦ sq_nonneg _) hj.1)
                (pow_nonneg (sq_nonneg _) _)
      have h2 := pow_sub_mul_pow_le_eps (sq_nonneg (M ω)) (hQ_nn ω) heps_pos heps_le hj.1 hj.2
      rw [← pow_mul (M ω) 2 p] at h2
      exact h1.trans h2
    have hint_rhs := (hM_int.const_mul eps).add (hQ_int.const_mul (eps⁻¹ ^ p))
    calc ∫ ω, (∑ r ∈ range L, (S r ω) ^ (2 * (p - j)) * (X r ω) ^ (2 * j)) ∂P
        ≤ ∫ ω, (eps * (M ω) ^ (2 * p) + eps⁻¹ ^ p * (Q ω) ^ p) ∂P :=
          integral_mono hint_lhs hint_rhs hpt
      _ = eps * ∫ ω, (M ω) ^ (2 * p) ∂P + eps⁻¹ ^ p * ∫ ω, (Q ω) ^ p ∂P := by
          rw [integral_add (hM_int.const_mul _) (hQ_int.const_mul _),
            integral_const_mul, integral_const_mul]
  have hsum_choose : ∑ j ∈ Finset.Icc 1 p, ((2 * p).choose (2 * j) : ℝ) ≤ (4 : ℝ) ^ p := by
    have hle_nat : ∑ j ∈ Finset.Icc 1 p, (2 * p).choose (2 * j) ≤
        ∑ k ∈ range (2 * p + 1), (2 * p).choose k := by
      have hinj : ∀ j ∈ Finset.Icc 1 p, 2 * j ∈ range (2 * p + 1) := fun j hj ↦
        Finset.mem_range.2 (by rw [Finset.mem_Icc] at hj; omega)
      have hmap : ∑ j ∈ Finset.Icc 1 p, (2 * p).choose (2 * j) =
          ∑ k ∈ (Finset.Icc 1 p).image (fun j ↦ 2 * j), (2 * p).choose k := by
        rw [sum_image (fun a _ b _ h ↦ by omega)]
      rw [hmap]
      exact sum_le_sum_of_subset (Finset.image_subset_iff.2 hinj)
    have hcast : (∑ j ∈ Finset.Icc 1 p, ((2 * p).choose (2 * j) : ℝ)) ≤
        ((∑ k ∈ range (2 * p + 1), (2 * p).choose k : ℕ) : ℝ) := by
      exact_mod_cast hle_nat
    rw [Nat.sum_range_choose] at hcast
    calc ∑ j ∈ Finset.Icc 1 p, ((2 * p).choose (2 * j) : ℝ)
        ≤ ((2 ^ (2 * p) : ℕ) : ℝ) := hcast
      _ = (4 : ℝ) ^ p := by push_cast; rw [pow_mul]; norm_num
  have hM_doob : ∫ ω, (M ω) ^ (2 * p) ∂P ≤ (4 : ℝ) ^ p * ∫ ω, (S L ω) ^ (2 * p) ∂P := by
    have hsub : Submartingale (fun m ω ↦ |S m ω|) 𝒢 P := by
      simpa [Real.norm_eq_abs] using hS_mart.norm
    have hmem : MemLp (fun ω ↦ |S L ω|) ((2 * p : ℕ) : ℝ≥0∞) P := by
      obtain ⟨C, hC⟩ := hS_bdd L
      exact hMemLp_of_bdd (continuous_abs.comp_stronglyMeasurable ((hS_meas L).mono (𝒢.le L)))
        ⟨C, fun ω ↦ by rw [abs_abs]; exact hC ω⟩
    have hdoob := integral_pow_partialSups_le hsub (fun m ω ↦ abs_nonneg (S m ω))
      (by omega : 2 ≤ 2 * p) L hmem
    have hfrac : (((2 * p : ℕ) : ℝ) / (((2 * p : ℕ) : ℝ) - 1)) ^ (2 * p) ≤ (4 : ℝ) ^ p := by
      have h2p : (2 : ℝ) ≤ ((2 * p : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * p)
      have hle2 : ((2 * p : ℕ) : ℝ) / (((2 * p : ℕ) : ℝ) - 1) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      calc (((2 * p : ℕ) : ℝ) / (((2 * p : ℕ) : ℝ) - 1)) ^ (2 * p)
          ≤ (2 : ℝ) ^ (2 * p) :=
            pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (by linarith)) hle2 _
        _ = (4 : ℝ) ^ p := by rw [pow_mul]; norm_num
    have habs_eq : (fun ω ↦ |S L ω| ^ (2 * p)) = fun ω ↦ (S L ω) ^ (2 * p) := by
      ext ω; rw [pow_mul, pow_mul, sq_abs]
    rw [habs_eq] at hdoob
    have hint_nn : 0 ≤ ∫ ω, (S L ω) ^ (2 * p) ∂P :=
      integral_nonneg fun ω ↦ by rw [pow_mul]; positivity
    exact hdoob.trans (mul_le_mul_of_nonneg_right hfrac hint_nn)
  have hRHS_nn : 0 ≤ eps * ∫ ω, (M ω) ^ (2 * p) ∂P + eps⁻¹ ^ p * ∫ ω, (Q ω) ^ p ∂P :=
    add_nonneg (mul_nonneg heps_pos.le (integral_nonneg fun ω ↦ pow_nonneg (hM_nn ω) _))
      (mul_nonneg (pow_nonneg (inv_nonneg.2 heps_pos.le) _)
        (integral_nonneg fun ω ↦ pow_nonneg (hQ_nn ω) _))
  have hcombined : ∫ ω, (S L ω) ^ (2 * p) ∂P ≤
      (4 : ℝ) ^ p * (eps * ((4 : ℝ) ^ p * ∫ ω, (S L ω) ^ (2 * p) ∂P) +
        eps⁻¹ ^ p * ∫ ω, (Q ω) ^ p ∂P) := by
    calc ∫ ω, (S L ω) ^ (2 * p) ∂P
        = ∑ j ∈ Finset.Icc 1 p, ((2 * p).choose (2 * j) : ℝ) *
            ∫ ω, (∑ r ∈ range L, (S r ω) ^ (2 * (p - j)) * (X r ω) ^ (2 * j)) ∂P := h_tele
      _ ≤ ∑ j ∈ Finset.Icc 1 p, ((2 * p).choose (2 * j) : ℝ) *
            (eps * ∫ ω, (M ω) ^ (2 * p) ∂P + eps⁻¹ ^ p * ∫ ω, (Q ω) ^ p ∂P) :=
          sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hj_bound j hj) (Nat.cast_nonneg _)
      _ = (∑ j ∈ Finset.Icc 1 p, ((2 * p).choose (2 * j) : ℝ)) *
            (eps * ∫ ω, (M ω) ^ (2 * p) ∂P + eps⁻¹ ^ p * ∫ ω, (Q ω) ^ p ∂P) := by rw [← sum_mul]
      _ ≤ (4 : ℝ) ^ p * (eps * ∫ ω, (M ω) ^ (2 * p) ∂P + eps⁻¹ ^ p * ∫ ω, (Q ω) ^ p ∂P) :=
          mul_le_mul_of_nonneg_right hsum_choose hRHS_nn
      _ ≤ (4 : ℝ) ^ p * (eps * ((4 : ℝ) ^ p * ∫ ω, (S L ω) ^ (2 * p) ∂P) +
            eps⁻¹ ^ p * ∫ ω, (Q ω) ^ p ∂P) := by gcongr
  have hhalf : (4 : ℝ) ^ p * (eps * (4 : ℝ) ^ p) = 1 / 2 := by
    have h16 : (4 : ℝ) ^ p * (4 : ℝ) ^ p = (16 : ℝ) ^ p := by
      rw [← mul_pow]; norm_num
    have hpos16 : (16 : ℝ) ^ p ≠ 0 := by positivity
    unfold eps
    calc (4 : ℝ) ^ p * ((2 * (16 : ℝ) ^ p)⁻¹ * (4 : ℝ) ^ p)
        = (2 * (16 : ℝ) ^ p)⁻¹ * ((4 : ℝ) ^ p * (4 : ℝ) ^ p) := by ring
      _ = (2 * (16 : ℝ) ^ p)⁻¹ * (16 : ℝ) ^ p := by rw [h16]
      _ = 1 / 2 := by field_simp [hpos16]
  have hinv_eq : eps⁻¹ = 2 * (16 : ℝ) ^ p := inv_inv _
  have hSL : (fun ω ↦ (S L ω) ^ (2 * p)) = fun ω ↦ (∑ r ∈ range L, X r ω * ε r ω) ^ (2 * p) := by
    ext ω; simp [S]
  rw [← hSL]
  unfold rademacherBdgConst
  rw [hinv_eq] at hcombined
  have hrew : (4 : ℝ) ^ p * (eps * ((4 : ℝ) ^ p * ∫ ω, (S L ω) ^ (2 * p) ∂P) +
      (2 * (16 : ℝ) ^ p) ^ p * ∫ ω, (Q ω) ^ p ∂P) =
      (1 / 2) * ∫ ω, (S L ω) ^ (2 * p) ∂P +
        (4 : ℝ) ^ p * (2 * (16 : ℝ) ^ p) ^ p * ∫ ω, (Q ω) ^ p ∂P := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_assoc ((4 : ℝ) ^ p) eps ((4 : ℝ) ^ p), hhalf]
    ring
  rw [hrew] at hcombined
  linarith

end DoobAndBDG

/-! ### Section 2: Discrete Weakly-Singular Volterra–Gronwall Inequality -/

section VolterraGronwall

/-- Discrete right-endpoint Riemann sum bound for `u ^ (-α)` with `0 < α < 1`. -/
theorem sum_step_rpow_neg_le {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) (k : ℕ) :
    ∑ r ∈ Finset.Icc 1 k, δ * ((r : ℝ) * δ) ^ (-α) ≤
      ((k : ℝ) * δ) ^ (1 - α) / (1 - α) := by
  have h1m : 0 < 1 - α := sub_pos.2 hα1
  have hterm : ∀ r ∈ Finset.Icc 1 k,
      δ * ((r : ℝ) * δ) ^ (-α) ≤
        ∫ u in (((r - 1 : ℕ) : ℝ) * δ)..((r : ℝ) * δ), u ^ (-α) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
    have ha_le_b : ((r - 1 : ℕ) : ℝ) * δ ≤ (r : ℝ) * δ := by
      have : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
      nlinarith
    have hdiff : (r : ℝ) * δ - ((r - 1 : ℕ) : ℝ) * δ = δ := by
      have : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
      rw [this]; ring
    have hconst : δ * ((r : ℝ) * δ) ^ (-α) =
        ∫ _u in (((r - 1 : ℕ) : ℝ) * δ)..((r : ℝ) * δ), ((r : ℝ) * δ) ^ (-α) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hdiff]
    rw [hconst]
    have hint : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume
        (((r - 1 : ℕ) : ℝ) * δ) ((r : ℝ) * δ) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    rw [intervalIntegral.integral_of_le ha_le_b, intervalIntegral.integral_of_le ha_le_b]
    refine setIntegral_mono_on continuous_const.integrableOn_Ioc
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha_le_b).1 hint)
      measurableSet_Ioc fun u hu ↦ ?_
    have hnn : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * δ := by positivity
    have hu_pos : 0 < u := lt_of_le_of_lt hnn hu.1
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hu_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hu_pos α)
      (Real.rpow_le_rpow hu_pos.le hu.2 hα0.le)
  have hsum_int : ∀ m : ℕ,
      ∑ r ∈ Finset.Icc 1 m, ∫ u in (((r - 1 : ℕ) : ℝ) * δ)..((r : ℝ) * δ), u ^ (-α) =
        ∫ u in (0 : ℝ)..((m : ℝ) * δ), u ^ (-α) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc, Finset.sum_insert hnotmem, ih, add_comm]
      have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume (0 : ℝ) ((m : ℝ) * δ) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h2 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume
          ((m : ℝ) * δ) (((m + 1 : ℕ) : ℝ) * δ) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      simpa [Nat.add_sub_cancel] using intervalIntegral.integral_add_adjacent_intervals h1 h2
  calc ∑ r ∈ Finset.Icc 1 k, δ * ((r : ℝ) * δ) ^ (-α)
      ≤ ∑ r ∈ Finset.Icc 1 k, ∫ u in (((r - 1 : ℕ) : ℝ) * δ)..((r : ℝ) * δ), u ^ (-α) :=
        sum_le_sum hterm
    _ = ∫ u in (0 : ℝ)..((k : ℝ) * δ), u ^ (-α) := hsum_int k
    _ = ((k : ℝ) * δ) ^ (1 - α) / (1 - α) := by
        rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
        have : -α + 1 = 1 - α := by ring
        rw [this]

/-- Exponentially damped discrete weakly-singular Riemann sum bound:
`∑_{r=1}^k (δ / √(r δ)) exp (-α r δ) ≤ √(π / α)` for all `δ > 0, α > 0, k : ℕ`. -/
theorem sum_step_inv_sqrt_mul_exp_le {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) (k : ℕ) :
    ∑ r ∈ Finset.Icc 1 k, (δ / √((r : ℝ) * δ)) * Real.exp (-α * ((r : ℝ) * δ)) ≤
      √(Real.pi / α) := by
  let f : ℝ → ℝ := fun u ↦ u ^ (-(1 : ℝ) / 2) * Real.exp (-α * u)
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦ by
    have hpow : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 : ℝ) / 2)) volume a b :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hexp : Continuous (fun u : ℝ ↦ Real.exp (-α * u)) := by fun_prop
    exact hpow.mul_continuousOn hexp.continuousOn
  have hterm : ∀ r ∈ Finset.Icc 1 k,
      (δ / √((r : ℝ) * δ)) * Real.exp (-α * ((r : ℝ) * δ)) ≤
        ∫ u in (((r - 1 : ℕ) : ℝ) * δ)..((r : ℝ) * δ), f u := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
    have hr_pos : (0 : ℝ) < (r : ℝ) * δ := by positivity
    have ha_le_b : ((r - 1 : ℕ) : ℝ) * δ ≤ (r : ℝ) * δ := by
      have : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
      nlinarith
    have hdiff : (r : ℝ) * δ - ((r - 1 : ℕ) : ℝ) * δ = δ := by
      have : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
      rw [this]; ring
    have hconst : (δ / √((r : ℝ) * δ)) * Real.exp (-α * ((r : ℝ) * δ)) =
        ∫ _u in (((r - 1 : ℕ) : ℝ) * δ)..((r : ℝ) * δ), f ((r : ℝ) * δ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hdiff]
      simp only [f, show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hr_pos.le,
        ← Real.sqrt_eq_rpow]
      ring
    rw [hconst, intervalIntegral.integral_of_le ha_le_b, intervalIntegral.integral_of_le ha_le_b]
    refine setIntegral_mono_on continuous_const.integrableOn_Ioc
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha_le_b).1 (hf_int _ _))
      measurableSet_Ioc fun u hu ↦ ?_
    have hnn : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * δ := by positivity
    have hu_pos : 0 < u := lt_of_le_of_lt hnn hu.1
    have h1 : ((r : ℝ) * δ) ^ (-(1 : ℝ) / 2) ≤ u ^ (-(1 : ℝ) / 2) := by
      rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hr_pos.le, Real.rpow_neg hu_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hu_pos _)
        (Real.rpow_le_rpow hu_pos.le hu.2 (by norm_num))
    have h2 : Real.exp (-α * ((r : ℝ) * δ)) ≤ Real.exp (-α * u) :=
      Real.exp_le_exp.2 (by nlinarith [hu.2])
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (Real.rpow_nonneg hu_pos.le _)
  have hsum_int : ∀ m : ℕ,
      ∑ r ∈ Finset.Icc 1 m, ∫ u in (((r - 1 : ℕ) : ℝ) * δ)..((r : ℝ) * δ), f u =
        ∫ u in (0 : ℝ)..((m : ℝ) * δ), f u := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc, Finset.sum_insert hnotmem, ih, add_comm]
      simpa [Nat.add_sub_cancel] using
        intervalIntegral.integral_add_adjacent_intervals (hf_int 0 ((m : ℝ) * δ))
          (hf_int ((m : ℝ) * δ) (((m + 1 : ℕ) : ℝ) * δ))
  -- Evaluate `∫_0^T f(u) du` by change of variables `u = v^2`
  let T : ℝ := (k : ℝ) * δ
  have hT : 0 ≤ T := by positivity
  have hsub : ∫ u in (0 : ℝ)..T, f u = 2 * ∫ v in (0 : ℝ)..√T, Real.exp (-α * v ^ 2) := by
    rcases eq_or_lt_of_le hT with hT0 | hTpos
    · simp [← hT0]
    have hsq_pos : 0 < √T := Real.sqrt_pos.2 hTpos
    have hlim : ∀ ε > 0, ε < √T →
        ∫ u in (ε ^ 2)..T, f u = 2 * ∫ v in ε..√T, Real.exp (-α * v ^ 2) := by
      intro ε hε hεT
      have hcomp := intervalIntegral.integral_comp_mul_deriv'
        (f := fun v : ℝ ↦ v ^ 2) (f' := fun v : ℝ ↦ 2 * v) (g := f)
        (a := ε) (b := √T)
        (fun v _ ↦ by simpa using (hasDerivAt_pow 2 v))
        (by fun_prop : Continuous fun v : ℝ ↦ 2 * v).continuousOn
        (by
          refine ContinuousOn.mul ?_
            (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-α * u)).continuousOn
          refine ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl ?_
          rw [Set.mem_image] at hu
          obtain ⟨v, hv, rfl⟩ := hu
          rw [Set.uIcc_of_le hεT.le] at hv
          exact ne_of_gt (sq_pos_of_pos (lt_of_lt_of_le hε hv.1)))
      rw [Real.sq_sqrt hT] at hcomp
      rw [← hcomp, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le hεT.le] at hv
      have hv_pos : 0 < v := lt_of_lt_of_le hε hv.1
      simp only [Function.comp_apply, f, show -(1 : ℝ) / 2 = -(1 / 2) by ring,
        Real.rpow_neg (sq_nonneg v), ← Real.sqrt_eq_rpow, Real.sqrt_sq hv_pos.le]
      field_simp [hv_pos.ne']
    -- Pass `ε → 0⁺` using continuity of `a ↦ ∫_a^b`
    have ht1 : Tendsto (fun ε : ℝ ↦ ∫ u in (ε ^ 2)..T, f u) (𝓝[>] 0)
        (𝓝 (∫ u in (0 : ℝ)..T, f u)) := by
      have hcont := intervalIntegral.continuous_primitive (a := T) (f := f)
        (fun a b ↦ hf_int a b)
      have hneg : ∀ a : ℝ, ∫ u in a..T, f u = -(∫ u in T..a, f u) := fun a ↦
        intervalIntegral.integral_symm T a
      simp_rw [hneg]
      have hsq0 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
        have h := (continuous_pow 2).continuousAt (x := (0 : ℝ))
        simpa using h.tendsto.mono_left nhdsWithin_le_nhds
      exact (hcont.neg.tendsto 0).comp hsq0
    have ht2 : Tendsto (fun ε : ℝ ↦ 2 * ∫ v in ε..√T, Real.exp (-α * v ^ 2)) (𝓝[>] 0)
        (𝓝 (2 * ∫ v in (0 : ℝ)..√T, Real.exp (-α * v ^ 2))) := by
      have hcont := intervalIntegral.continuous_primitive (μ := volume) (a := √T)
        (f := fun v : ℝ ↦ Real.exp (-α * v ^ 2))
        (fun a b ↦ (by fun_prop : Continuous fun v : ℝ ↦ Real.exp (-α * v ^ 2)).intervalIntegrable
          a b)
      have hneg : ∀ a : ℝ, ∫ v in a..√T, Real.exp (-α * v ^ 2) =
          -(∫ v in √T..a, Real.exp (-α * v ^ 2)) := fun a ↦ intervalIntegral.integral_symm _ _
      simp_rw [hneg]
      exact ((hcont.neg.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul 2
    have hev : (fun ε : ℝ ↦ ∫ u in (ε ^ 2)..T, f u) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦ 2 * ∫ v in ε..√T, Real.exp (-α * v ^ 2) := by
      filter_upwards [Ioo_mem_nhdsGT hsq_pos] with ε hε
      exact hlim ε hε.1 hε.2
    exact tendsto_nhds_unique (ht1.congr' hev) ht2
  have hgauss : 2 * ∫ v in (0 : ℝ)..√T, Real.exp (-α * v ^ 2) ≤ √(Real.pi / α) := by
    have hsq_nn : 0 ≤ √T := Real.sqrt_nonneg T
    have heven : ∫ v in (-√T)..(0 : ℝ), Real.exp (-α * v ^ 2) =
        ∫ v in (0 : ℝ)..√T, Real.exp (-α * v ^ 2) := by
      have h := intervalIntegral.integral_comp_neg (f := fun v : ℝ ↦ Real.exp (-α * v ^ 2))
        (a := -√T) (b := 0)
      simpa only [neg_zero, neg_neg, neg_sq] using h
    have hjoin : 2 * ∫ v in (0 : ℝ)..√T, Real.exp (-α * v ^ 2) =
        ∫ v in Set.Ioc (-√T) (√T), Real.exp (-α * v ^ 2) := by
      have hcont_g : Continuous (fun v : ℝ ↦ Real.exp (-α * v ^ 2)) := by fun_prop
      have h1 : IntervalIntegrable (fun v : ℝ ↦ Real.exp (-α * v ^ 2)) volume (-√T) 0 :=
        hcont_g.intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun v : ℝ ↦ Real.exp (-α * v ^ 2)) volume 0 (√T) :=
        hcont_g.intervalIntegrable _ _
      rw [← intervalIntegral.integral_of_le (by linarith),
        ← intervalIntegral.integral_add_adjacent_intervals h1 h2, heven]
      ring
    rw [hjoin, ← integral_gaussian α]
    exact setIntegral_le_integral (integrable_exp_neg_mul_sq hα)
      (.of_forall fun _ ↦ (Real.exp_pos _).le)
  calc ∑ r ∈ Finset.Icc 1 k, (δ / √((r : ℝ) * δ)) * Real.exp (-α * ((r : ℝ) * δ))
      ≤ ∑ r ∈ Finset.Icc 1 k, ∫ u in (((r - 1 : ℕ) : ℝ) * δ)..((r : ℝ) * δ), f u :=
        sum_le_sum hterm
    _ = ∫ u in (0 : ℝ)..T, f u := hsum_int k
    _ = 2 * ∫ v in (0 : ℝ)..√T, Real.exp (-α * v ^ 2) := hsub
    _ ≤ √(Real.pi / α) := hgauss

/-- **Discrete weakly-singular Volterra–Gronwall inequality**: if a nonnegative sequence `m`
satisfies `m k ≤ A + B ∑_{j < k} (δ / √((k - j) δ)) m j` for all `k ≤ N`, then
`m k ≤ 2 A exp(4 π B² k δ)` for all `k ≤ N`. -/
theorem discrete_volterra_gronwall {m : ℕ → ℝ} {A B δ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 < δ) {N : ℕ}
    (hm : ∀ k ≤ N, 0 ≤ m k ∧
      m k ≤ A + B * ∑ j ∈ range k, (δ / √(((k - j : ℕ) : ℝ) * δ)) * m j) :
    ∀ k ≤ N, m k ≤ 2 * A * Real.exp (4 * Real.pi * B ^ 2 * ((k : ℝ) * δ)) := by
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · intro k hk
    have h1 := (hm k hk).2
    simp only [zero_mul, add_zero, sq, mul_zero, Real.exp_zero, mul_one] at h1 ⊢
    linarith
  let α : ℝ := 4 * Real.pi * B ^ 2
  have hα : 0 < α := by unfold α; positivity
  let w : ℕ → ℝ := fun j ↦ Real.exp (-α * ((j : ℝ) * δ)) * m j
  let M : ℝ := (range (N + 1)).sup' nonempty_range_add_one w
  have hw_le_M : ∀ j ≤ N, w j ≤ M := fun j hj ↦
    Finset.le_sup' w (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  have hM_nn : 0 ≤ M :=
    (mul_nonneg (Real.exp_pos _).le (hm 0 (Nat.zero_le N)).1).trans (hw_le_M 0 (Nat.zero_le N))
  have hB_half : B * √(Real.pi / α) = 1 / 2 := by
    have hdiv : Real.pi / α = (1 / (2 * B)) ^ 2 := by
      unfold α; field_simp [Real.pi_ne_zero, hBpos.ne']; ring
    rw [hdiv, Real.sqrt_sq (by positivity)]
    field_simp [hBpos.ne']
  have hstep : ∀ k ≤ N, w k ≤ A + (1 / 2) * M := by
    intro k hk
    have hk_le := (hm k hk).2
    have hkd_nn : 0 ≤ (k : ℝ) * δ := by positivity
    have hexp_le1 : Real.exp (-α * ((k : ℝ) * δ)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith)
    have hmul : w k ≤ Real.exp (-α * ((k : ℝ) * δ)) * A +
        B * ∑ j ∈ range k,
          (δ / √(((k - j : ℕ) : ℝ) * δ)) *
            (Real.exp (-α * (((k - j : ℕ) : ℝ) * δ)) * w j) := by
      have h1 := mul_le_mul_of_nonneg_left hk_le (Real.exp_pos (-α * ((k : ℝ) * δ))).le
      refine h1.trans_eq ?_
      rw [mul_add]
      congr 1
      rw [← mul_assoc, mul_comm (Real.exp (-α * ((k : ℝ) * δ))) B, mul_assoc, mul_sum]
      congr 1
      refine sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := (Finset.mem_range.1 hj).le
      have hsub_cast : ((k - j : ℕ) : ℝ) + (j : ℝ) = (k : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hjk
      have hexp_split : Real.exp (-α * ((k : ℝ) * δ)) =
          Real.exp (-α * (((k - j : ℕ) : ℝ) * δ)) * Real.exp (-α * ((j : ℝ) * δ)) := by
        rw [← Real.exp_add]
        congr 1
        rw [← hsub_cast]
        ring
      simp only [w]
      rw [hexp_split]
      ring
    have hsum_le : ∑ j ∈ range k,
        (δ / √(((k - j : ℕ) : ℝ) * δ)) *
          (Real.exp (-α * (((k - j : ℕ) : ℝ) * δ)) * w j) ≤
        M * ∑ r ∈ Finset.Icc 1 k, (δ / √((r : ℝ) * δ)) * Real.exp (-α * ((r : ℝ) * δ)) := by
      have hle1 : ∑ j ∈ range k,
          (δ / √(((k - j : ℕ) : ℝ) * δ)) *
            (Real.exp (-α * (((k - j : ℕ) : ℝ) * δ)) * w j) ≤
          ∑ j ∈ range k,
            (δ / √(((k - j : ℕ) : ℝ) * δ)) *
              (Real.exp (-α * (((k - j : ℕ) : ℝ) * δ)) * M) := by
        refine sum_le_sum fun j hj ↦ ?_
        have hjN : j ≤ N := (Finset.mem_range.1 hj).le.trans hk
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hw_le_M j hjN) (Real.exp_pos _).le) (by positivity)
      refine hle1.trans_eq ?_
      rw [mul_sum]
      refine Finset.sum_bij (fun j _ ↦ k - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_range] at hj₁ hj₂; omega
      · intro r hr
        rw [Finset.mem_Icc] at hr
        exact ⟨k - r, Finset.mem_range.2 (by omega), by omega⟩
      · intro j _; ring
    have hsum_bd := (hsum_le.trans (mul_le_mul_of_nonneg_left
      (sum_step_inv_sqrt_mul_exp_le hδ hα k) hM_nn))
    have hBsum : B * (M * √(Real.pi / α)) = (1 / 2) * M := by
      calc B * (M * √(Real.pi / α)) = (B * √(Real.pi / α)) * M := by ring
        _ = (1 / 2) * M := by rw [hB_half]
    calc w k ≤ Real.exp (-α * ((k : ℝ) * δ)) * A +
          B * ∑ j ∈ range k,
            (δ / √(((k - j : ℕ) : ℝ) * δ)) *
              (Real.exp (-α * (((k - j : ℕ) : ℝ) * δ)) * w j) := hmul
      _ ≤ 1 * A + B * (M * √(Real.pi / α)) := by
          gcongr
      _ = A + (1 / 2) * M := by rw [one_mul, hBsum]
  have hM_le : M ≤ 2 * A := by
    have h1 : M ≤ A + (1 / 2) * M := by
      dsimp only [M]
      rw [Finset.sup'_le_iff]
      intro k hk
      exact hstep k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    linarith
  intro k hk
  have hwk : Real.exp (-α * ((k : ℝ) * δ)) * m k ≤ 2 * A := (hw_le_M k hk).trans hM_le
  have h2 := mul_le_mul_of_nonneg_left hwk (Real.exp_pos (α * ((k : ℝ) * δ))).le
  rw [← mul_assoc, ← Real.exp_add, show α * ((k : ℝ) * δ) + -α * ((k : ℝ) * δ) = 0 by ring,
    Real.exp_zero, one_mul, mul_comm (Real.exp _)] at h2
  exact h2

end VolterraGronwall

end ProbabilityTheory.Shiga
