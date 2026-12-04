module

public import PaperLib.Probability.RandomWalk.SpitzerSurvival.DiscreteConvolution

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Central
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Symmetric Strict Survival Asymptotics and Rademacher Witness

Sharp asymptotic `√(π * n) * strictSurvivalProb P X n → exp (-1/2 * ∑_{j ≥ 1} P(S_j = 0) / j)`
for symmetric i.i.d. real-valued random walks with positive variance and finite third absolute
moment, proved from Spitzer's generating function identity (`Recursion`), discrete convolution
exponentials (`DiscreteConvolution`), central binomial coefficient asymptotics from Stirling's
formula, and dominated convergence for series, together with an active `[Nontrivial]` Rademacher
witness.

## Main declarations

- `ProbabilityTheory.tendsto_sqrt_pi_mul_strictSurvivalProb`: sharp symmetric strict survival
  asymptotic `√(π * n) * strictSurvivalProb P X n → exp (-(1/2) * ∑' j, P(S_{j+1} = 0)/(j+1))`.
- `ProbabilityTheory.exists_spitzerSurvival_rademacher_witness`: active `[Nontrivial]` Rademacher
  product-space witness satisfying all hypotheses simultaneously and distinguishing weak vs strict
  survival at horizon `2`.
-/

@[expose] public section

open Filter Finset MeasureTheory PaperLib.Probability Real
open scoped ENNReal MeasureTheory Topology

namespace ProbabilityTheory

/-! ### 1. Central binomial generating function and Stirling bounds -/

section SymmetricStrictSurvival

private noncomputable def centralBinomProb (n : ℕ) : ℝ :=
  (Nat.centralBinom n : ℝ) / (4 : ℝ) ^ n

private lemma centralBinomProb_zero : centralBinomProb 0 = 1 := by
  simp [centralBinomProb]

private lemma centralBinomProb_nonneg (n : ℕ) : 0 ≤ centralBinomProb n := by
  dsimp [centralBinomProb]; positivity

private lemma centralBinomProb_le_one (n : ℕ) : centralBinomProb n ≤ 1 := by
  dsimp [centralBinomProb]
  rw [div_le_one (by positivity)]
  exact_mod_cast Nat.centralBinom_le_four_pow n

private lemma centralBinomProb_succ (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * centralBinomProb (n + 1) =
      ((2 * (n : ℝ) + 1) / 2) * centralBinomProb n := by
  dsimp [centralBinomProb]
  have hnat : ((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  rw [pow_succ']
  have h4 : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h4]
  linarith

private lemma tsum_centralBinomProb_mul_pow {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    ∑' n : ℕ, centralBinomProb n * s ^ n = Real.exp (-(1 / 2 : ℝ) * Real.log (1 - s)) := by
  have hs_abs : |s| < 1 := abs_lt.mpr hs
  let r : ℝ := (|s| + 1) / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  have hs_mem : s ∈ Set.Ioo (-r) r := by rw [Set.mem_Ioo, ← abs_lt]; dsimp [r]; linarith
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩
  let V (z : ℝ) : ℝ := ∑' n : ℕ, centralBinomProb n * z ^ n
  let V' (z : ℝ) : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * centralBinomProb (n + 1) * z ^ n
  have hsum_nat := summable_nat_succ_mul_pow hr_pos.le hr_lt1
  have hu_sum : Summable (fun n : ℕ ↦ (n : ℝ) * r ^ (n - 1)) := by
    rw [← summable_nat_add_iff 1]; simpa using hsum_nat
  have hV_deriv : ∀ z ∈ Set.Ioo (-r) r, HasDerivAt V (V' z) z := fun z hz ↦ by
    have hbd : ∀ (n : ℕ) y, y ∈ Set.Ioo (-r) r →
        ‖centralBinomProb n * ((n : ℝ) * y ^ (n - 1))‖ ≤ (n : ℝ) * r ^ (n - 1) := fun n y hy ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (centralBinomProb_nonneg n),
        abs_of_nonneg (Nat.cast_nonneg n), abs_pow]
      have hyr : |y| ≤ r := (abs_lt.mpr hy).le
      calc centralBinomProb n * ((n : ℝ) * |y| ^ (n - 1))
          ≤ 1 * ((n : ℝ) * r ^ (n - 1)) := by gcongr; exact centralBinomProb_le_one n
        _ = (n : ℝ) * r ^ (n - 1) := one_mul _
    have htsum := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo
      (convex_Ioo (-r) r).isPreconnected
      (fun n y _ ↦ (hasDerivAt_pow n y).const_mul (centralBinomProb n)) hbd h0_mem
      (summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        have hn0 : n ≠ 0 := by simpa using hn
        simp [zero_pow hn0]) hz
    convert htsum using 1
    rw [(Summable.of_norm_bounded hu_sum fun n ↦ hbd n z hz).tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, V', Nat.add_sub_cancel]
    exact tsum_congr fun n ↦ by ring
  have hode : ∀ z ∈ Set.Ioo (-r) r, (1 - z) * V' z = (1 / 2 : ℝ) * V z := fun z hz ↦ by
    have hzr : |z| < 1 := (abs_lt.mpr hz).trans hr_lt1
    have hV'_sum :
        Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * centralBinomProb (n + 1) * z ^ n) := by
      refine Summable.of_norm_bounded hsum_nat fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (centralBinomProb_nonneg _), abs_pow]
      have hyr : |z| ≤ r := (abs_lt.mpr hz).le
      calc ((n + 1 : ℕ) : ℝ) * centralBinomProb (n + 1) * |z| ^ n
          ≤ ((n + 1 : ℕ) : ℝ) * 1 * r ^ n := by gcongr; exact centralBinomProb_le_one _
        _ = ((n + 1 : ℕ) : ℝ) * r ^ n := by ring
    have hV_sum : Summable (fun n : ℕ ↦ centralBinomProb n * z ^ n) := by
      refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg z) hzr) fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (centralBinomProb_nonneg n), abs_pow]
      calc centralBinomProb n * |z| ^ n ≤ 1 * |z| ^ n := by gcongr; exact centralBinomProb_le_one n
        _ = |z| ^ n := one_mul _
    have hnV_sum : Summable (fun n : ℕ ↦ (n : ℝ) * centralBinomProb n * z ^ n) := by
      rw [← summable_nat_add_iff 1]
      exact (hV'_sum.mul_left z).congr fun n ↦ by ring
    have hshift : z * V' z = ∑' n : ℕ, (n : ℝ) * centralBinomProb n * z ^ n := by
      rw [hnV_sum.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, zero_add, V', ← tsum_mul_left]
      exact tsum_congr fun n ↦ by ring
    have hterm : V' z = ∑' n : ℕ, (n : ℝ) * centralBinomProb n * z ^ n +
        (1 / 2 : ℝ) * V z := by
      rw [← tsum_mul_left, ← hnV_sum.tsum_add (hV_sum.mul_left (1 / 2 : ℝ))]
      refine tsum_congr fun n ↦ ?_
      rw [centralBinomProb_succ]; ring
    linarith
  let F (z : ℝ) : ℝ := Real.exp ((1 / 2 : ℝ) * Real.log (1 - z)) * V z
  have hF_deriv : ∀ z ∈ Set.Ioo (-r) r, HasDerivAt F 0 z := fun z hz ↦ by
    have h1z_pos : 0 < 1 - z := by linarith [hz.2]
    have hlog_d : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * Real.log (1 - y))
        (-(1 / 2 : ℝ) / (1 - z)) z := by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) z := by
        simpa only [zero_sub] using (hasDerivAt_id' z).const_sub (1 : ℝ)
      convert (h1.log h1z_pos.ne').const_mul (1 / 2 : ℝ) using 1; ring
    have hmul := (hlog_d.exp).mul (hV_deriv z hz)
    have hzero : Real.exp ((1 / 2 : ℝ) * Real.log (1 - z)) * (-(1 / 2 : ℝ) / (1 - z)) * V z +
        Real.exp ((1 / 2 : ℝ) * Real.log (1 - z)) * V' z = 0 := by
      have hode_z := hode z hz
      have hcancel : (-(1 / 2 : ℝ) / (1 - z)) * V z + V' z = 0 := by
        field_simp [h1z_pos.ne']; linarith
      calc Real.exp ((1 / 2 : ℝ) * Real.log (1 - z)) * (-(1 / 2 : ℝ) / (1 - z)) * V z +
              Real.exp ((1 / 2 : ℝ) * Real.log (1 - z)) * V' z
          = Real.exp ((1 / 2 : ℝ) * Real.log (1 - z)) *
              ((-(1 / 2 : ℝ) / (1 - z)) * V z + V' z) := by ring
        _ = 0 := by rw [hcancel, mul_zero]
    exact hmul.congr_deriv hzero
  have hF_const : F s = F 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-r) r).isPreconnected
      (fun z hz ↦ (hF_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hF_deriv z hz).deriv) hs_mem h0_mem
  have hF0 : F 0 = 1 := by
    have hV0 : V 0 = 1 := by
      dsimp only [V]
      rw [tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn]), pow_zero, mul_one,
        centralBinomProb_zero]
    simp [F, hV0]
  have hFs : Real.exp ((1 / 2 : ℝ) * Real.log (1 - s)) * V s = 1 := hF_const.trans hF0
  calc V s = Real.exp (-(1 / 2 : ℝ) * Real.log (1 - s)) *
        (Real.exp ((1 / 2 : ℝ) * Real.log (1 - s)) * V s) := by
          rw [← mul_assoc, ← Real.exp_add, show -(1 / 2 : ℝ) * Real.log (1 - s) +
            1 / 2 * Real.log (1 - s) = 0 by ring, Real.exp_zero, one_mul]
    _ = Real.exp (-(1 / 2 : ℝ) * Real.log (1 - s)) := by rw [hFs, mul_one]

private lemma power_series_coeff_unique {c : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ n : ℕ, |c n| ≤ M)
    (hzero : ∀ z : ℝ, z ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ) → ∑' n : ℕ, c n * z ^ n = 0) :
    ∀ n : ℕ, c n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_contra hne
    have habs_pos : 0 < |c n| := abs_pos.mpr hne
    have hbound : ∀ z : ℝ, z ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ) → |c n| ≤ 2 * M * z := fun z hz ↦ by
      have hz_pos : 0 < z := hz.1
      have hz_lt1 : z < 1 := by linarith [hz.2]
      have hsum : Summable (fun k : ℕ ↦ c k * z ^ k) := by
        refine Summable.of_norm_bounded
          ((summable_geometric_of_lt_one hz_pos.le hz_lt1).mul_left M) fun k ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz_pos]
        exact mul_le_mul_of_nonneg_right (hc k) (pow_nonneg hz_pos.le k)
      have hsplit := hsum.sum_add_tsum_nat_add (n + 1)
      rw [hzero z hz] at hsplit
      have hhead : ∑ k ∈ Finset.range (n + 1), c k * z ^ k = c n * z ^ n := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
          rw [ih k (Finset.mem_range.mp hk), zero_mul], zero_add]
      rw [hhead] at hsplit
      have hcn_eq : c n * z ^ n = -∑' k : ℕ, c (k + (n + 1)) * z ^ (k + (n + 1)) := by linarith
      have htail_sum : Summable (fun k : ℕ ↦ c (k + (n + 1)) * z ^ (k + (n + 1))) :=
        (summable_nat_add_iff (n + 1)).mpr hsum
      have htail_norm : Summable (fun k : ℕ ↦ M * z ^ (n + 1) * z ^ k) :=
        (summable_geometric_of_lt_one hz_pos.le hz_lt1).mul_left (M * z ^ (n + 1))
      have htail_le : |∑' k : ℕ, c (k + (n + 1)) * z ^ (k + (n + 1))| ≤
          M * z ^ (n + 1) / (1 - z) := by
        have h1 : ‖∑' k : ℕ, c (k + (n + 1)) * z ^ (k + (n + 1))‖ ≤
            ∑' k : ℕ, ‖c (k + (n + 1)) * z ^ (k + (n + 1))‖ :=
          norm_tsum_le_tsum_norm htail_sum.norm
        have h2 : ∑' k : ℕ, ‖c (k + (n + 1)) * z ^ (k + (n + 1))‖ ≤
            ∑' k : ℕ, M * z ^ (n + 1) * z ^ k := by
          refine htail_sum.norm.tsum_le_tsum (fun k ↦ ?_) htail_norm
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz_pos, pow_add]
          calc |c (k + (n + 1))| * (z ^ k * z ^ (n + 1))
              ≤ M * (z ^ k * z ^ (n + 1)) := by gcongr; exact hc _
            _ = M * z ^ (n + 1) * z ^ k := by ring
        rw [tsum_mul_left, tsum_geometric_of_lt_one hz_pos.le hz_lt1, ← div_eq_mul_inv] at h2
        simpa [Real.norm_eq_abs] using h1.trans h2
      have hzn : |c n| * z ^ n ≤ M * z ^ (n + 1) / (1 - z) := by
        have := congrArg abs hcn_eq
        rw [abs_mul, abs_pow, abs_of_pos hz_pos, abs_neg] at this
        linarith
      have h1z : (1 / 2 : ℝ) ≤ 1 - z := by linarith [hz.2]
      have hdiv_le : M * z ^ (n + 1) / (1 - z) ≤ 2 * M * z * z ^ n := by
        rw [div_le_iff₀ (by linarith : 0 < 1 - z), pow_succ]
        have hnn : 0 ≤ M * z * z ^ n :=
          mul_nonneg (mul_nonneg hM hz_pos.le) (pow_nonneg hz_pos.le n)
        nlinarith
      exact le_of_mul_le_mul_right (hzn.trans hdiv_le) (pow_pos hz_pos n)
    let z0 : ℝ := min (1 / 4 : ℝ) (|c n| / (4 * (M + 1)))
    have hz0_mem : z0 ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ) :=
      ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
    have hle := hbound z0 hz0_mem
    have hz0_le : z0 ≤ |c n| / (4 * (M + 1)) := min_le_right _ _
    have h2Mz : 2 * M * z0 ≤ |c n| / 2 := by
      calc 2 * M * z0 ≤ 2 * M * (|c n| / (4 * (M + 1))) := by gcongr
        _ = (M / (M + 1)) * (|c n| / 2) := by
            field_simp [show (M + 1 : ℝ) ≠ 0 by linarith]; ring
        _ ≤ 1 * (|c n| / 2) := by
            gcongr; exact (div_le_one (by linarith)).mpr (by linarith)
        _ = |c n| / 2 := one_mul _
    linarith

private lemma centralBinomProb_eq_stirling {n : ℕ} (hn : n ≠ 0) :
    √(π * (n : ℝ)) * centralBinomProb n =
      √π * Stirling.stirlingSeq (2 * n) / (Stirling.stirlingSeq n) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hcb : (Nat.centralBinom n : ℝ) = ((2 * n).factorial : ℝ) / ((n.factorial : ℝ) ^ 2) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at hnat
    have hreal : (Nat.centralBinom n : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ) =
        ((2 * n).factorial : ℝ) := by
      simpa only [Nat.centralBinom, Nat.cast_mul] using congrArg (Nat.cast (R := ℝ)) hnat
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hfac_ne]; linarith
  dsimp only [centralBinomProb, Stirling.stirlingSeq]
  rw [hcb, Nat.cast_mul, Nat.cast_ofNat]
  have h4n : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
  have h2n_pow : ((2 * (n : ℝ)) / Real.exp 1) ^ (2 * n) =
      (4 : ℝ) ^ n * ((n : ℝ) / Real.exp 1) ^ (2 * n) := by
    rw [mul_div_assoc, mul_pow, ← h4n]
  have hn_pow2 : ((n : ℝ) / Real.exp 1) ^ (2 * n) = (((n : ℝ) / Real.exp 1) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm]
  have hsqrt4 : √(2 * (2 * (n : ℝ))) = 2 * √(n : ℝ) := by
    rw [show 2 * (2 * (n : ℝ)) = 4 * (n : ℝ) by ring, Real.sqrt_mul (by norm_num),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  have hsqrt2_sq : (√(2 * (n : ℝ))) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hden_sq : ((n.factorial : ℝ) / (√(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n)) ^ 2 =
      (n.factorial : ℝ) ^ 2 / (2 * (n : ℝ) * (((n : ℝ) / Real.exp 1) ^ n) ^ 2) := by
    rw [div_pow, mul_pow, hsqrt2_sq]
  rw [h2n_pow, hn_pow2, hsqrt4, Real.sqrt_mul Real.pi_pos.le, hden_sq]
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow_ne : ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
  have h4_ne : (4 : ℝ) ^ n ≠ 0 := by positivity
  have hsqn_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsqn_sq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  field_simp [hfac_ne, hpow_ne, h4_ne, hsqn_ne, hn_pos.ne']
  rw [hsqn_sq]

private lemma tendsto_sqrt_pi_mul_centralBinomProb :
    Tendsto (fun n : ℕ ↦ √(π * (n : ℝ)) * centralBinomProb n) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ ↦
      √π * Stirling.stirlingSeq (2 * n) / (Stirling.stirlingSeq n) ^ 2) atTop (𝓝 1) := by
    have h2n : Tendsto (fun n : ℕ ↦ Stirling.stirlingSeq (2 * n)) atTop (𝓝 (√π)) :=
      Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_id.const_mul_atTop' two_pos)
    have hnum : Tendsto (fun n : ℕ ↦ √π * Stirling.stirlingSeq (2 * n)) atTop (𝓝 (√π * √π)) :=
      tendsto_const_nhds.mul h2n
    have hden := Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2
    have hne : (√π) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hdiv := hnum.div hden hne
    rwa [show √π * √π / (√π) ^ 2 = 1 by rw [← sq, div_self hne]] at hdiv
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  exact (centralBinomProb_eq_stirling (by omega)).symm

private lemma centralBinomProb_upper {n : ℕ} (hn : 1 ≤ n) :
    centralBinomProb n ≤ Real.exp 1 / √(π * (n : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  have h1 : √π ≤ Stirling.stirlingSeq n := Stirling.sqrt_pi_le_stirlingSeq hn0
  have h4 : Stirling.stirlingSeq (2 * n) ≤ Real.exp 1 / √2 := by
    have := Stirling.stirlingSeq'_antitone (Nat.zero_le (2 * n - 1))
    simpa [Function.comp_apply, Nat.sub_add_cancel (show 1 ≤ 2 * n by omega),
      Stirling.stirlingSeq_one] using this
  have hsqn_pos : 0 < √(π * (n : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos Real.pi_pos (Nat.cast_pos.mpr hn))
  have heq := centralBinomProb_eq_stirling hn0
  have hπ_pos : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  rw [le_div_iff₀ hsqn_pos, mul_comm, heq]
  have hden_ge : π ≤ (Stirling.stirlingSeq n) ^ 2 := by
    calc π = (√π) ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
      _ ≤ (Stirling.stirlingSeq n) ^ 2 := by gcongr
  have hnum_le : √π * Stirling.stirlingSeq (2 * n) ≤ √π * (Real.exp 1 / √2) := by gcongr
  calc √π * Stirling.stirlingSeq (2 * n) / (Stirling.stirlingSeq n) ^ 2
      ≤ (√π * (Real.exp 1 / √2)) / π :=
        div_le_div₀ (by positivity) hnum_le Real.pi_pos hden_ge
    _ = Real.exp 1 / (√2 * √π) := by
        have hsq : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
        field_simp [hπ_pos.ne', Real.pi_pos.ne']; nlinarith
    _ ≤ Real.exp 1 := by
        refine div_le_self (Real.exp_nonneg 1) ?_
        have h1' : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
        have h2' : (1 : ℝ) ≤ √π := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
        nlinarith

/-- **Symmetric strict survival asymptotic**: for any probability space `(Ω, P)` and i.i.d.
symmetric real random variables `X : ℕ → Ω → ℝ` (`IdentDistrib (fun ω ↦ -X 0 ω) (X 0) P P`) with
positive second moment `0 < ∫ ω, X 0 ω ^ 2 ∂P` and integrable third absolute moment
`Integrable (fun ω ↦ |X 0 ω| ^ 3) P`,
`√(π * n) * strictSurvivalProb P X n → exp (-(1/2) * ∑' j, P(walkSum X (j+1) = 0) / (j+1))`. -/
theorem tendsto_sqrt_pi_mul_strictSurvivalProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hsymm : IdentDistrib (fun ω ↦ -X 0 ω) (X 0) P P)
    (hsq : 0 < ∫ ω, X 0 ω ^ 2 ∂P) (hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P) :
    Tendsto (fun n : ℕ ↦ √(π * (n : ℝ)) * strictSurvivalProb P X n) atTop
      (𝓝 (Real.exp (-(1 / 2 : ℝ) *
        ∑' j : ℕ, P.real {ω | walkSum X (j + 1) ω = 0} / ((j : ℝ) + 1)))) := by
  have hmean : ∫ ω, X 0 ω ∂P = 0 := integral_eq_zero_of_symm hsymm
  let d : ℕ → ℝ := fun j ↦
    if j = 0 then 0 else P.real {ω | walkSum X j ω = 0} / (2 * (j : ℝ))
  have hd_nn : ∀ j, 0 ≤ d j := fun j ↦ by
    dsimp only [d]; split_ifs
    · exact le_rfl
    · exact div_nonneg measureReal_nonneg (by positivity)
  let B : ℝ := 27 * (∫ ω, |X 0 ω| ^ 3 ∂P) / (√(∫ ω, X 0 ω ^ 2 ∂P)) ^ 3
  have hB_nn : 0 ≤ B := div_nonneg (mul_nonneg (by norm_num)
    (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3)) (by positivity)
  have hd_le : ∀ j, d j ≤ B * spitzerDecaySeq j := fun j ↦ by
    rcases j with _ | j
    · dsimp only [d]; simp [spitzerDecaySeq_zero]
    · simp only [d, Nat.succ_ne_zero, ↓reduceIte]
      rw [spitzerDecaySeq_succ]
      have hbd := prob_walkSum_eq_zero_le hind hident hmean hsq hint3 (Nat.succ_pos j)
      have hj_pos : (0 : ℝ) < (j + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos j)
      calc P.real {ω | walkSum X (j + 1) ω = 0} / (2 * ((j + 1 : ℕ) : ℝ))
          ≤ (54 * (∫ ω, |X 0 ω| ^ 3 ∂P) /
              ((√(∫ ω, X 0 ω ^ 2 ∂P)) ^ 3 * √((j + 1 : ℕ) : ℝ))) /
                (2 * ((j + 1 : ℕ) : ℝ)) := by gcongr
        _ = B * (((j + 1 : ℕ) : ℝ) * √((j + 1 : ℕ) : ℝ))⁻¹ := by
            dsimp only [B]
            field_simp [(Real.sqrt_pos.mpr hsq).ne', hj_pos.ne', (Real.sqrt_pos.mpr hj_pos).ne']
            ring
  let h : ℕ → ℝ := fun n ↦
    ∑ r ∈ Finset.range (n + 1), ((-1 : ℝ) ^ r / (r.factorial : ℝ)) * seqConvPow d r n
  obtain ⟨hh0, ⟨Ch, hCh_nn, hh_bd⟩, hh_sum_abs, hh_gen⟩ :=
    exp_neg_tsum_eq_tsum_coeffs hB_nn hd_nn hd_le
  have hsum_h_eq : ∑' n : ℕ, h n =
      Real.exp (-(1 / 2 : ℝ) *
        ∑' j : ℕ, P.real {ω | walkSum X (j + 1) ω = 0} / ((j : ℝ) + 1)) := by
    have h1 := hh_gen 1 (by simp)
    simp only [one_pow, mul_one] at h1
    rw [h1]; congr 1
    have hd_sum : Summable d :=
      Summable.of_nonneg_of_le hd_nn hd_le (summable_spitzerDecaySeq.mul_left B)
    rw [hd_sum.tsum_eq_zero_add]
    simp only [d, ↓reduceIte, zero_add, Nat.succ_ne_zero]
    rw [← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun j ↦ ?_
    have hj_ne : ((j : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hj_ne]
  have hconv_id : ∀ n : ℕ,
      strictSurvivalProb P X n = ∑ j ∈ Finset.range (n + 1), h j * centralBinomProb (n - j) := by
    let q (n : ℕ) : ℝ := strictSurvivalProb P X n
    let c (n : ℕ) : ℝ := q n - ∑ j ∈ Finset.range (n + 1), h j * centralBinomProb (n - j)
    suffices hc0 : ∀ n, c n = 0 from fun n ↦ sub_eq_zero.mp (hc0 n)
    have hM_nn : 0 ≤ 1 + ∑' j, |h j| := by
      have : 0 ≤ ∑' j, |h j| := tsum_nonneg fun _ ↦ abs_nonneg _
      linarith
    have hM_bd : ∀ n, |c n| ≤ 1 + ∑' j, |h j| := fun n ↦ by
      dsimp only [c, q]
      have h1 : |strictSurvivalProb P X n| ≤ 1 := by
        rw [abs_of_nonneg (strictSurvivalProb_nonneg P X n)]; exact strictSurvivalProb_le_one P X n
      have h2 : |∑ j ∈ Finset.range (n + 1), h j * centralBinomProb (n - j)| ≤ ∑' j, |h j| := by
        calc |∑ j ∈ Finset.range (n + 1), h j * centralBinomProb (n - j)|
            ≤ ∑ j ∈ Finset.range (n + 1), |h j * centralBinomProb (n - j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range (n + 1), |h j| := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, abs_of_nonneg (centralBinomProb_nonneg _)]
              exact mul_le_of_le_one_right (abs_nonneg _) (centralBinomProb_le_one _)
          _ ≤ ∑' j, |h j| := hh_sum_abs.sum_le_tsum _ fun _ _ ↦ abs_nonneg _
      linarith [abs_sub (strictSurvivalProb P X n)
        (∑ j ∈ Finset.range (n + 1), h j * centralBinomProb (n - j))]
    refine power_series_coeff_unique hM_nn hM_bd fun z hz ↦ ?_
    have hz_pos : 0 < z := hz.1
    have hz_lt1 : z < 1 := by linarith [hz.2]
    have hz_mem : z ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hz_lt1⟩
    have hz_abs : |z| ≤ 1 := by rw [abs_of_pos hz_pos]; exact hz_lt1.le
    have hq_gf : ∑' n : ℕ, q n * z ^ n =
        Real.exp (-(1 / 2 : ℝ) * Real.log (1 - z)) * Real.exp (-(∑' j : ℕ, d j * z ^ j)) := by
      have hsp := tsum_pow_mul_strictSurvivalProb_eq_exp hind hident hz_mem
      have hswap : ∑' n : ℕ, q n * z ^ n = ∑' n : ℕ, z ^ n * q n :=
        tsum_congr fun n ↦ mul_comm _ _
      rw [hswap, hsp, ← Real.exp_add]; congr 1
      have hlog_sum : HasSum (fun k : ℕ ↦ z ^ (k + 1) / ((k : ℝ) + 1)) (-Real.log (1 - z)) :=
        hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos hz_pos]; exact hz_lt1)
      have hd_z_sum : Summable (fun j : ℕ ↦ d j * z ^ j) := by
        refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hd_nn j) (pow_nonneg hz_pos.le j))
          (fun j ↦ ?_) (summable_spitzerDecaySeq.mul_left B)
        calc d j * z ^ j ≤ (B * spitzerDecaySeq j) * 1 :=
              mul_le_mul (hd_le j) (pow_le_one₀ hz_pos.le hz_lt1.le) (pow_nonneg hz_pos.le j)
                (mul_nonneg hB_nn (spitzerDecaySeq_nonneg j))
          _ = B * spitzerDecaySeq j := mul_one _
      have hd_shift : ∑' j : ℕ, d j * z ^ j = ∑' k : ℕ, d (k + 1) * z ^ (k + 1) := by
        rw [hd_z_sum.tsum_eq_zero_add]; simp [d]
      rw [hd_shift,
        show -(1 / 2 : ℝ) * Real.log (1 - z) = (1 / 2 : ℝ) * (-Real.log (1 - z)) by ring,
        ← hlog_sum.tsum_eq, ← tsum_mul_left, ← sub_eq_add_neg,
        ← (hlog_sum.summable.mul_left (1 / 2 : ℝ)).tsum_sub
            ((summable_nat_add_iff 1).mpr hd_z_sum)]
      refine tsum_congr fun k ↦ ?_
      rw [prob_walkSum_lt_zero_of_symm hind hident hsymm (k + 1)]
      simp only [d, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hk_ne]
    have hV_sum : Summable (fun n : ℕ ↦ ‖centralBinomProb n * z ^ n‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (summable_geometric_of_lt_one hz_pos.le hz_lt1)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (centralBinomProb_nonneg n),
        abs_pow, abs_of_pos hz_pos]
      exact mul_le_of_le_one_left (pow_nonneg hz_pos.le n) (centralBinomProb_le_one n)
    have hH_sum : Summable (fun n : ℕ ↦ ‖h n * z ^ n‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hh_sum_abs
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz_pos]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hz_pos.le hz_lt1.le)
    have hprod_gf :
        ∑' n : ℕ, (∑ j ∈ Finset.range (n + 1), h j * centralBinomProb (n - j)) * z ^ n =
          Real.exp (-(1 / 2 : ℝ) * Real.log (1 - z)) * Real.exp (-(∑' j : ℕ, d j * z ^ j)) := by
      rw [← tsum_centralBinomProb_mul_pow hz_mem, ← hh_gen z hz_abs, mul_comm,
        tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hH_sum hV_sum]
      refine tsum_congr fun n ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hpow : z ^ j * z ^ (n - j) = z ^ n := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      rw [← hpow]; ring
    have hq_sum : Summable (fun n : ℕ ↦ q n * z ^ n) :=
      Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg (strictSurvivalProb_nonneg P X n) (pow_nonneg hz_pos.le n))
        (fun n ↦ mul_le_of_le_one_left (pow_nonneg hz_pos.le n) (strictSurvivalProb_le_one P X n))
        (summable_geometric_of_lt_one hz_pos.le hz_lt1)
    have hp_sum : Summable (fun n : ℕ ↦
        (∑ j ∈ Finset.range (n + 1), h j * centralBinomProb (n - j)) * z ^ n) := by
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one hz_pos.le hz_lt1).mul_left (∑' j, |h j|)) fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz_pos]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hz_pos.le n)
      calc |∑ j ∈ Finset.range (n + 1), h j * centralBinomProb (n - j)|
          ≤ ∑ j ∈ Finset.range (n + 1), |h j * centralBinomProb (n - j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (n + 1), |h j| := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (centralBinomProb_nonneg _)]
            exact mul_le_of_le_one_right (abs_nonneg _) (centralBinomProb_le_one _)
        _ ≤ ∑' j, |h j| := hh_sum_abs.sum_le_tsum _ fun _ _ ↦ abs_nonneg _
    have hsub : (fun n : ℕ ↦ c n * z ^ n) = fun n ↦
        q n * z ^ n - (∑ j ∈ Finset.range (n + 1), h j * centralBinomProb (n - j)) * z ^ n := by
      ext n; dsimp [c]; ring
    rw [hsub, hq_sum.tsum_sub hp_sum, hq_gf, hprod_gf, sub_self]
  let head (n : ℕ) : ℝ :=
    ∑ j ∈ Finset.range (n / 2 + 1),
      √(π * (n : ℝ)) * (h j * centralBinomProb (n - j))
  let tail (n : ℕ) : ℝ :=
    ∑ j ∈ Finset.Icc (n / 2 + 1) n,
      √(π * (n : ℝ)) * (h j * centralBinomProb (n - j))
  have hsplit : ∀ n : ℕ, √(π * (n : ℝ)) * strictSurvivalProb P X n = head n + tail n := fun n ↦ by
    rw [hconv_id n, Finset.mul_sum]
    dsimp only [head, tail]
    have hdisj : Disjoint (Finset.range (n / 2 + 1)) (Finset.Icc (n / 2 + 1) n) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        have := Finset.mem_range.mp h1; have := (Finset.mem_Icc.mp h2).1; omega
    rw [← Finset.sum_union hdisj]
    congr 1; ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hhead_lim : Tendsto head atTop (𝓝 (∑' j : ℕ, h j)) := by
    let f (n j : ℕ) : ℝ :=
      if j ≤ n / 2 then √(π * (n : ℝ)) * (h j * centralBinomProb (n - j)) else 0
    have hhead_eq : ∀ n, head n = ∑' j : ℕ, f n j := fun n ↦ by
      rw [tsum_eq_sum (s := Finset.range (n / 2 + 1)) fun j hj ↦ by
        have : ¬ j ≤ n / 2 := by simp only [Finset.mem_range] at hj; omega
        simp [f, this]]
      refine Finset.sum_congr rfl fun j hj ↦ by
        have hle : j ≤ n / 2 := by have := Finset.mem_range.mp hj; omega
        simp [f, hle]
    rw [show head = fun n ↦ ∑' j : ℕ, f n j from funext hhead_eq]
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun j ↦ √2 * Real.exp 1 * |h j|) (hh_sum_abs.mul_left _) (fun j ↦ ?_) ?_
    · have hsub_lim : Tendsto (fun n : ℕ ↦ √(π * ((n - j : ℕ) : ℝ)) * centralBinomProb (n - j))
          atTop (𝓝 1) :=
        tendsto_sqrt_pi_mul_centralBinomProb.comp (tendsto_sub_atTop_nat j)
      have hrat_lim : Tendsto (fun n : ℕ ↦ √((n : ℝ) / ((n - j : ℕ) : ℝ))) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ ↦ ((n - j : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
          have hcongr : (fun n : ℕ ↦ ((n - j : ℕ) : ℝ) / (n : ℝ)) =ᶠ[atTop]
              fun n : ℕ ↦ 1 - (j : ℝ) / (n : ℝ) := by
            filter_upwards [eventually_ge_atTop (j + 1)] with n hn
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
            rw [Nat.cast_sub (by omega : j ≤ n), sub_div, div_self hn_pos.ne']
          refine Tendsto.congr' hcongr.symm ?_
          simpa only [sub_zero] using
            tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ))
        have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n - j : ℕ) : ℝ)) atTop (𝓝 1) := by
          have h := h1.inv₀ one_ne_zero
          rw [inv_one] at h
          exact h.congr fun n ↦ inv_div ((n - j : ℕ) : ℝ) (n : ℝ)
        simpa only [Real.sqrt_one] using hinv.sqrt
      have hprod : Tendsto (fun n : ℕ ↦
          h j * (√((n : ℝ) / ((n - j : ℕ) : ℝ)) *
            (√(π * ((n - j : ℕ) : ℝ)) * centralBinomProb (n - j)))) atTop (𝓝 (h j)) := by
        simpa using tendsto_const_nhds.mul (hrat_lim.mul hsub_lim)
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop (2 * j + 2)] with n hn
      have hle : j ≤ n / 2 := by omega
      have hnj_pos : (0 : ℝ) < (n - j : ℕ) := Nat.cast_pos.mpr (by omega)
      simp only [f, hle, ↓reduceIte]
      rw [Real.sqrt_div (Nat.cast_nonneg n), Real.sqrt_mul Real.pi_pos.le,
        Real.sqrt_mul Real.pi_pos.le]
      field_simp [(Real.sqrt_pos.mpr hnj_pos).ne']
    · filter_upwards [eventually_ge_atTop 2] with n hn j
      dsimp only [f]
      split_ifs with hle
      · have hnj_ge : 1 ≤ n - j := by omega
        have h2nj : (n : ℝ) ≤ 2 * ((n - j : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n ≤ 2 * (n - j))
        have hcb := centralBinomProb_upper hnj_ge
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg (centralBinomProb_nonneg _)]
        have hsq_le : √(π * (n : ℝ)) ≤ √2 * √(π * ((n - j : ℕ) : ℝ)) := by
          rw [← Real.sqrt_mul zero_le_two]
          exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
        calc √(π * (n : ℝ)) * (|h j| * centralBinomProb (n - j))
            ≤ (√2 * √(π * ((n - j : ℕ) : ℝ))) *
                (|h j| * (Real.exp 1 / √(π * ((n - j : ℕ) : ℝ)))) :=
              mul_le_mul hsq_le (mul_le_mul_of_nonneg_left hcb (abs_nonneg _))
                (mul_nonneg (abs_nonneg _) (centralBinomProb_nonneg _)) (by positivity)
          _ = √2 * Real.exp 1 * |h j| := by
              have hpos : √(π * ((n - j : ℕ) : ℝ)) ≠ 0 :=
                (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (Nat.cast_pos.mpr hnj_ge))).ne'
              field_simp [hpos]
      · simp only [norm_zero]; positivity
  have htail_lim : Tendsto tail atTop (𝓝 0) := by
    have hzero : Tendsto (fun n : ℕ ↦
        (√π * Ch * 2 * √2 * (1 + 2 * Real.exp 1 / √π)) / √(n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    dsimp only [tail]
    rw [Real.norm_eq_abs]
    have hsum_v : ∑ r ∈ Finset.range (n / 2 + 1), centralBinomProb r ≤
        1 + 2 * (Real.exp 1 / √π) * √(n : ℝ) := by
      rw [Finset.sum_range_succ', centralBinomProb_zero, add_comm]
      refine add_le_add_right ?_ 1
      calc ∑ r ∈ Finset.range (n / 2), centralBinomProb (r + 1)
          ≤ ∑ r ∈ Finset.range (n / 2), Real.exp 1 / √(π * ((r + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun r _ ↦ centralBinomProb_upper (Nat.succ_pos r)
        _ = (Real.exp 1 / √π) * ∑ r ∈ Finset.range (n / 2), (√((r + 1 : ℕ) : ℝ))⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ by
              rw [Real.sqrt_mul Real.pi_pos.le]; ring
        _ ≤ (Real.exp 1 / √π) * (2 * √((n / 2 : ℕ) : ℝ)) := by
            gcongr
            calc ∑ r ∈ Finset.range (n / 2), (√((r + 1 : ℕ) : ℝ))⁻¹
                ≤ ∑ r ∈ Finset.range (n / 2), 2 * (√((r + 1 : ℕ) : ℝ) - √(r : ℝ)) :=
                  Finset.sum_le_sum fun r _ ↦ by
                    simpa only [Nat.add_sub_cancel] using
                      inv_sqrt_le_two_sub_sqrt (j := r + 1) (by omega)
              _ = 2 * (√((n / 2 : ℕ) : ℝ) - √((0 : ℕ) : ℝ)) := by
                  rw [← Finset.mul_sum, Finset.sum_range_sub (fun r ↦ √(r : ℝ)) (n / 2)]
              _ = 2 * √((n / 2 : ℕ) : ℝ) := by simp
        _ ≤ 2 * (Real.exp 1 / √π) * √(n : ℝ) := by
            have hle : √((n / 2 : ℕ) : ℝ) ≤ √(n : ℝ) :=
              Real.sqrt_le_sqrt (by exact_mod_cast Nat.div_le_self n 2)
            nlinarith [show 0 ≤ Real.exp 1 / √π by positivity]
    have hhj_bd : ∀ j ∈ Finset.Icc (n / 2 + 1) n,
        |h j| ≤ Ch * (2 * √2 * ((n : ℝ) * √(n : ℝ))⁻¹) := fun j hj ↦ by
      have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
      have h2j : (n : ℝ) ≤ 2 * (j : ℝ) := by
        have := (Finset.mem_Icc.mp hj).1; exact_mod_cast (by omega : n ≤ 2 * j)
      refine (hh_bd j hj1).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hCh_nn
      rw [spitzerDecaySeq_def, ite_eq_right (by omega)]
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
      have hsq' : √(n : ℝ) ≤ √2 * √(j : ℝ) := by
        rw [← Real.sqrt_mul zero_le_two]; exact Real.sqrt_le_sqrt h2j
      have hprod : (n : ℝ) * √(n : ℝ) ≤ 2 * √2 * ((j : ℝ) * √(j : ℝ)) := by
        calc (n : ℝ) * √(n : ℝ) ≤ (2 * (j : ℝ)) * (√2 * √(j : ℝ)) :=
              mul_le_mul h2j hsq' (Real.sqrt_nonneg _) (by positivity)
          _ = 2 * √2 * ((j : ℝ) * √(j : ℝ)) := by ring
      rw [inv_le_iff_one_le_mul₀' (by positivity)]
      calc (1 : ℝ) = ((n : ℝ) * √(n : ℝ)) * ((n : ℝ) * √(n : ℝ))⁻¹ :=
            (mul_inv_cancel₀ (by positivity)).symm
        _ ≤ (2 * √2 * ((j : ℝ) * √(j : ℝ))) * ((n : ℝ) * √(n : ℝ))⁻¹ := by gcongr
        _ = (j : ℝ) * √(j : ℝ) * (2 * √2 * ((n : ℝ) * √(n : ℝ))⁻¹) := by ring
    have hsum_tail_v : ∑ j ∈ Finset.Icc (n / 2 + 1) n, centralBinomProb (n - j) ≤
        ∑ r ∈ Finset.range (n / 2 + 1), centralBinomProb r := by
      have hmap : ∑ j ∈ Finset.Icc (n / 2 + 1) n, centralBinomProb (n - j) =
          ∑ r ∈ Finset.range (n - n / 2), centralBinomProb r := by
        refine Finset.sum_nbij (fun j ↦ n - j)
          (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
          (fun j₁ h₁ j₂ h₂ h ↦ by
            have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; dsimp at h; omega)
          (fun r hr ↦ ⟨n - r, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hr; omega,
            by omega⟩, by have := Finset.mem_range.mp hr; dsimp; omega⟩)
          (fun _ _ ↦ rfl)
      rw [hmap]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega : n - n / 2 ≤ n / 2 + 1))
        fun _ _ _ ↦ centralBinomProb_nonneg _
    calc |∑ j ∈ Finset.Icc (n / 2 + 1) n, √(π * (n : ℝ)) * (h j * centralBinomProb (n - j))|
        ≤ ∑ j ∈ Finset.Icc (n / 2 + 1) n, |√(π * (n : ℝ)) * (h j * centralBinomProb (n - j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc (n / 2 + 1) n,
            √(π * (n : ℝ)) * (Ch * (2 * √2 * ((n : ℝ) * √(n : ℝ))⁻¹) *
              centralBinomProb (n - j)) := Finset.sum_le_sum fun j hj ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
            abs_of_nonneg (centralBinomProb_nonneg _)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hhj_bd j hj) (centralBinomProb_nonneg _))
            (Real.sqrt_nonneg _)
      _ = √(π * (n : ℝ)) * (Ch * (2 * √2 * ((n : ℝ) * √(n : ℝ))⁻¹)) *
            ∑ j ∈ Finset.Icc (n / 2 + 1) n, centralBinomProb (n - j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ √(π * (n : ℝ)) * (Ch * (2 * √2 * ((n : ℝ) * √(n : ℝ))⁻¹)) *
            (1 + 2 * (Real.exp 1 / √π) * √(n : ℝ)) := by
          gcongr; exact hsum_tail_v.trans hsum_v
      _ ≤ (√π * Ch * 2 * √2 * (1 + 2 * Real.exp 1 / √π)) / √(n : ℝ) := by
          rw [Real.sqrt_mul Real.pi_pos.le]
          have h1le : (1 : ℝ) ≤ √(n : ℝ) :=
            Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
          have hsqn : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
          have hbrack : 1 + 2 * (Real.exp 1 / √π) * √(n : ℝ) ≤
              (1 + 2 * Real.exp 1 / √π) * √(n : ℝ) := by
            rw [add_mul, one_mul, mul_div_assoc]
            linarith
          have hpref_nn : 0 ≤ √π * √(n : ℝ) * (Ch * (2 * √2 * ((n : ℝ) * √(n : ℝ))⁻¹)) := by
            positivity
          refine (mul_le_mul_of_nonneg_left hbrack hpref_nn).trans_eq ?_
          field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne',
            (Real.sqrt_pos.mpr Real.pi_pos).ne']
          rw [hsqn]; ring
  rw [← hsum_h_eq]
  simpa only [add_zero, hsplit] using hhead_lim.add htail_lim

end SymmetricStrictSurvival

/-! ### 2. Active `[Nontrivial]` Rademacher witness -/

section Witness

/-- Active `[Nontrivial]` non-vacuity witness for the Spitzer–Sparre Andersen survival theory:
the i.i.d. Rademacher coordinate process on
`(ℕ → ℝ, Measure.infinitePi (fun _ ↦ rademacherMeasure))` simultaneously satisfies every
hypothesis of `mul_weakSurvivalProb_eq_sum`, `mul_strictSurvivalProb_eq_sum`,
`tsum_pow_mul_weakSurvivalProb_eq_exp`, `tsum_pow_mul_strictSurvivalProb_eq_exp`,
`tsum_pow_mul_integral_exp_neg_walkMax_eq_exp`, `exists_prob_walkMax_le_of_iid_drift`,
`summable_prob_walkSum_eq_zero_div`, and `tendsto_sqrt_pi_mul_strictSurvivalProb`, and
witnesses `weakSurvivalProb P X 2 = 1 / 2` versus `strictSurvivalProb P X 2 = 1 / 4`. -/
theorem exists_spitzerSurvival_rademacher_witness :
    Nontrivial ℝ ∧
      ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
        IsProbabilityMeasure P ∧ iIndepFun X P ∧
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) ∧
        IdentDistrib (fun ω ↦ -X 0 ω) (X 0) P P ∧
        ∫ ω, X 0 ω ∂P = 0 ∧ ∫ ω, X 0 ω ^ 2 ∂P = 1 ∧
        Integrable (fun ω ↦ |X 0 ω| ^ 3) P ∧
        weakSurvivalProb P X 2 = 1 / 2 ∧ strictSurvivalProb P X 2 = 1 / 4 := by
  let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hmp (j : ℕ) : MeasurePreserving (X j) P ρ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) j
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hident (j : ℕ) : IdentDistrib (X j) (X 0) P P :=
    ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hmp j).map_eq.trans (hmp 0).map_eq.symm⟩
  have hsymm : IdentDistrib (fun ω ↦ -X 0 ω) (X 0) P P := by
    refine ⟨(measurable_pi_apply 0).neg.aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩
    have hmap : Measure.map (fun ω : ℕ → ℝ ↦ -X 0 ω) P =
        Measure.map (fun x : ℝ ↦ -x) (P.map (X 0)) :=
      (Measure.map_map measurable_neg (measurable_pi_apply 0)).symm
    rw [hmap, (hmp 0).map_eq, TauCeti.Probability.rademacherMeasure_map_neg]
  have hmean : ∫ ω, X 0 ω ∂P = 0 := integral_eq_zero_of_symm hsymm
  have hsq : ∫ ω, X 0 ω ^ 2 ∂P = 1 := by
    have h := integral_map (μ := P) (φ := X 0) (measurable_pi_apply 0).aemeasurable
      (f := fun u : ℝ ↦ u ^ 2) (measurable_id.pow_const 2).aestronglyMeasurable
    rw [(hmp 0).map_eq, TauCeti.Probability.integral_rademacherMeasure] at h
    exact h.symm.trans (by norm_num)
  have hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P :=
    (integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp
        ((hmp 0).map_eq ▸ TauCeti.Probability.integrable_rademacherMeasure _)
  have hS1_le : P.real {ω | walkSum X 1 ω ≤ 0} = 1 / 2 := by
    have hset : {ω | walkSum X 1 ω ≤ 0} = X 0 ⁻¹' Set.Iic 0 := by
      ext ω; simp [walkSum_def]
    rw [hset, measureReal_def, (hmp 0).measure_preimage measurableSet_Iic.nullMeasurableSet,
      ← measureReal_def, ← cdf_eq_real, TauCeti.Probability.cdf_rademacherMeasure]
    norm_num
  have hS1_eq0 : P.real {ω | walkSum X 1 ω = 0} = 0 := by
    have hset : {ω | walkSum X 1 ω = 0} = X 0 ⁻¹' {0} := by ext ω; simp [walkSum_def]
    rw [hset, measureReal_def,
      (hmp 0).measure_preimage (measurableSet_singleton 0).nullMeasurableSet]
    simp [ρ]
  have hS1_lt : P.real {ω | walkSum X 1 ω < 0} = 1 / 2 := by
    rw [prob_walkSum_lt_zero_of_symm hind hident hsymm 1, hS1_eq0]; norm_num
  have hpair_mp : MeasurePreserving (fun ω : ℕ → ℝ ↦ (X 0 ω, X 1 ω)) P (ρ.prod ρ) := by
    refine ⟨(measurable_pi_apply 0).prodMk (measurable_pi_apply 1), ?_⟩
    have hind01 : IndepFun (X 0) (X 1) P := hind.indepFun (by norm_num : (0 : ℕ) ≠ 1)
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
      (measurable_pi_apply 1).aemeasurable).mp hind01, (hmp 0).map_eq, (hmp 1).map_eq]
  have hS2_eq0 : P.real {ω | walkSum X 2 ω = 0} = 1 / 2 := by
    have hset : {ω | walkSum X 2 ω = 0} =
        (fun ω : ℕ → ℝ ↦ (X 0 ω, X 1 ω)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = 0} := by
      ext ω; simp [walkSum_def]
    have hm : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 = 0} :=
      (measurable_fst.add measurable_snd) (measurableSet_singleton 0)
    rw [hset, measureReal_def, hpair_mp.measure_preimage hm.nullMeasurableSet,
      Measure.prod_apply hm]
    have hsec : ∀ x : ℝ, ρ (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = 0}) = ρ {-x} := fun x ↦ by
      congr 1; ext y; simp [add_eq_zero_iff_eq_neg']
    simp_rw [hsec]
    have hl : ∫⁻ x, ρ {-x} ∂ρ = (1 / 2 : ℝ≥0∞) := by
      have hm1 : ρ {-(-1 : ℝ)} = (1 / 2 : ℝ≥0∞) := by
        rw [neg_neg]; simp [ρ]
      have hp1 : ρ {-(1 : ℝ)} = (1 / 2 : ℝ≥0∞) := by
        simp [ρ]
      change ∫⁻ x, ρ {-x} ∂TauCeti.Probability.rademacherMeasure = (1 / 2 : ℝ≥0∞)
      rw [TauCeti.Probability.rademacherMeasure_eq, lintegral_add_measure,
        lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
        hm1, hp1, ENNReal.smul_def, smul_eq_mul]
      rw [← ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.mul_eq_top]) (by simp),
        ENNReal.toReal_add (by simp [ENNReal.mul_eq_top]) (by simp [ENNReal.mul_eq_top]),
        ENNReal.toReal_mul]
      norm_num
    rw [hl]; norm_num
  have hS2_lt : P.real {ω | walkSum X 2 ω < 0} = 1 / 4 := by
    rw [prob_walkSum_lt_zero_of_symm hind hident hsymm 2, hS2_eq0]; norm_num
  have hS2_le : P.real {ω | walkSum X 2 ω ≤ 0} = 3 / 4 := by
    have hdisj : Disjoint {ω | walkSum X 2 ω < 0} {ω | walkSum X 2 ω = 0} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ ne_of_lt h1 h2
    have hunion : {ω | walkSum X 2 ω ≤ 0} =
        {ω | walkSum X 2 ω < 0} ∪ {ω | walkSum X 2 ω = 0} := by
      ext ω; simp [le_iff_lt_or_eq]
    have hm : MeasurableSet {ω | walkSum X 2 ω = 0} :=
      (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) (measurableSet_singleton 0)
    rw [hunion, measureReal_union hdisj hm, hS2_lt, hS2_eq0]; norm_num
  have hw1 : weakSurvivalProb P X 1 = 1 / 2 := by
    have h := mul_weakSurvivalProb_eq_sum hind hident (n := 1) le_rfl
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul, Nat.sub_self,
      weakSurvivalProb_zero, mul_one, hS1_le] at h
    exact h
  have hw2 : weakSurvivalProb P X 2 = 1 / 2 := by
    have h := mul_weakSurvivalProb_eq_sum hind hident (n := 2) (by omega)
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at h
    simp only [Nat.cast_ofNat, show 2 - 1 = 1 by rfl, Nat.sub_self, weakSurvivalProb_zero,
      hS1_le, hS2_le, hw1] at h
    linarith
  have hs1 : strictSurvivalProb P X 1 = 1 / 2 := by
    have h := mul_strictSurvivalProb_eq_sum hind hident (n := 1) le_rfl
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul, Nat.sub_self,
      strictSurvivalProb_zero, mul_one, hS1_lt] at h
    exact h
  have hs2 : strictSurvivalProb P X 2 = 1 / 4 := by
    have h := mul_strictSurvivalProb_eq_sum hind hident (n := 2) (by omega)
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at h
    simp only [Nat.cast_ofNat, show 2 - 1 = 1 by rfl, Nat.sub_self, strictSurvivalProb_zero,
      hS1_lt, hS2_lt, hs1] at h
    linarith
  exact ⟨inferInstance, P, X, inferInstance, hind, hident, hsymm, hmean, hsq, hint3, hw2, hs2⟩

end Witness

end ProbabilityTheory
