module

public import PaperLib.Probability.MarkovChain.DiscreteNash
public import Mathlib.Data.Int.Interval
public import TauCeti.Probability.Kernel.PMF

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Sqrt

/-!
# Logarithmic-Cauchy Symmetric Random Walks on $\mathbb{Z}$

Two-sided on-diagonal heat-kernel asymptotics for symmetric long-range Markov chains on
$\mathbb{Z}$ comparable to $w_\delta(m) = (\log(e + |m|))^{2 + \delta} / (1 + |m|)^2$
($\delta > 0$): $C_1 / (n (\log(n + 1))^{2 + \delta}) \le p_n(x, x) \le$
$C_2 / (n (\log(n + 1))^{2 + \delta})$ ($x \in \mathbb{Z}$, $n \ge 1$). The upper bound uses a 1D
local-average logarithmic Nash inequality via `transProbPow_diag_le_of_logNash`; the lower bound
uses a fixed-interval Davies truncation for `κ.stdLazyKernel.stdLazyKernel` and de-lazification via
`transProbPow_stdLazyKernel_two_mul_le`.

## Main declarations

- Weight & tail/moment API: `logCauchyWeight`, `logCauchyWeight_def`, `logCauchyWeight_pos`,
  `logCauchyWeight_nonneg`, `logCauchyWeight_symm`, `logCauchyWeight_zero`,
  `summable_logCauchyWeight`, `tsum_logCauchyWeight_gt_le`, `sum_sq_mul_logCauchyWeight_le`.
- Canonical kernel: `logCauchyPMF`, `logCauchyIntKernel`, `logCauchyIntKernel_def`,
  `instIsMarkovKernelLogCauchyIntKernel`, `transProb_logCauchyIntKernel`,
  `transProb_logCauchyIntKernel_symm`, `transProb_logCauchyIntKernel_bounds`.
- Upper bound via Nash: `logNash_of_logCauchy_lower`,
  `exists_transProbPow_diag_le_of_logCauchy_lower`,
  `exists_transProbPow_doubleLazy_diag_le_of_logCauchy_lower`.
- Davies lower bound & two-sided theorem: `weighted_l2_step_le`,
  `exists_transProbPow_diag_ge_of_logCauchy`, `exists_transProbPow_add_succ_ge_of_logCauchy`,
  `exists_twoSided_logDiag_of_logCauchy`, `exists_twoSided_logDiag_logCauchyIntKernel`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory.Kernel

/-! ### 1. Elementary analytic inequalities and the logarithmic-Cauchy weight -/

section WeightAndKernel

private lemma one_le_log_exp_add {t : ℝ} (ht : 0 ≤ t) : 1 ≤ Real.log (Real.exp 1 + t) :=
  (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) (by linarith))

private lemma one_le_log_add_two {t : ℝ} (ht : 1 ≤ t) : 1 ≤ Real.log (t + 2) :=
  (Real.log_exp 1).symm.le.trans
    (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))

private lemma sum_Ico_sub_rev (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  simpa [sub_neg_eq_add, neg_add_eq_sub] using Finset.sum_Ico_sub (fun k ↦ -f k) hab

private lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f

private lemma card_Icc_floor_le (x : ℤ) {L : ℝ} (hL : 1 ≤ L) :
    ((Finset.Icc (x - ⌊L⌋) (x + ⌊L⌋)).card : ℝ) ≤ 3 * L := by
  have hfl : 0 ≤ ⌊L⌋ := Int.floor_nonneg.mpr (by linarith)
  rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast; linarith [Int.floor_le L]

private lemma rpow_log_le_mul_of_le_pow {a b γ : ℝ} {k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hγ : 0 ≤ γ)
    (hle : a ≤ b ^ k) : (Real.log a) ^ γ ≤ (k : ℝ) ^ γ * (Real.log b) ^ γ := by
  rw [← Real.mul_rpow (Nat.cast_nonneg k) (Real.log_nonneg hb)]
  exact Real.rpow_le_rpow (Real.log_nonneg ha)
    ((Real.log_le_log (by linarith) hle).trans (by rw [Real.log_pow])) hγ

private lemma rpow_one_add_log_le {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 < α) :
    ∃ C > 0, ∀ u : ℝ, 1 ≤ u → (1 + Real.log u) ^ γ ≤ C * u ^ α := by
  let β : ℝ := α / (γ + 1); have hβ : 0 < β := by positivity
  refine ⟨(1 + β⁻¹) ^ γ, by positivity, fun u hu ↦ ?_⟩
  have hu_pos : 0 < u := by linarith
  have h1 := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos β)).trans
    (by linarith : u ^ β - 1 ≤ u ^ β)
  rw [Real.log_rpow hu_pos] at h1
  have hlog_ub : Real.log u ≤ β⁻¹ * u ^ β := by
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hβ.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul] at h2
  have hβγ : β * γ ≤ α := by
    dsimp [β]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < γ + 1)]; nlinarith
  exact ((Real.rpow_le_rpow (by linarith [Real.log_nonneg hu])
    (by nlinarith [Real.one_le_rpow hu hβ.le] : 1 + Real.log u ≤ (1 + β⁻¹) * u ^ β) hγ).trans
    (le_of_eq (by rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hu_pos.le β),
      ← Real.rpow_mul hu_pos.le]))).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu hβγ) (by positivity))

private lemma rpow_log_add_two_le {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 < α) :
    ∃ C > 0, ∀ t : ℝ, 1 ≤ t → (Real.log (t + 2)) ^ γ ≤ C * t ^ α := by
  obtain ⟨C, hC, hbound⟩ := rpow_one_add_log_le hγ hα
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨(Real.log 3 + 1) ^ γ * C, by positivity, fun t ht ↦ ?_⟩
  have hlog : Real.log (t + 2) ≤ (Real.log 3 + 1) * (1 + Real.log t) :=
    (Real.log_le_log (by linarith) (by linarith : t + 2 ≤ 3 * t)).trans (by
      rw [Real.log_mul (by norm_num) (by linarith)]; nlinarith [Real.log_nonneg ht])
  exact (Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog hγ).trans (by
    rw [Real.mul_rpow (by linarith) (by linarith [Real.log_nonneg ht]), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbound t ht) (by positivity))

private lemma tsum_nat_rpow_neg_three_halves_tail {K : ℕ} (hK : 1 ≤ K) :
    Summable (fun n : ℕ ↦ if K ≤ n then ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ else 0) ∧
      ∑' n : ℕ, (if K ≤ n then ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ else 0) ≤ 6 / Real.sqrt (K : ℝ) := by
  have hsum : Summable (fun n : ℕ ↦ if K ≤ n then ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
      (Real.summable_nat_rpow_inv.mpr (by norm_num))
  refine ⟨hsum, hsum.tsum_le_of_sum_range_le fun N ↦ ?_⟩
  have hle_ico : ∑ n ∈ Finset.range N, (if K ≤ n then ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ else 0) ≤
      6 * (1 / Real.sqrt (K : ℝ) - 1 / Real.sqrt ((max K N : ℕ) : ℝ)) := by
    rw [← Finset.sum_filter, ← sum_Ico_sub_rev (fun n ↦ 1 / Real.sqrt (n : ℝ)) (le_max_left K N),
      Finset.mul_sum]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ by
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hn ⊢
      exact ⟨hn.2, lt_of_lt_of_le hn.1 (le_max_right _ _)⟩) (fun _ _ _ ↦ by positivity)).trans
      (Finset.sum_le_sum fun n hn ↦ ?_)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans hK (Finset.mem_Ico.mp hn).1
    have hs1 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hs2 : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
    have hs2_le : Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) :=
      (Real.sqrt_le_sqrt (by linarith : (n : ℝ) + 1 ≤ 2 ^ 2 * (n : ℝ))).trans
        (le_of_eq (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]))
    have hpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by linarith) (by norm_num)]; norm_num
    have hsub : 1 / Real.sqrt (n : ℝ) - 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) =
        1 / (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 1) *
          (Real.sqrt ((n : ℝ) + 1) + Real.sqrt (n : ℝ))) := by
      push_cast; field_simp [hs1.ne', hs2.ne']
      nlinarith [Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ n),
        Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ n + 1)]
    rw [hsub, ← one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), hpow]
    nlinarith [Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ n), mul_nonneg hs1.le hs2.le]
  exact hle_ico.trans (by
    have : 0 ≤ 1 / Real.sqrt ((max K N : ℕ) : ℝ) := by positivity
    linarith [show 6 * (1 / Real.sqrt (K : ℝ)) = 6 / Real.sqrt (K : ℝ) by ring])

private lemma tsum_int_even_of_zero {g : ℤ → ℝ} (hg0 : g 0 = 0) (hge : ∀ m, g (-m) = g m)
    (hs : Summable (fun n : ℕ ↦ g (n : ℤ))) :
    Summable g ∧ ∑' m : ℤ, g m = 2 * ∑' n : ℕ, g (n : ℤ) := by
  have hneg : Summable (fun n : ℕ ↦ g (-(n + 1 : ℤ))) :=
    ((summable_nat_add_iff 1).mpr hs).congr fun n ↦ by rw [← hge]; push_cast; rfl
  refine ⟨Summable.of_nat_of_neg_add_one hs hneg, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hs hneg, tsum_congr (fun n : ℕ ↦ show g (-(n + 1 : ℤ)) =
    g (((n + 1 : ℕ) : ℤ)) by rw [← hge]; push_cast; rfl),
    hs.tsum_eq_zero_add, Nat.cast_zero, hg0, zero_add, two_mul]

/-- The symmetric logarithmic-Cauchy weight $w_\delta(m) = (\log(e + |m|))^{2 + \delta} /
(1 + |m|)^2$ on $\mathbb{Z}$. -/
noncomputable def logCauchyWeight (δ : ℝ) (m : ℤ) : ℝ :=
  (Real.log (Real.exp 1 + |(m : ℝ)|)) ^ (2 + δ) / (1 + |(m : ℝ)|) ^ 2

/-- Definitional unfolding of `ProbabilityTheory.Kernel.logCauchyWeight`. -/
lemma logCauchyWeight_def (δ : ℝ) (m : ℤ) :
    logCauchyWeight δ m = (Real.log (Real.exp 1 + |(m : ℝ)|)) ^ (2 + δ) / (1 + |(m : ℝ)|) ^ 2 :=
  rfl

/-- Strict positivity of `logCauchyWeight δ m`. -/
lemma logCauchyWeight_pos (δ : ℝ) (m : ℤ) : 0 < logCauchyWeight δ m := by
  have := lt_of_lt_of_le zero_lt_one (one_le_log_exp_add (abs_nonneg (m : ℝ)))
  rw [logCauchyWeight_def]; positivity

/-- Nonnegativity of `logCauchyWeight δ m`. -/
lemma logCauchyWeight_nonneg (δ : ℝ) (m : ℤ) : 0 ≤ logCauchyWeight δ m :=
  (logCauchyWeight_pos δ m).le

/-- Symmetry of the logarithmic-Cauchy weight: $w_\delta(-m) = w_\delta(m)$. -/
@[simp, grind =]
lemma logCauchyWeight_symm (δ : ℝ) (m : ℤ) : logCauchyWeight δ (-m) = logCauchyWeight δ m := by
  simp [logCauchyWeight_def]

/-- Value at the origin: $w_\delta(0) = 1$. -/
@[simp, grind =]
lemma logCauchyWeight_zero (δ : ℝ) : logCauchyWeight δ 0 = 1 := by simp [logCauchyWeight_def]

/-- Tail decay bound for the logarithmic-Cauchy weight:
$\sum_{|m| > L} w_\delta(m) \le C (\log(e + L))^{2 + \delta} / L$ uniformly for $L \ge 1$. -/
theorem tsum_logCauchyWeight_gt_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ L : ℝ, 1 ≤ L →
      Summable (fun m : ℤ ↦ if L < |(m : ℝ)| then logCauchyWeight δ m else 0) ∧
      ∑' m : ℤ, (if L < |(m : ℝ)| then logCauchyWeight δ m else 0) ≤
        C * (Real.log (Real.exp 1 + L)) ^ (2 + δ) / L := by
  obtain ⟨C₀, hC₀, hlog⟩ :=
    rpow_one_add_log_le (show 0 ≤ 2 + δ by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨12 * C₀, by positivity, fun L hL ↦ ?_⟩
  let K : ℕ := ⌊L⌋₊ + 1
  have htail := tsum_nat_rpow_neg_three_halves_tail (K := K) (Nat.succ_pos _)
  have hiff : ∀ n : ℕ, K ≤ n ↔ L < (n : ℝ) := fun n ↦ by
    dsimp [K]; rw [Nat.add_one_le_iff, Nat.floor_lt (by linarith)]
  have hint := tsum_int_even_of_zero
    (g := fun m : ℤ ↦ if L < |(m : ℝ)| then (|(m : ℝ)| ^ (3 / 2 : ℝ))⁻¹ else 0)
    (by simp [show ¬ L < 0 by linarith]) (fun _ ↦ by simp) (htail.1.congr fun n ↦ by simp [hiff n])
  have hlogL : 1 ≤ Real.log (Real.exp 1 + L) := one_le_log_exp_add (by linarith)
  have hpt : ∀ m : ℤ, (if L < |(m : ℝ)| then logCauchyWeight δ m else 0) ≤
      C₀ * ((Real.log (Real.exp 1 + L)) ^ (2 + δ) / Real.sqrt L) *
        (if L < |(m : ℝ)| then (|(m : ℝ)| ^ (3 / 2 : ℝ))⁻¹ else 0) := fun m ↦ by
    split_ifs with hm
    · set t : ℝ := |(m : ℝ)|
      have hL_pos : 0 < L := by linarith
      have ht_pos : 0 < t := by linarith
      have hratio : 1 ≤ t / L := (one_le_div hL_pos).mpr hm.le
      have hlog_le : Real.log (Real.exp 1 + t) ≤
          Real.log (Real.exp 1 + L) * (1 + Real.log (t / L)) :=
        (Real.log_le_log (by positivity) (show Real.exp 1 + t ≤ (Real.exp 1 + L) * (t / L) by
          have := mul_div_cancel₀ t hL_pos.ne'; nlinarith [Real.exp_pos 1])).trans (by
            rw [Real.log_mul (by positivity) (by positivity)]; nlinarith [Real.log_nonneg hratio])
      have hnum : (Real.log (Real.exp 1 + t)) ^ (2 + δ) ≤
          (Real.log (Real.exp 1 + L)) ^ (2 + δ) * (C₀ * (t / L) ^ (1 / 2 : ℝ)) :=
        (Real.rpow_le_rpow (by linarith [one_le_log_exp_add ht_pos.le]) hlog_le (by linarith)).trans
          (by rw [Real.mul_rpow (by linarith) (by linarith [Real.log_nonneg hratio])]
              exact mul_le_mul_of_nonneg_left (hlog (t / L) hratio) (by positivity))
      have hsplit : (t / L) ^ (1 / 2 : ℝ) / t ^ 2 = (Real.sqrt L)⁻¹ * (t ^ (3 / 2 : ℝ))⁻¹ := by
        rw [Real.div_rpow ht_pos.le hL_pos.le, ← Real.sqrt_eq_rpow L, show t ^ (2 : ℕ) =
          t ^ (1 / 2 : ℝ) * t ^ (3 / 2 : ℝ) by rw [← Real.rpow_add ht_pos,
            show (1 / 2 : ℝ) + 3 / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]]
        field_simp [ht_pos.ne', (Real.sqrt_pos.mpr hL_pos).ne']
      rw [logCauchyWeight_def]
      refine (div_le_div₀ (by positivity) hnum (sq_pos_of_pos ht_pos) (by nlinarith)).trans ?_
      rw [show (Real.log (Real.exp 1 + L)) ^ (2 + δ) * (C₀ * (t / L) ^ (1 / 2 : ℝ)) / t ^ 2 =
        C₀ * (Real.log (Real.exp 1 + L)) ^ (2 + δ) * ((t / L) ^ (1 / 2 : ℝ) / t ^ 2) by ring,
        hsplit, div_eq_mul_inv]; exact le_of_eq (by ring)
    · simp
  have hsum : Summable (fun m : ℤ ↦ if L < |(m : ℝ)| then logCauchyWeight δ m else 0) :=
    Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> [exact logCauchyWeight_nonneg δ m; rfl])
      hpt (hint.1.mul_left _)
  refine ⟨hsum, ?_⟩
  have hle1 := hsum.tsum_le_tsum hpt (hint.1.mul_left _)
  rw [tsum_mul_left, hint.2, tsum_congr fun n : ℕ ↦ show
    (if L < |((n : ℤ) : ℝ)| then (|((n : ℤ) : ℝ)| ^ (3 / 2 : ℝ))⁻¹ else 0) =
      (if K ≤ n then ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ else 0) by simp [hiff n]] at hle1
  have hsqrt := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6)
    (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (show L ≤ (K : ℝ) by
      dsimp [K]; push_cast; exact (Nat.lt_floor_add_one L).le))
  exact hle1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (htail.2.trans hsqrt)
    (by norm_num)) (by positivity)).trans (le_of_eq (by
      field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < L)).ne', (by linarith : (L : ℝ) ≠ 0)]
      rw [Real.sq_sqrt (by linarith)]; ring)))

/-- Summability of the logarithmic-Cauchy weight on $\mathbb{Z}$ for $\delta > 0$. -/
theorem summable_logCauchyWeight {δ : ℝ} (hδ : 0 < δ) : Summable (logCauchyWeight δ) := by
  obtain ⟨_, _, htail⟩ := tsum_logCauchyWeight_gt_le hδ
  have h2 : Summable (fun m : ℤ ↦ if |(m : ℝ)| ≤ 1 then logCauchyWeight δ m else 0) :=
    summable_of_ne_finset_zero (s := Finset.Icc (-1 : ℤ) 1) fun m hm ↦ by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hm
      exact ite_eq_right (not_le.mpr (hm.elim
        (fun h ↦ lt_of_lt_of_le (by exact_mod_cast (show (1 : ℤ) < -m by omega)) (neg_le_abs _))
        (fun h ↦ lt_of_lt_of_le (by exact_mod_cast h) (le_abs_self _))))
  exact ((htail 1 le_rfl).1.add h2).congr fun m ↦ by
    by_cases hm : 1 < |(m : ℝ)| <;> simp [hm, not_le.mpr, le_of_not_gt]

/-- Truncated second-moment bound for the logarithmic-Cauchy weight:
$\sum_{|m| \le L} m^2 w_\delta(m) \le 3 L (\log(e + L))^{2 + \delta}$ for all $L \ge 1$. -/
theorem sum_sq_mul_logCauchyWeight_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ L : ℝ, 1 ≤ L →
      ∑ m ∈ Finset.Icc (-⌊L⌋) ⌊L⌋, (m : ℝ) ^ 2 * logCauchyWeight δ m ≤
        C * L * (Real.log (Real.exp 1 + L)) ^ (2 + δ) := by
  refine ⟨3, by norm_num, fun L hL ↦ ?_⟩
  have hlogL := lt_of_lt_of_le zero_lt_one (one_le_log_exp_add (by linarith : 0 ≤ L))
  refine (Finset.sum_le_sum fun m hm ↦ ?_).trans (by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using card_Icc_floor_le 0 hL) (by positivity))
  have hmem := Finset.mem_Icc.mp hm
  have habs : |(m : ℝ)| ≤ L := abs_le.mpr
    ⟨(neg_le_neg (Int.floor_le L)).trans (by exact_mod_cast hmem.1),
      (by exact_mod_cast hmem.2 : (m : ℝ) ≤ (⌊L⌋ : ℝ)).trans (Int.floor_le L)⟩
  have hlog := Real.rpow_le_rpow (by linarith [one_le_log_exp_add (abs_nonneg (m : ℝ))])
    (Real.log_le_log (by positivity) (by linarith : Real.exp 1 + |(m : ℝ)| ≤ Real.exp 1 + L))
    (by linarith : 0 ≤ 2 + δ)
  rw [logCauchyWeight_def, ← mul_div_assoc, mul_div_right_comm]
  exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans
    (mul_le_of_le_one_left (by positivity) (by
      rw [div_le_one (by positivity), ← sq_abs (m : ℝ)]; nlinarith [abs_nonneg (m : ℝ)]))

private lemma tsum_logCauchyWeight_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < ∑' m : ℤ, logCauchyWeight δ m :=
  lt_of_lt_of_le (logCauchyWeight_pos δ 0)
    ((summable_logCauchyWeight hδ).le_tsum 0 fun _ _ ↦ logCauchyWeight_nonneg δ _)

/-- Row PMF of the canonical symmetric logarithmic-Cauchy walk on $\mathbb{Z}$. -/
noncomputable def logCauchyPMF (δ : ℝ) (hδ : 0 < δ) (x : ℤ) : PMF ℤ :=
  ⟨fun y ↦ ENNReal.ofReal (logCauchyWeight δ (x - y) / ∑' m : ℤ, logCauchyWeight δ m), by
    set Z : ℝ := ∑' m : ℤ, logCauchyWeight δ m; have hZ : 0 < Z := tsum_logCauchyWeight_pos hδ
    have hsum : Summable (fun y : ℤ ↦ logCauchyWeight δ (x - y) / Z) :=
      ((summable_logCauchyWeight hδ).comp_injective (Equiv.subLeft x).injective).div_const Z
    refine CompleteLattice.summable.hasSum_iff.mpr ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ div_nonneg (logCauchyWeight_nonneg δ _) hZ.le)
      hsum, tsum_div_const, show (∑' y : ℤ, logCauchyWeight δ (x - y)) = Z from
      (Equiv.subLeft x).tsum_eq (logCauchyWeight δ), div_self hZ.ne', ENNReal.ofReal_one]⟩

/-- Definitional evaluation of `logCauchyPMF`. -/
@[simp, grind =]
lemma logCauchyPMF_apply (δ : ℝ) (hδ : 0 < δ) (x y : ℤ) :
    logCauchyPMF δ hδ x y =
      ENNReal.ofReal (logCauchyWeight δ (x - y) / ∑' m : ℤ, logCauchyWeight δ m) := rfl

/-- Canonical normalized symmetric logarithmic-Cauchy Markov kernel on $\mathbb{Z}$. -/
noncomputable def logCauchyIntKernel (δ : ℝ) (hδ : 0 < δ) : Kernel ℤ ℤ :=
  Kernel.ofPMF (logCauchyPMF δ hδ)

/-- Definitional unfolding of `ProbabilityTheory.Kernel.logCauchyIntKernel`. -/
lemma logCauchyIntKernel_def (δ : ℝ) (hδ : 0 < δ) :
    logCauchyIntKernel δ hδ = Kernel.ofPMF (logCauchyPMF δ hδ) := rfl

/-- `logCauchyIntKernel δ hδ` is a Markov kernel on $\mathbb{Z}$. -/
instance instIsMarkovKernelLogCauchyIntKernel (δ : ℝ) (hδ : 0 < δ) :
    IsMarkovKernel (logCauchyIntKernel δ hδ) := inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

/-- Explicit transition probability of `logCauchyIntKernel δ hδ`. -/
@[simp, grind =]
theorem transProb_logCauchyIntKernel (δ : ℝ) (hδ : 0 < δ) (x y : ℤ) :
    (logCauchyIntKernel δ hδ).transProb x y =
      logCauchyWeight δ (x - y) / ∑' m : ℤ, logCauchyWeight δ m := by
  rw [transProb_def, logCauchyIntKernel_def, Kernel.ofPMF_apply_singleton, logCauchyPMF_apply,
    ENNReal.toReal_ofReal (div_nonneg (logCauchyWeight_nonneg δ _)
      (tsum_logCauchyWeight_pos hδ).le)]

/-- Symmetry of `logCauchyIntKernel δ hδ`. -/
theorem transProb_logCauchyIntKernel_symm (δ : ℝ) (hδ : 0 < δ) (x y : ℤ) :
    (logCauchyIntKernel δ hδ).transProb x y = (logCauchyIntKernel δ hδ).transProb y x := by
  rw [transProb_logCauchyIntKernel, transProb_logCauchyIntKernel, ← neg_sub y x,
    logCauchyWeight_symm]

/-- Exact two-sided weight comparison for `logCauchyIntKernel δ hδ` with constant
$Z_\delta^{-1} = (\sum_{m \in \mathbb{Z}} w_\delta(m))^{-1} > 0$. -/
theorem transProb_logCauchyIntKernel_bounds (δ : ℝ) (hδ : 0 < δ) :
    let c := (∑' m : ℤ, logCauchyWeight δ m)⁻¹
    0 < c ∧ ∀ x y : ℤ,
      c * logCauchyWeight δ (x - y) ≤ (logCauchyIntKernel δ hδ).transProb x y ∧
      (logCauchyIntKernel δ hδ).transProb x y ≤ c * logCauchyWeight δ (x - y) := by
  refine ⟨inv_pos.mpr (tsum_logCauchyWeight_pos hδ), fun x y ↦ ?_⟩
  rw [transProb_logCauchyIntKernel, div_eq_inv_mul]; exact ⟨le_rfl, le_rfl⟩

end WeightAndKernel

/-! ### 2. Logarithmic Nash inequality and on-diagonal upper bound -/

section UpperBound

private lemma sum_abs_image_le (f : ℤ →₀ ℝ) (s : Finset ℤ) {g : ℤ → ℤ} (hg : Function.Injective g) :
    ∑ y ∈ s, |f (g y)| ≤ weightedL1Norm (fun _ ↦ 1) f := by
  rw [← Finset.sum_image (f := fun z : ℤ ↦ |f z|) fun _ _ _ _ h ↦ hg h]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left (s₂ := f.support))
    fun _ _ _ ↦ abs_nonneg _).trans ?_
  simpa [one_mul] using (weightedL1Norm_eq_sum_of_subset (fun _ ↦ 1)
    Finset.subset_union_right (f := f) (s := s.image g ∪ f.support)).symm.le

private lemma localAvg_sq_sum_le (f : ℤ →₀ ℝ) (T S : Finset ℤ) {c : ℝ}
    (hc : (S.card : ℝ) = c) (hc_pos : 0 < c) :
    ∑ x ∈ T, ((1 / c) * ∑ u ∈ S, f (x + u)) ^ 2 ≤ (weightedL1Norm (fun _ ↦ 1) f) ^ 2 / c := by
  set L1 : ℝ := weightedL1Norm (fun _ ↦ 1) f
  have hpt : ∀ x : ℤ, |(1 / c) * ∑ u ∈ S, f (x + u)| ≤ L1 / c := fun x ↦ by
    rw [abs_mul, abs_of_pos (by positivity), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (sum_abs_image_le f S (add_right_injective x))) hc_pos.le
  have hl1 : ∑ x ∈ T, |(1 / c) * ∑ u ∈ S, f (x + u)| ≤ L1 := calc
    ∑ x ∈ T, |(1 / c) * ∑ u ∈ S, f (x + u)| ≤ (1 / c) * ∑ x ∈ T, ∑ u ∈ S, |f (x + u)| := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ ↦ by
            rw [abs_mul, abs_of_pos (by positivity)]
            exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / c) * (c * L1) := mul_le_mul_of_nonneg_left (by
          rw [Finset.sum_comm]
          exact (Finset.sum_le_sum fun u _ ↦ sum_abs_image_le f T (add_left_injective u)).trans
            (by rw [Finset.sum_const, nsmul_eq_mul, hc])) (by positivity)
    _ = L1 := by field_simp [hc_pos.ne']
  calc ∑ x ∈ T, ((1 / c) * ∑ u ∈ S, f (x + u)) ^ 2
      ≤ (L1 / c) * ∑ x ∈ T, |(1 / c) * ∑ u ∈ S, f (x + u)| := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ ↦ by
          rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right (hpt x) (abs_nonneg _)
    _ ≤ (L1 / c) * L1 := mul_le_mul_of_nonneg_left hl1
        (div_nonneg (weightedL1Norm_nonneg (fun _ ↦ zero_le_one) f) hc_pos.le)
    _ = L1 ^ 2 / c := by ring

section LogCauchyUpper

variable {κ : Kernel ℤ ℤ} [IsMarkovKernel κ]
  (hsym : ∀ x y : ℤ, κ.transProb x y = κ.transProb y x)
  {C₃ δ : ℝ} (hC₃ : 0 < C₃) (hδ : 0 < δ)
  (hlower : ∀ x y : ℤ, C₃ * logCauchyWeight δ (x - y) ≤ κ.transProb x y)
include hsym hC₃ hδ hlower

/-- One-dimensional local-average logarithmic Nash inequality for any symmetric Markov kernel on
$\mathbb{Z}$ bounded below by $C_3 w_\delta(x - y)$. -/
theorem logNash_of_logCauchy_lower :
    ∃ c > 0, ∀ f : ℤ →₀ ℝ, f ≠ 0 →
      weightedL2NormSq (fun _ ↦ 1) f ≤ 1 * (weightedL1Norm (fun _ ↦ 1) f) ^ 2 →
      c * ((weightedL2NormSq (fun _ ↦ 1) f) ^ 2 / (weightedL1Norm (fun _ ↦ 1) f) ^ 2) *
          (Real.log (2 + 1 * (weightedL1Norm (fun _ ↦ 1) f) ^ 2 /
            weightedL2NormSq (fun _ ↦ 1) f)) ^ (2 + δ) ≤
        κ.weightedDirichletEnergy (fun _ ↦ 1) f := by
  have hrev : ∀ x y : ℤ, (1 : ℝ) * κ.transProb x y = (1 : ℝ) * κ.transProb y x :=
    fun x y ↦ by simp [hsym x y]
  refine ⟨C₃ / 360, by positivity, fun f hf hle ↦ ?_⟩
  set L1 : ℝ := weightedL1Norm (fun _ ↦ 1) f; set L2 : ℝ := weightedL2NormSq (fun _ ↦ 1) f
  set E : ℝ := κ.weightedDirichletEnergy (fun _ ↦ 1) f
  have hl1 : 0 < L1 := weightedL1Norm_pos (fun _ ↦ zero_lt_one) hf
  have hl2 : 0 < L2 := weightedL2NormSq_pos (fun _ ↦ zero_lt_one) hf
  have hE_nn : 0 ≤ E := weightedDirichletEnergy_nonneg (fun _ ↦ zero_le_one) hrev f
  have h1_le : 1 ≤ L1 ^ 2 / L2 := (one_le_div hl2).mpr (by linarith)
  let R : ℕ := ⌈4 * (L1 ^ 2 / L2)⌉₊
  have hR_ge : 4 * (L1 ^ 2 / L2) ≤ (R : ℝ) := Nat.le_ceil _
  have hR_le : (R : ℝ) ≤ 5 * (L1 ^ 2 / L2) := by
    linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * (L1 ^ 2 / L2) by positivity)]
  let S : Finset ℤ := Finset.Icc (R : ℤ) (2 * (R : ℤ))
  have hScard : (S.card : ℝ) = (R : ℝ) + 1 := by
    dsimp [S]; rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast
    ring
  let M_s : ℤ := ((f.support.sup fun x ↦ x.natAbs : ℕ) : ℤ) + 2 * (R : ℤ)
  let T : Finset ℤ := Finset.Icc (-M_s) M_s
  let T' : Finset ℤ := Finset.Icc (-(M_s + 2 * (R : ℤ))) (M_s + 2 * (R : ℤ))
  have hf_sub_T : f.support ⊆ T := fun x hx ↦ Finset.mem_Icc.mpr (abs_le.mp (by
    have := Int.ofNat_le.mpr (Finset.le_sup (f := fun y : ℤ ↦ y.natAbs) hx)
    have := Int.abs_eq_natAbs x; omega))
  let fR : ℤ → ℝ := fun x ↦ (1 / ((R : ℝ) + 1)) * ∑ u ∈ S, f (x + u)
  have hfR_L2 : ∑ x ∈ T, (fR x) ^ 2 ≤ L1 ^ 2 / ((R : ℝ) + 1) :=
    localAvg_sq_sum_le f T S hScard (by linarith)
  have hlogR : 0 < Real.log ((R : ℝ) + 2) := Real.log_pos (by linarith)
  have hdiff_L2 : ∑ x ∈ T, (f x - fR x) ^ 2 ≤
      (18 / C₃) * ((R : ℝ) / (Real.log ((R : ℝ) + 2)) ^ (2 + δ)) * E := by
    let wMin : ℝ := C₃ * (Real.log ((R : ℝ) + 2)) ^ (2 + δ) / (9 * (R : ℝ) ^ 2)
    have hwMin_pos : 0 < wMin := by positivity
    have hwMin_le : ∀ x : ℤ, ∀ u ∈ S, wMin ≤ κ.transProb x (x + u) := fun x u hu ↦ by
      have hu_lo : (R : ℝ) ≤ (u : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hu).1
      have hu_hi : (u : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hu).2
      have habs_u : |(u : ℝ)| = (u : ℝ) := abs_of_nonneg (by linarith)
      have hw : (Real.log ((R : ℝ) + 2)) ^ (2 + δ) / (9 * (R : ℝ) ^ 2) ≤
          logCauchyWeight δ (x - (x + u)) := by
        rw [show x - (x + u) = -u by ring, logCauchyWeight_symm, logCauchyWeight_def]
        exact div_le_div₀ (Real.rpow_nonneg (by linarith [one_le_log_exp_add (abs_nonneg (u : ℝ))])
          _) (Real.rpow_le_rpow hlogR.le (Real.log_le_log (by linarith)
            (by linarith [Real.add_one_le_exp (1 : ℝ)])) (by linarith))
          (by positivity : 0 < (1 + |(u : ℝ)|) ^ 2) (by nlinarith)
      exact (le_of_eq (by dsimp [wMin]; ring)).trans
        ((mul_le_mul_of_nonneg_left hw hC₃.le).trans (hlower x (x + u)))
    have hdir : wMin * ∑ x ∈ T, ∑ u ∈ S, (f x - f (x + u)) ^ 2 ≤ 2 * E := by
      have h12 : wMin * ∑ x ∈ T, ∑ u ∈ S, (f x - f (x + u)) ^ 2 ≤
          ∑ x ∈ T', ∑ y ∈ T', (1 : ℝ) * κ.transProb x y * (f x - f y) ^ 2 := by
        rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun x hx ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) (by omega))
            fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              mul_nonneg (mul_nonneg zero_le_one (transProb_nonneg ..)) (sq_nonneg _))
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun u hu ↦
          mul_le_mul_of_nonneg_right (hwMin_le x u hu) (sq_nonneg _)).trans ?_
        rw [← Finset.sum_image (f := fun y : ℤ ↦ κ.transProb x y * (f x - f y) ^ 2)
          (g := fun u : ℤ ↦ x + u) (fun _ _ _ _ h ↦ add_left_cancel h)]
        have himg : S.image (fun u : ℤ ↦ x + u) ⊆ T' := fun y hy ↦ by
          rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
          have := Finset.mem_Icc.mp hx; have := Finset.mem_Icc.mp hu
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg himg
          fun _ _ _ ↦ mul_nonneg (transProb_nonneg ..) (sq_nonneg _)).trans (le_of_eq (by simp))
      linarith [half_sum_sq_sub_le_weightedDirichletEnergy (κ := κ) (fun _ ↦ zero_le_one) hrev f T']
    have hpt_sq : ∑ x ∈ T, (f x - fR x) ^ 2 ≤
        (1 / ((R : ℝ) + 1)) * ∑ x ∈ T, ∑ u ∈ S, (f x - f (x + u)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
      have hsub : f x - fR x = (1 / ((R : ℝ) + 1)) * ∑ u ∈ S, (f x - f (x + u)) := by
        dsimp [fR]; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hScard]
        field_simp [(by linarith : (R : ℝ) + 1 ≠ 0)]
      have hcs := sq_sum_le_card_mul_sum_sq' S (fun u ↦ f x - f (x + u))
      rw [hScard] at hcs; rw [hsub, mul_pow]
      exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans
        (le_of_eq (by field_simp [(by linarith : (R : ℝ) + 1 ≠ 0)]))
    calc ∑ x ∈ T, (f x - fR x) ^ 2
        ≤ (1 / ((R : ℝ) + 1)) * ((2 * E) / wMin) := hpt_sq.trans (mul_le_mul_of_nonneg_left
            ((le_div_iff₀ hwMin_pos).mpr (by linarith)) (by positivity))
      _ = (18 / C₃) * (((R : ℝ) ^ 2 / ((R : ℝ) + 1)) / (Real.log ((R : ℝ) + 2)) ^ (2 + δ)) * E := by
            dsimp [wMin]; field_simp [hC₃.ne', (by linarith : (R : ℝ) + 1 ≠ 0),
              (by positivity : (Real.log ((R : ℝ) + 2)) ^ (2 + δ) ≠ 0)]; ring
      _ ≤ (18 / C₃) * ((R : ℝ) / (Real.log ((R : ℝ) + 2)) ^ (2 + δ)) * E :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (by rw [div_le_iff₀ (by linarith)]; nlinarith) (by positivity)) (by positivity)) hE_nn
  have hL2_split : L2 ≤ 2 * (L1 ^ 2 / ((R : ℝ) + 1)) +
      (36 / C₃) * ((R : ℝ) / (Real.log ((R : ℝ) + 2)) ^ (2 + δ)) * E := by
    have hsum2 : L2 ≤ 2 * ∑ x ∈ T, (fR x) ^ 2 + 2 * ∑ x ∈ T, (f x - fR x) ^ 2 := by
      rw [show L2 = ∑ x ∈ T, (f x) ^ 2 by
        simpa [L2] using weightedL2NormSq_eq_sum_of_subset (fun _ ↦ 1) hf_sub_T]
      exact (Finset.sum_le_sum fun x _ ↦ (by nlinarith [sq_nonneg (f x - 2 * fR x)] :
        (f x) ^ 2 ≤ 2 * (fR x) ^ 2 + 2 * (f x - fR x) ^ 2)).trans (by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
    linarith [show 2 * (18 / C₃ * ((R : ℝ) / (Real.log ((R : ℝ) + 2)) ^ (2 + δ)) * E) =
      36 / C₃ * ((R : ℝ) / (Real.log ((R : ℝ) + 2)) ^ (2 + δ)) * E by ring]
  have hfirst : 2 * (L1 ^ 2 / ((R : ℝ) + 1)) ≤ L2 / 2 := by
    rw [show 2 * (L1 ^ 2 / ((R : ℝ) + 1)) = (2 * L1 ^ 2) / ((R : ℝ) + 1) by ring,
      div_le_div_iff₀ (by linarith) (by norm_num)]
    have := mul_le_mul_of_nonneg_right hR_ge hl2.le
    rw [show 4 * (L1 ^ 2 / L2) * L2 = 4 * L1 ^ 2 by field_simp [hl2.ne']] at this; nlinarith
  have harg : 2 + 1 * L1 ^ 2 / L2 = 2 + L1 ^ 2 / L2 := by ring
  set P : ℝ := (Real.log (2 + 1 * L1 ^ 2 / L2)) ^ (2 + δ)
  have hP_pos : 0 < P := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hmid : L2 / 2 ≤ (180 / C₃) * ((L1 ^ 2 / L2) / P) * E := by
    have hP_le : P ≤ (Real.log ((R : ℝ) + 2)) ^ (2 + δ) := Real.rpow_le_rpow
      (Real.log_nonneg (by linarith)) (Real.log_le_log (by linarith) (by linarith)) (by linarith)
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div₀ (by positivity) hR_le hP_pos hP_le) (by positivity : 0 ≤ 36 / C₃)) hE_nn
    linarith [show (36 / C₃) * (5 * (L1 ^ 2 / L2) / P) * E =
      (180 / C₃) * ((L1 ^ 2 / L2) / P) * E by ring]
  have := mul_le_mul_of_nonneg_left hmid (by positivity : 0 ≤ (C₃ / 180) * (L2 / L1 ^ 2) * P)
  rw [show (C₃ / 180) * (L2 / L1 ^ 2) * P * ((180 / C₃) * ((L1 ^ 2 / L2) / P) * E) = E by
    field_simp [hC₃.ne', hl1.ne', hl2.ne', hP_pos.ne']] at this
  linarith [show (C₃ / 180) * (L2 / L1 ^ 2) * P * (L2 / 2) =
    (C₃ / 360) * (L2 ^ 2 / L1 ^ 2) * P by ring]

/-- On-diagonal upper bound $p_n(x, x) \le C_2 / (n (\log(n + 1))^{2 + \delta})$ for any symmetric
Markov kernel on $\mathbb{Z}$ bounded below by $C_3 w_\delta(x - y)$. -/
theorem exists_transProbPow_diag_le_of_logCauchy_lower :
    ∃ C₂ > 0, ∀ x : ℤ, ∀ n : ℕ, 1 ≤ n →
      κ.transProbPow n x x ≤ C₂ / ((n : ℝ) * (Real.log ((n : ℝ) + 1)) ^ (2 + δ)) := by
  obtain ⟨c, hc, hnash⟩ := logNash_of_logCauchy_lower hsym hC₃ hδ hlower
  obtain ⟨C₂, hC₂, hbound⟩ := transProbPow_diag_le_of_logNash (κ := κ) (π := fun _ ↦ 1)
    (c := c) (γ := 2 + δ) (M := 1) hc (by linarith) zero_lt_one (fun _ ↦ by norm_num)
    (fun x y ↦ by simp [hsym x y]) hnash
  exact ⟨C₂, hC₂, fun x n hn ↦ by simpa using hbound x n hn⟩

/-- Uniform even-step diagonal upper bound for the doubly lazy kernel
`κ.stdLazyKernel.stdLazyKernel` valid for all $k \in \mathbb{N}$ (including $k = 0$). -/
theorem exists_transProbPow_doubleLazy_diag_le_of_logCauchy_lower :
    ∃ C_Q > 0, ∀ x : ℤ, ∀ k : ℕ,
      κ.stdLazyKernel.stdLazyKernel.transProbPow (2 * k) x x ≤
        C_Q / (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2)) ^ (2 + δ)) := by
  obtain ⟨c, hc, hnash⟩ := logNash_of_logCauchy_lower hsym hC₃ hδ hlower
  obtain ⟨C₁, hC₁, hlazy⟩ := transProbPow_stdLazyKernel_diag_le_of_logNash
    (κ := κ.stdLazyKernel) (π := fun _ ↦ 1) (c := c / 2) (γ := 2 + δ) (M := 1)
    (by positivity) (by linarith) zero_lt_one (fun _ ↦ by norm_num)
    (transProb_stdLazyKernel_reversible (fun x y ↦ by simp [hsym x y]))
    (fun f hf hle ↦ by rw [weightedDirichletEnergy_stdLazyKernel]; linarith [hnash f hf hle])
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max ((Real.log 2) ^ (2 + δ)) (2 * (2 : ℝ) ^ (2 + δ) * C₁),
    lt_of_lt_of_le (by positivity) (le_max_left _ _), fun x k ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [mul_zero, Nat.cast_zero, zero_add, one_mul]
    exact (transProbPow_le_one ..).trans ((le_of_eq (div_self (by positivity)).symm).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hlog_k : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
    have hlog_k2 : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith)
    have hpow_le : (Real.log ((k : ℝ) + 2)) ^ (2 + δ) ≤
        (2 : ℝ) ^ (2 + δ) * (Real.log ((k : ℝ) + 1)) ^ (2 + δ) := by
      simpa using rpow_log_le_mul_of_le_pow (k := 2) (by linarith) (by linarith) (by linarith)
        (by nlinarith : (k : ℝ) + 2 ≤ ((k : ℝ) + 1) ^ 2)
    have hden_le : ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2)) ^ (2 + δ) ≤
        (2 * (2 : ℝ) ^ (2 + δ)) * ((k : ℝ) * (Real.log ((k : ℝ) + 1)) ^ (2 + δ)) := by
      linarith [mul_le_mul (show (k : ℝ) + 1 ≤ 2 * (k : ℝ) by linarith) hpow_le
        (by positivity) (by positivity)]
    exact ((show κ.stdLazyKernel.stdLazyKernel.transProbPow (2 * k) x x ≤
        C₁ / ((k : ℝ) * (Real.log ((k : ℝ) + 1)) ^ (2 + δ)) by simpa using hlazy x k hk1).trans
      (le_of_eq (by field_simp [(by positivity : (2 : ℝ) ^ (2 + δ) ≠ 0), hk_pos.ne',
        (by positivity : (Real.log ((k : ℝ) + 1)) ^ (2 + δ) ≠ 0)]))).trans
      ((div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))

end LogCauchyUpper

end UpperBound

/-! ### 3. Fixed-interval Davies truncation and matching on-diagonal lower bound -/

section LowerBound

private lemma sq_sum_mul_le_of_subMarkov (I : Finset ℤ) {K : ℤ → ℤ → ℝ}
    (hK_nn : ∀ u ∈ I, ∀ v ∈ I, 0 ≤ K u v) (hK_sym : ∀ u ∈ I, ∀ v ∈ I, K u v = K v u)
    (hK_row : ∀ u ∈ I, ∑ v ∈ I, K u v ≤ 1) (a : ℤ → ℝ) {v : ℤ} (hv : v ∈ I) :
    (∑ u ∈ I, K u v * a u) ^ 2 ≤ ∑ u ∈ I, K u v * (a u) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I (fun u ↦ Real.sqrt (K u v))
    (fun u ↦ Real.sqrt (K u v) * a u)
  have hL : ∑ u ∈ I, Real.sqrt (K u v) * (Real.sqrt (K u v) * a u) = ∑ u ∈ I, K u v * a u :=
    Finset.sum_congr rfl fun u hu ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hK_nn u hu v hv)]
  have hR : ∑ u ∈ I, (Real.sqrt (K u v) * a u) ^ 2 = ∑ u ∈ I, K u v * (a u) ^ 2 :=
    Finset.sum_congr rfl fun u hu ↦ by rw [mul_pow, Real.sq_sqrt (hK_nn u hu v hv)]
  rw [hL, hR] at hcs
  exact hcs.trans (mul_le_of_le_one_left
    (Finset.sum_nonneg fun u hu ↦ mul_nonneg (hK_nn u hu v hv) (sq_nonneg _))
    ((Finset.sum_congr rfl fun u hu ↦ by
      rw [Real.sq_sqrt (hK_nn u hu v hv), hK_sym u hu v hv]).le.trans (hK_row v hv)))

/-- One-step weighted-$\ell^2$ Davies inequality for a symmetric sub-Markov matrix $K$ on a
finite set $I \subset \mathbb{Z}$ under the $\frac{3}{4}$-lazy update
$g'(v) = \frac{3}{4} g(v) + \frac{1}{4} \sum_{u \in I} g(u) K(u, v)$. -/
theorem weighted_l2_step_le (I : Finset ℤ) {K : ℤ → ℤ → ℝ}
    (hK_nn : ∀ u ∈ I, ∀ v ∈ I, 0 ≤ K u v) (hK_sym : ∀ u ∈ I, ∀ v ∈ I, K u v = K v u)
    (hK_row : ∀ u ∈ I, ∑ v ∈ I, K u v ≤ 1) (φ g : ℤ → ℝ) :
    let g' : ℤ → ℝ := fun v ↦ (3 / 4 : ℝ) * g v + (1 / 4 : ℝ) * ∑ u ∈ I, g u * K u v
    ∑ v ∈ I, (φ v) ^ 2 * (g' v) ^ 2 - ∑ v ∈ I, (φ v) ^ 2 * (g v) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ u ∈ I, ∑ v ∈ I, K u v * (φ u - φ v) ^ 2 * (g u) ^ 2 := by
  intro g'
  let h : ℤ → ℝ := fun u ↦ φ u * g u
  let k : ℤ → ℝ := fun v ↦ ∑ u ∈ I, K u v * h u
  let z : ℤ → ℝ := fun v ↦ ∑ u ∈ I, K u v * ((φ v - φ u) * g u)
  set A : ℝ := ∑ v ∈ I, (h v) ^ 2
  set D : ℝ := ∑ u ∈ I, ∑ v ∈ I, K u v * (φ u - φ v) ^ 2 * (g u) ^ 2
  have hsum_pt : ∑ v ∈ I, (φ v) ^ 2 * (g' v) ^ 2 ≤ (3 / 4 : ℝ) * A + (1 / 4 : ℝ) * ∑ v ∈ I,
      (k v) ^ 2 + (1 / 2 : ℝ) * ∑ v ∈ I, h v * z v + (1 / 12 : ℝ) * ∑ v ∈ I, (z v) ^ 2 := by
    have hpt : ∀ v ∈ I, (φ v) ^ 2 * (g' v) ^ 2 ≤ (3 / 4 : ℝ) * (h v) ^ 2 + (1 / 4 : ℝ) * (k v) ^ 2
        + (1 / 2 : ℝ) * (h v * z v) + (1 / 12 : ℝ) * (z v) ^ 2 := fun v _ ↦ by
      have hsum : ∑ u ∈ I, K u v * (φ u * g u) + ∑ u ∈ I, K u v * ((φ v - φ u) * g u) =
          φ v * ∑ u ∈ I, g u * K u v := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hdec : φ v * g' v = (3 / 4 : ℝ) * h v + (1 / 4 : ℝ) * k v + (1 / 4 : ℝ) * z v := by
        dsimp [g', h, k, z]; linarith
      rw [show (φ v) ^ 2 * (g' v) ^ 2 = (φ v * g' v) ^ 2 by ring, hdec]
      nlinarith [sq_nonneg (3 * (h v - k v) + z v)]
    refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  have hk_sum : ∑ v ∈ I, (k v) ^ 2 ≤ A :=
    (Finset.sum_le_sum fun v hv ↦ sq_sum_mul_le_of_subMarkov I hK_nn hK_sym hK_row h hv).trans
      ((le_of_eq (by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
        (Finset.sum_mul ..).symm)).trans ((Finset.sum_le_sum fun u hu ↦
          mul_le_mul_of_nonneg_right (hK_row u hu) (sq_nonneg _)).trans (by simp [A])))
  have hz_sum : ∑ v ∈ I, (z v) ^ 2 ≤ D :=
    (Finset.sum_le_sum fun v hv ↦
      sq_sum_mul_le_of_subMarkov I hK_nn hK_sym hK_row (fun u ↦ (φ v - φ u) * g u) hv).trans
      (le_of_eq (by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring))
  have hcross : ∑ v ∈ I, h v * z v ≤ (1 / 2 : ℝ) * D := by
    have h1 : ∑ v ∈ I, h v * z v =
        ∑ u ∈ I, ∑ v ∈ I, K u v * (φ v * (φ v - φ u)) * (g u * g v) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ ↦ by
        dsimp [h, z]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : ∑ v ∈ I, h v * z v =
        ∑ u ∈ I, ∑ v ∈ I, K u v * (φ u * (φ u - φ v)) * (g u * g v) := by
      rw [h1, Finset.sum_comm]; exact Finset.sum_congr rfl fun u hu ↦
        Finset.sum_congr rfl fun v hv ↦ by rw [hK_sym v hv u hu]; ring
    have hsym_id : 2 * ∑ v ∈ I, h v * z v =
        ∑ u ∈ I, ∑ v ∈ I, K u v * (φ u - φ v) ^ 2 * (g u * g v) := by
      have hadd := congrArg₂ (· + ·) h1 h2; rw [← two_mul, ← Finset.sum_add_distrib] at hadd
      exact hadd.trans (Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hswap : ∑ u ∈ I, ∑ v ∈ I, K u v * (φ u - φ v) ^ 2 * (g v) ^ 2 = D := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u hu ↦
        Finset.sum_congr rfl fun v hv ↦ by rw [hK_sym v hv u hu]; ring
    have hpw : ∑ u ∈ I, ∑ v ∈ I, K u v * (φ u - φ v) ^ 2 * (g u * g v) ≤
        ∑ u ∈ I, ∑ v ∈ I, ((1 / 2 : ℝ) * (K u v * (φ u - φ v) ^ 2 * (g u) ^ 2) +
          (1 / 2 : ℝ) * (K u v * (φ u - φ v) ^ 2 * (g v) ^ 2)) :=
      Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ by
        have := mul_le_mul_of_nonneg_left (show g u * g v ≤ ((g u) ^ 2 + (g v) ^ 2) / 2 by
          nlinarith [sq_nonneg (g u - g v)]) (mul_nonneg (hK_nn u hu v hv) (sq_nonneg (φ u - φ v)))
        linarith
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hpw; rw [hswap] at hpw
    have : ∑ u ∈ I, ∑ v ∈ I, K u v * (φ u - φ v) ^ 2 * (g u * g v) ≤
        (1 / 2 : ℝ) * D + (1 / 2 : ℝ) * D := hpw
    linarith
  have hA_eq : ∑ v ∈ I, (φ v) ^ 2 * (g v) ^ 2 = A :=
    Finset.sum_congr rfl fun _ _ ↦ by dsimp [h]; ring
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun u hu ↦ Finset.sum_nonneg fun v hv ↦
    mul_nonneg (mul_nonneg (hK_nn u hu v hv) (sq_nonneg _)) (sq_nonneg _)
  linarith

private lemma sum_inv_sqrt_succ_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / Real.sqrt ((k : ℝ) + 1)) ≤ 2 * Real.sqrt (n : ℝ) := calc
  ∑ k ∈ Finset.range n, (1 / Real.sqrt ((k : ℝ) + 1))
      ≤ ∑ k ∈ Finset.range n, (2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ))) :=
        Finset.sum_le_sum fun k _ ↦ by
          have hpos : 0 < Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ) :=
            add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_nonneg _)
          have hdiff : Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ) =
              1 / (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) := by
            rw [eq_div_iff hpos.ne']
            nlinarith [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ k + 1),
              Real.mul_self_sqrt (Nat.cast_nonneg k)]
          push_cast; rw [hdiff, mul_one_div,
            div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) hpos]
          linarith [Real.sqrt_le_sqrt (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)]
  _ = 2 * Real.sqrt (n : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ Real.sqrt (k : ℝ)) n]; simp

private lemma sum_inv_sq_tail_le (I : Finset ℤ) (x : ℤ) {B : ℝ} (hB : 1 ≤ B) :
    ∑ u ∈ I.filter (fun u : ℤ ↦ B < |(u : ℝ) - (x : ℝ)|),
      (|(u : ℝ) - (x : ℝ)| ^ 2)⁻¹ ≤ 4 / B := by
  let S_out : Finset ℤ := I.filter (fun u : ℤ ↦ B < |(u : ℝ) - (x : ℝ)|)
  let K : ℕ := ⌊B⌋₊ + 1
  let N : ℕ := max K (S_out.sup (fun u : ℤ ↦ (u - x).natAbs) + 1)
  have hico : ∑ r ∈ Finset.Ico K N, ((r : ℝ) ^ 2)⁻¹ ≤ 2 / B := by
    have h1 : ∑ r ∈ Finset.Ico K N, ((r : ℝ) ^ 2)⁻¹ ≤
        2 * (1 / (K : ℝ) - 1 / (N : ℝ)) := by
      rw [← sum_Ico_sub_rev (fun r ↦ 1 / (r : ℝ)) (show K ≤ N from le_max_left _ _),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast le_trans (Nat.succ_pos _) (Finset.mem_Ico.mp hr).1
      push_cast; rw [show 2 * (1 / (r : ℝ) - 1 / ((r : ℝ) + 1)) = 2 / ((r : ℝ) * ((r : ℝ) + 1)) by
        field_simp [(by linarith : (r : ℝ) ≠ 0), (by linarith : (r : ℝ) + 1 ≠ 0)]; ring, ← one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h1' : 2 * (1 / (K : ℝ) - 1 / (N : ℝ)) ≤ 2 / (K : ℝ) :=
      (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by norm_num)).trans
        (le_of_eq (by ring))
    exact (h1.trans h1').trans
      (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by
        dsimp [K]; push_cast; exact (Nat.lt_floor_add_one B).le))
  have hside : ∀ (s : Finset ℤ), s ⊆ S_out → Set.InjOn (fun u : ℤ ↦ (u - x).natAbs) s →
      ∑ u ∈ s, (|(u : ℝ) - (x : ℝ)| ^ 2)⁻¹ ≤ 2 / B := fun s hs hinj ↦ by
    have habs : ∀ u : ℤ, |(u : ℝ) - (x : ℝ)| = ((u - x).natAbs : ℝ) := fun u ↦ by
      rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    refine ((Finset.sum_congr rfl fun u _ ↦ by rw [habs u]).le.trans
      (by rw [← Finset.sum_image (f := fun r : ℕ ↦ ((r : ℝ) ^ 2)⁻¹) hinj]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ by
            rcases Finset.mem_image.mp hr with ⟨u, hu, rfl⟩
            refine Finset.mem_Ico.mpr ⟨?_, lt_of_lt_of_le (Nat.lt_succ_of_le
              (Finset.le_sup (f := fun v : ℤ ↦ (v - x).natAbs) (hs hu))) (le_max_right _ _)⟩
            dsimp [K]; rw [Nat.add_one_le_iff, Nat.floor_lt (by linarith), ← habs u]
            exact (Finset.mem_filter.mp (hs hu)).2) fun _ _ _ ↦ by positivity)).trans hico
  rw [← Finset.sum_filter_add_sum_filter_not S_out (fun u : ℤ ↦ x ≤ u)]
  have hpos := hside (S_out.filter (fun u : ℤ ↦ x ≤ u)) (Finset.filter_subset _ _) fun u hu v hv h ↦
    by dsimp only at h; have := (Finset.mem_filter.mp hu).2; have := (Finset.mem_filter.mp hv).2
       omega
  have hneg := hside (S_out.filter (fun u : ℤ ↦ ¬ x ≤ u)) (Finset.filter_subset _ _)
    fun u hu v hv h ↦ by
      dsimp only at h; have := (Finset.mem_filter.mp hu).2; have := (Finset.mem_filter.mp hv).2
      omega
  exact (add_le_add hpos hneg).trans (le_of_eq (by ring))

private lemma transProbPow_doubleLazy_succ (κ : Kernel ℤ ℤ) [IsMarkovKernel κ] (k : ℕ) (x v : ℤ) :
    κ.stdLazyKernel.stdLazyKernel.transProbPow (k + 1) x v =
      (3 / 4 : ℝ) * κ.stdLazyKernel.stdLazyKernel.transProbPow k x v +
        (1 / 4 : ℝ) * ∑' u, κ.stdLazyKernel.stdLazyKernel.transProbPow k x u * κ.transProb u v := by
  set Q := κ.stdLazyKernel.stdLazyKernel
  rw [transProbPow_add]
  have h1 : Summable (fun u : ℤ ↦ if u = v then (3 / 4 : ℝ) * Q.transProbPow k x v else 0) :=
    summable_of_ne_finset_zero (s := {v}) fun u hu ↦ ite_eq_right (Finset.mem_singleton.not.mp hu)
  have h2 : Summable (fun u : ℤ ↦ Q.transProbPow k x u * κ.transProb u v) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (transProbPow_nonneg ..) (transProb_nonneg ..))
      (fun _ ↦ mul_le_of_le_one_right (transProbPow_nonneg ..) (transProb_le_one ..))
      (summable_transProbPow Q k x)
  have hsplit : (fun u : ℤ ↦ Q.transProbPow k x u * Q.transProbPow 1 u v) =
      fun u ↦ (if u = v then (3 / 4 : ℝ) * Q.transProbPow k x v else 0) +
        (1 / 4 : ℝ) * (Q.transProbPow k x u * κ.transProb u v) := funext fun u ↦ by
    rw [transProbPow_one, transProb_stdLazyKernel, transProb_stdLazyKernel]
    by_cases huv : u = v <;> [subst huv; skip] <;> [simp only [↓reduceIte];
      simp only [huv, ↓reduceIte, zero_add]] <;> ring
  rw [hsplit, h1.tsum_add (h2.mul_left (1 / 4)), tsum_ite_eq, tsum_mul_left]

private lemma davies_sum_log_denom_le {δ C_logq : ℝ} (hδ : 0 < δ) (hC_logq : 0 < C_logq)
    (hlogq_bd : ∀ t : ℝ, 1 ≤ t → (Real.log (t + 2)) ^ (2 + δ) ≤ C_logq * t ^ (1 / 4 : ℝ))
    {n : ℕ} (hn : 1 ≤ n) :
    let ℓ_n : ℝ := Real.log ((n : ℝ) + 2)
    ∑ k ∈ Finset.range n,
      Real.sqrt (n : ℝ) * ℓ_n ^ (2 * (2 + δ)) /
        (Real.sqrt ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2)) ^ (2 + δ)) ≤
      (2 * C_logq / (Real.log 2) ^ (2 + δ) + 2 * (2 : ℝ) ^ (2 + δ)) *
        ((n : ℝ) * ℓ_n ^ (2 + δ)) := by
  intro ℓ_n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hℓ_ge1 : 1 ≤ ℓ_n := one_le_log_add_two hn1
  have hpow2 : ℓ_n ^ (2 * (2 + δ)) = ℓ_n ^ (2 + δ) * ℓ_n ^ (2 + δ) := by
    rw [← Real.rpow_add (by linarith), two_mul]
  let C_log2 : ℝ := (Real.log 2) ^ (2 + δ)
  have hC_log2 : 0 < C_log2 := Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _
  let m : ℕ := Nat.sqrt n
  set term : ℕ → ℝ := fun k ↦ Real.sqrt (n : ℝ) * ℓ_n ^ (2 * (2 + δ)) /
    (Real.sqrt ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2)) ^ (2 + δ))
  rw [show Finset.range n = Finset.range m ∪ Finset.Ico m n by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      have := Nat.sqrt_le_self n; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)]
  have hsmall : ∑ k ∈ Finset.range m, term k ≤
      (2 * C_logq / C_log2) * ((n : ℝ) * ℓ_n ^ (2 + δ)) := by
    have h1 : ∑ k ∈ Finset.range m, term k ≤ (Real.sqrt (n : ℝ) * ℓ_n ^ (2 * (2 + δ)) / C_log2) *
        ∑ k ∈ Finset.range m, (1 / Real.sqrt ((k : ℝ) + 1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [show Real.sqrt (n : ℝ) * ℓ_n ^ (2 * (2 + δ)) / C_log2 * (1 / Real.sqrt ((k : ℝ) + 1)) =
        Real.sqrt (n : ℝ) * ℓ_n ^ (2 * (2 + δ)) / (Real.sqrt ((k : ℝ) + 1) * C_log2) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Real.log_pos (by norm_num)).le (Real.log_le_log (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) k])) (by linarith)) (Real.sqrt_nonneg _))
    have hsqrt_m : Real.sqrt (m : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      (Real.sqrt_le_sqrt ((Real.le_sqrt (Nat.cast_nonneg m) hn_pos.le).mpr
        (by rw [sq]; exact_mod_cast Nat.sqrt_le n))).trans (le_of_eq (by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; norm_num))
    refine (h1.trans (mul_le_mul_of_nonneg_left (sum_inv_sqrt_succ_le m) (by positivity))).trans ?_
    rw [hpow2]
    exact (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hlogq_bd (n : ℝ) hn1) (by positivity)) (Real.sqrt_nonneg _))
      hC_log2.le) (mul_le_mul_of_nonneg_left hsqrt_m (by norm_num)) (by positivity)
      (by positivity)).trans (le_of_eq (by
        have hprod : Real.sqrt (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) :=
          by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
        rw [show Real.sqrt (n : ℝ) * (ℓ_n ^ (2 + δ) * (C_logq * (n : ℝ) ^ (1 / 4 : ℝ))) / C_log2 *
          (2 * (n : ℝ) ^ (1 / 4 : ℝ)) = (2 * C_logq / C_log2) *
          ((Real.sqrt (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) *
            ℓ_n ^ (2 + δ)) by ring, hprod]))
  have hlarge : ∑ k ∈ Finset.Ico m n, term k ≤
      (2 * (2 : ℝ) ^ (2 + δ)) * ((n : ℝ) * ℓ_n ^ (2 + δ)) := by
    have h1 : ∑ k ∈ Finset.Ico m n, term k ≤
        ((2 : ℝ) ^ (2 + δ) * Real.sqrt (n : ℝ) * ℓ_n ^ (2 + δ)) *
          ∑ k ∈ Finset.Ico m n, (1 / Real.sqrt ((k : ℝ) + 1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkm : m ≤ k := (Finset.mem_Ico.mp hk).1
      have hsq : (n : ℝ) + 2 ≤ ((k : ℝ) + 2) ^ 2 := by
        have := Nat.lt_succ_sqrt n; exact_mod_cast (show n + 2 ≤ (k + 2) ^ 2 by nlinarith)
      have hpow_half : (1 / 2 : ℝ) ^ (2 + δ) * ℓ_n ^ (2 + δ) ≤
          (Real.log ((k : ℝ) + 2)) ^ (2 + δ) := by
        rw [← Real.mul_rpow (by norm_num) (by linarith)]
        exact Real.rpow_le_rpow (by positivity) (by
          have := (Real.log_le_log (by linarith) hsq).trans (by rw [Real.log_pow, Nat.cast_ofNat])
          linarith) (by linarith)
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hpow_half (Real.sqrt_nonneg _))).trans (le_of_eq ?_)
      rw [hpow2]; field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < (k : ℝ) + 1)).ne',
        (by positivity : ℓ_n ^ (2 + δ) ≠ 0), (by positivity : (1 / 2 : ℝ) ^ (2 + δ) ≠ 0)]
      rw [mul_comm, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have hico_le : ∑ k ∈ Finset.Ico m n, (1 / Real.sqrt ((k : ℝ) + 1)) ≤ 2 * Real.sqrt (n : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
        fun _ _ _ ↦ by positivity).trans (sum_inv_sqrt_succ_le n)
    exact (h1.trans (mul_le_mul_of_nonneg_left hico_le (by positivity))).trans (le_of_eq (by
      rw [show (2 : ℝ) ^ (2 + δ) * Real.sqrt (n : ℝ) * ℓ_n ^ (2 + δ) * (2 * Real.sqrt (n : ℝ)) =
        (2 * (2 : ℝ) ^ (2 + δ)) * ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * ℓ_n ^ (2 + δ)) by ring,
        Real.mul_self_sqrt hn_pos.le]))
  linarith

private noncomputable def daviesTruncK (κ : Kernel ℤ ℤ) (I : Finset ℤ) (L : ℝ) (u v : ℤ) : ℝ :=
  if u ∈ I ∧ v ∈ I ∧ |(u : ℝ) - (v : ℝ)| ≤ L then κ.transProb u v else 0

private lemma daviesTruncK_nonneg (κ : Kernel ℤ ℤ) (I : Finset ℤ) (L : ℝ) (u v : ℤ) :
    0 ≤ daviesTruncK κ I L u v := by
  dsimp [daviesTruncK]; split_ifs <;> [exact transProb_nonneg ..; exact le_rfl]

private lemma daviesTruncK_symm {κ : Kernel ℤ ℤ}
    (hsym : ∀ u v : ℤ, κ.transProb u v = κ.transProb v u) (I : Finset ℤ) (L : ℝ) (u v : ℤ) :
    daviesTruncK κ I L u v = daviesTruncK κ I L v u := by
  dsimp [daviesTruncK]; have habs : |(u : ℝ) - (v : ℝ)| = |(v : ℝ) - (u : ℝ)| := abs_sub_comm ..
  by_cases h : u ∈ I ∧ v ∈ I ∧ |(u : ℝ) - (v : ℝ)| ≤ L
  · rw [ite_eq_left h, ite_eq_left ⟨h.2.1, h.1, habs ▸ h.2.2⟩, hsym u v]
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h ⟨h'.2.1, h'.1, habs.symm ▸ h'.2.2⟩]

private lemma daviesTruncK_row_le (κ : Kernel ℤ ℤ) [IsMarkovKernel κ] (I : Finset ℤ) (L : ℝ)
    (u : ℤ) : ∑ v ∈ I, daviesTruncK κ I L u v ≤ 1 :=
  (Finset.sum_le_sum fun _ _ ↦ by
    dsimp [daviesTruncK]; split_ifs <;> [exact le_rfl; exact transProb_nonneg ..]).trans
    (((summable_transProb κ u).sum_le_tsum I fun _ _ ↦ transProb_nonneg ..).trans
      (transProb_tsum_eq_one κ u).le)

private lemma abs_sub_le_ceil_of_le {u v : ℤ} {a b : ℝ} (h1 : |(u : ℝ) - (v : ℝ)| ≤ a)
    (h2 : a ≤ b) : |v - u| ≤ (⌈b⌉₊ : ℤ) := by
  have hreal : |(v : ℝ) - (u : ℝ)| ≤ ((⌈b⌉₊ : ℤ) : ℝ) := by
    rw [abs_sub_comm]; exact h1.trans (h2.trans (by exact_mod_cast Nat.le_ceil b))
  exact_mod_cast (show ((|v - u| : ℤ) : ℝ) ≤ ((⌈b⌉₊ : ℤ) : ℝ) by simpa [Int.cast_abs] using hreal)

private lemma davies_trunc_tail_loss {κ : Kernel ℤ ℤ} [IsMarkovKernel κ] {C₄ δ L C_tail : ℝ}
    (hC₄ : 0 < C₄) (hub : ∀ u v : ℤ, κ.transProb u v ≤ C₄ * logCauchyWeight δ (u - v))
    (htail : Summable (fun m : ℤ ↦ if L < |(m : ℝ)| then logCauchyWeight δ m else 0) ∧
      ∑' m : ℤ, (if L < |(m : ℝ)| then logCauchyWeight δ m else 0) ≤
        C_tail * (Real.log (Real.exp 1 + L)) ^ (2 + δ) / L)
    (I : Finset ℤ) {u : ℤ} (hu : u ∈ I) (hin : ∀ v : ℤ, |(u : ℝ) - (v : ℝ)| ≤ L → v ∈ I) :
    1 - ∑ v ∈ I, daviesTruncK κ I L u v ≤
      C₄ * (C_tail * (Real.log (Real.exp 1 + L)) ^ (2 + δ) / L) := by
  have hs1 : Summable (fun v : ℤ ↦ daviesTruncK κ I L u v) :=
    summable_of_ne_finset_zero (s := I) fun v hv ↦ ite_eq_right fun h ↦ hv h.2.1
  have hs2 : Summable (fun v : ℤ ↦ if L < |(u : ℝ) - (v : ℝ)| then κ.transProb u v else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> [exact transProb_nonneg ..; exact le_rfl])
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact transProb_nonneg ..]) (summable_transProb κ u)
  have hcomp : 1 - ∑ v ∈ I, daviesTruncK κ I L u v =
      ∑' v : ℤ, (if L < |(u : ℝ) - (v : ℝ)| then κ.transProb u v else 0) := by
    have hadd : ∑' v : ℤ, κ.transProb u v =
        (∑' v : ℤ, daviesTruncK κ I L u v) +
          ∑' v : ℤ, (if L < |(u : ℝ) - (v : ℝ)| then κ.transProb u v else 0) := by
      rw [← hs1.tsum_add hs2]; exact tsum_congr fun v ↦ by
        by_cases hle : |(u : ℝ) - (v : ℝ)| ≤ L
        · simp [daviesTruncK, hu, hin v hle, hle, not_lt.mpr hle]
        · simp [daviesTruncK, hle, lt_of_not_ge hle]
    rw [tsum_eq_sum (s := I) (f := fun v ↦ daviesTruncK κ I L u v)
      (fun v hv ↦ ite_eq_right fun h ↦ hv h.2.1)] at hadd
    linarith [transProb_tsum_eq_one κ u]
  rw [hcomp]
  refine (le_trans ?_ (mul_le_mul_of_nonneg_left htail.2 hC₄.le))
  rw [← (Equiv.subLeft u).tsum_eq (fun m ↦ if L < |(m : ℝ)| then logCauchyWeight δ m else 0),
    ← tsum_mul_left]
  refine hs2.tsum_le_tsum (fun v ↦ ?_)
    ((htail.1.comp_injective (Equiv.subLeft u).injective).mul_left C₄)
  have heq : |(u : ℝ) - (v : ℝ)| = |(((Equiv.subLeft u v : ℤ) : ℝ))| := by
    simp [Equiv.subLeft, Int.cast_sub]
  by_cases hlt : L < |(u : ℝ) - (v : ℝ)|
  · rw [ite_eq_left hlt, ite_eq_left (heq ▸ hlt)]; exact hub u v
  · rw [ite_eq_right hlt, ite_eq_right (heq ▸ hlt), mul_zero]

private lemma davies_trunc_inner_moment {κ : Kernel ℤ ℤ} {C₄ δ L C_mom : ℝ}
    (hC₄ : 0 < C₄) (hub : ∀ u v : ℤ, κ.transProb u v ≤ C₄ * logCauchyWeight δ (u - v))
    (hmom : ∑ m ∈ Finset.Icc (-⌊L⌋) ⌊L⌋, (m : ℝ) ^ 2 * logCauchyWeight δ m ≤
      C_mom * L * (Real.log (Real.exp 1 + L)) ^ (2 + δ))
    (I : Finset ℤ) (x u : ℤ) :
    ∑ v ∈ I, daviesTruncK κ I L u v * (|(u : ℝ) - (x : ℝ)| - |(v : ℝ) - (x : ℝ)|) ^ 2 ≤
      C₄ * C_mom * L * (Real.log (Real.exp 1 + L)) ^ (2 + δ) := by
  have hsub : ∑ v ∈ I, daviesTruncK κ I L u v * (|(u : ℝ) - (x : ℝ)| - |(v : ℝ) - (x : ℝ)|) ^ 2 =
      ∑ v ∈ I.filter (fun v : ℤ ↦ |(u : ℝ) - (v : ℝ)| ≤ L),
        daviesTruncK κ I L u v * (|(u : ℝ) - (x : ℝ)| - |(v : ℝ) - (x : ℝ)|) ^ 2 :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun v hv hnot ↦ by
      rw [daviesTruncK, ite_eq_right fun h ↦ hnot (Finset.mem_filter.mpr ⟨hv, h.2.2⟩),
        zero_mul]).symm
  have h1 : ∑ v ∈ I, daviesTruncK κ I L u v * (|(u : ℝ) - (x : ℝ)| - |(v : ℝ) - (x : ℝ)|) ^ 2 ≤
      C₄ * ∑ v ∈ I.filter (fun v : ℤ ↦ |(u : ℝ) - (v : ℝ)| ≤ L),
        ((u : ℝ) - (v : ℝ)) ^ 2 * logCauchyWeight δ (u - v) := by
    rw [hsub, Finset.mul_sum]; refine Finset.sum_le_sum fun v _ ↦ ?_
    have hlip : (|(u : ℝ) - (x : ℝ)| - |(v : ℝ) - (x : ℝ)|) ^ 2 ≤ ((u : ℝ) - (v : ℝ)) ^ 2 := by
      have habs : abs (|(u : ℝ) - (x : ℝ)| - |(v : ℝ) - (x : ℝ)|) ≤ |(u : ℝ) - (v : ℝ)| := by
        simpa [sub_sub_sub_cancel_right] using
          abs_abs_sub_abs_le_abs_sub ((u : ℝ) - (x : ℝ)) ((v : ℝ) - (x : ℝ))
      rw [← sq_abs (|(u : ℝ) - (x : ℝ)| - |(v : ℝ) - (x : ℝ)|), ← sq_abs ((u : ℝ) - (v : ℝ))]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hle_p : daviesTruncK κ I L u v ≤ C₄ * logCauchyWeight δ (u - v) := by
      dsimp [daviesTruncK]; split_ifs <;> [exact hub u v; exact mul_nonneg hC₄.le
        (logCauchyWeight_nonneg δ _)]
    linarith [mul_le_mul hle_p hlip (sq_nonneg _) (mul_nonneg hC₄.le (logCauchyWeight_nonneg δ _))]
  have h2 : ∑ v ∈ I.filter (fun v : ℤ ↦ |(u : ℝ) - (v : ℝ)| ≤ L),
        ((u : ℝ) - (v : ℝ)) ^ 2 * logCauchyWeight δ (u - v) ≤
      ∑ m ∈ Finset.Icc (-⌊L⌋) ⌊L⌋, (m : ℝ) ^ 2 * logCauchyWeight δ m := by
    rw [Finset.sum_congr rfl fun v _ ↦ by rw [← Int.cast_sub],
      ← Finset.sum_image (f := fun m : ℤ ↦ (m : ℝ) ^ 2 * logCauchyWeight δ m)
        (g := fun v : ℤ ↦ u - v) (fun _ _ _ _ h ↦ sub_right_injective h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_)
      (fun _ _ _ ↦ mul_nonneg (sq_nonneg _) (logCauchyWeight_nonneg δ _))
    rcases Finset.mem_image.mp hm with ⟨v, hv, rfl⟩
    exact Finset.mem_Icc.mpr (abs_le.mp (Int.le_floor.mpr (by
      simpa [Int.cast_abs] using (Finset.mem_filter.mp hv).2)))
  exact (h1.trans (mul_le_mul_of_nonneg_left (h2.trans hmom) hC₄.le)).trans (le_of_eq (by ring))

private lemma davies_scale_constants {C₄ C_tail δ : ℝ} (hC₄ : 0 < C₄) (hC_tail : 0 < C_tail)
    (hδ : 0 < δ) :
    ∃ (M C_L : ℝ), 1 ≤ M ∧ 0 < C_L ∧ C₄ * C_tail * (C_L / M) ≤ 1 / 2 ∧
      ∀ n : ℕ, 1 ≤ n → ∀ k < n,
        (Real.log (Real.exp 1 + M * Real.sqrt ((n : ℝ) * ((k : ℝ) + 1)) *
          (Real.log ((n : ℝ) + 2)) ^ (2 + δ))) ^ (2 + δ) ≤
          C_L * (Real.log ((n : ℝ) + 2)) ^ (2 + δ) := by
  obtain ⟨C_log1, hC_log1, hlog1_bd⟩ := rpow_log_add_two_le (show 0 ≤ 2 + δ by linarith) zero_lt_one
  obtain ⟨C_half, hC_half, hhalf_bd⟩ :=
    rpow_one_add_log_le (show 0 ≤ 2 + δ by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
  let A : ℝ := Real.log (3 + C_log1) + 2
  have hA_ge2 : 2 ≤ A := by
    dsimp [A]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 3 + C_log1 by linarith)]
  let M : ℝ := max 1 ((2 * C₄ * C_tail * A ^ (2 + δ) * C_half) ^ 2)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM1
  refine ⟨M, (A + Real.log M) ^ (2 + δ), hM1, Real.rpow_pos_of_pos (by linarith) _, ?_, ?_⟩
  · have hAM : (A + Real.log M) ^ (2 + δ) ≤ A ^ (2 + δ) * (C_half * Real.sqrt M) :=
      (Real.rpow_le_rpow (by linarith) (by nlinarith : A + Real.log M ≤ A * (1 + Real.log M))
        (by linarith)).trans (by
          rw [Real.mul_rpow (by linarith) (by linarith), Real.sqrt_eq_rpow]
          exact mul_le_mul_of_nonneg_left (hhalf_bd M hM1) (by positivity))
    have hsqrtM : 2 * C₄ * C_tail * A ^ (2 + δ) * C_half ≤ Real.sqrt M := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * C₄ * C_tail * A ^ (2 + δ) * C_half)]
      exact Real.sqrt_le_sqrt (le_max_right _ _)
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_right hsqrtM (Real.sqrt_nonneg M)
    rw [Real.mul_self_sqrt (by linarith)] at hmul
    nlinarith [mul_le_mul_of_nonneg_left hAM (by positivity : 0 ≤ 2 * C₄ * C_tail)]
  · intro n hn k hk
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hℓ_ge1 : 1 ≤ Real.log ((n : ℝ) + 2) := one_le_log_add_two hn1
    set Lk : ℝ := M * Real.sqrt ((n : ℝ) * ((k : ℝ) + 1)) * (Real.log ((n : ℝ) + 2)) ^ (2 + δ)
    have hLk_le : Lk ≤ M * (n : ℝ) * (C_log1 * (n : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (by
        have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk
        nlinarith : (n : ℝ) * ((k : ℝ) + 1) ≤ (n : ℝ) * (n : ℝ))).trans
        (by rw [Real.sqrt_mul_self (by linarith)])) (by linarith))
        (by simpa [Real.rpow_one] using hlog1_bd (n : ℝ) hn1) (by positivity) (by positivity)
    have hLk_ub : Real.exp 1 + Lk ≤ (3 + C_log1) * M * ((n : ℝ) + 2) ^ 2 := by
      have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have : 3 ≤ 3 * M * ((n : ℝ) + 2) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left
        (show (n : ℝ) * (n : ℝ) ≤ ((n : ℝ) + 2) ^ 2 by nlinarith) (by positivity : 0 ≤ C_log1 * M)
      linarith
    have hlog_ub : Real.log (Real.exp 1 + Lk) ≤ (A + Real.log M) * Real.log ((n : ℝ) + 2) :=
      (Real.log_le_log (by linarith [Real.exp_pos 1, show 0 ≤ Lk by positivity]) hLk_ub).trans (by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by linarith), Real.log_pow, Nat.cast_ofNat]
        dsimp [A]; nlinarith)
    exact (Real.rpow_le_rpow (zero_le_one.trans (one_le_log_exp_add (by positivity))) hlog_ub
      (by linarith)).trans (le_of_eq (Real.mul_rpow (by linarith) (by linarith)))

private noncomputable def daviesIter (I : Finset ℤ) (K : ℕ → ℤ → ℤ → ℝ) (x : ℤ) : ℕ → ℤ → ℝ
  | 0, u => if u = x then 1 else 0
  | k + 1, v => (3 / 4 : ℝ) * daviesIter I K x k v +
      (1 / 4 : ℝ) * ∑ u ∈ I, daviesIter I K x k u * K k u v

private lemma daviesIter_basic {κ : Kernel ℤ ℤ} [IsMarkovKernel κ]
    (I : Finset ℤ) (L : ℕ → ℝ) (x : ℤ) (n : ℕ) (hL_mono : ∀ {j k}, j ≤ k → L j ≤ L k) :
    let K : ℕ → ℤ → ℤ → ℝ := fun k ↦ daviesTruncK κ I (L k)
    (∀ k u, 0 ≤ daviesIter I K x k u) ∧
    (∀ k u, daviesIter I K x k u ≤ κ.stdLazyKernel.stdLazyKernel.transProbPow k x u) ∧
    (∀ k ≤ n, ∀ u : ℤ, daviesIter I K x k u ≠ 0 → |u - x| ≤ (k : ℤ) * (⌈L n⌉₊ : ℤ)) := by
  intro K; set Q := κ.stdLazyKernel.stdLazyKernel
  have hnn : ∀ k u, 0 ≤ daviesIter I K x k u := fun k ↦ by
    induction k with
    | zero => intro u; simp only [daviesIter]; split_ifs <;> norm_num
    | succ k ih =>
      intro v; simp only [daviesIter]
      exact add_nonneg (mul_nonneg (by norm_num) (ih v))
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦
          mul_nonneg (ih u) (daviesTruncK_nonneg κ I (L k) u v)))
  have hle : ∀ k u, daviesIter I K x k u ≤ Q.transProbPow k x u := fun k ↦ by
    induction k with
    | zero => intro u; simp only [daviesIter, transProbPow_zero]; by_cases h : u = x <;>
        simp [h, Ne.symm]
    | succ k ih =>
      intro v; simp only [daviesIter]; rw [transProbPow_doubleLazy_succ]
      have hsumm : Summable (fun u : ℤ ↦ Q.transProbPow k x u * κ.transProb u v) :=
        Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (transProbPow_nonneg ..) (transProb_nonneg ..))
          (fun _ ↦ mul_le_of_le_one_right (transProbPow_nonneg ..) (transProb_le_one ..))
          (summable_transProbPow Q k x)
      have hsum_le : ∑ u ∈ I, daviesIter I K x k u * K k u v ≤
          ∑' u : ℤ, Q.transProbPow k x u * κ.transProb u v :=
        (Finset.sum_le_sum fun u _ ↦ mul_le_mul (ih u)
          (by dsimp [K, daviesTruncK]; split_ifs <;> [exact le_rfl; exact transProb_nonneg ..])
          (daviesTruncK_nonneg κ I (L k) u v) (transProbPow_nonneg ..)).trans
          (hsumm.sum_le_tsum I fun _ _ ↦ mul_nonneg (transProbPow_nonneg ..) (transProb_nonneg ..))
      linarith [ih v]
  refine ⟨hnn, hle, fun k ↦ ?_⟩
  induction k with
  | zero => intro _ u hu; simp only [daviesIter] at hu
            have hux : u = x := by by_contra hne; exact hu (ite_eq_right hne)
            subst hux; simp
  | succ k ih =>
    intro hk v hv; simp only [daviesIter] at hv
    rcases eq_or_ne (daviesIter I K x k v) 0 with hkv | hkv
    · rw [hkv, mul_zero, zero_add] at hv
      obtain ⟨u, _, hu_term⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (show ∑ u ∈ I, daviesIter I K x k u * K k u v ≠ 0 from fun h0 ↦ hv (by rw [h0, mul_zero]))
      have hcond : u ∈ I ∧ v ∈ I ∧ |(u : ℝ) - (v : ℝ)| ≤ L k := by
        by_contra hc; exact right_ne_zero_of_mul hu_term (ite_eq_right hc)
      have huv := abs_sub_le_ceil_of_le hcond.2.2 (hL_mono (show k ≤ n by omega))
      have htri : |v - x| ≤ |v - u| + |u - x| := by
        simpa [sub_add_sub_cancel] using abs_add_le (v - u) (u - x)
      have hux := ih (by omega) u (left_ne_zero_of_mul hu_term); push_cast; linarith
    · exact (ih (by omega) v hkv).trans (by
        have : (0 : ℤ) ≤ (⌈L n⌉₊ : ℤ) := Nat.cast_nonneg _; push_cast; nlinarith)

private lemma transProbPow_self_mul_le {κ : Kernel ℤ ℤ} [IsMarkovKernel κ] (m n : ℕ) (x : ℤ) :
    κ.transProbPow m x x * κ.transProbPow n x x ≤ κ.transProbPow (m + n) x x := by
  rw [transProbPow_add]
  exact (summable_transProbPow_mul κ m n x x).le_tsum x fun _ _ ↦
    mul_nonneg (transProbPow_nonneg ..) (transProbPow_nonneg ..)

private lemma sum_sq_le_transProbPow_two_mul {Q : Kernel ℤ ℤ} [IsMarkovKernel Q]
    (hrev : ∀ u v : ℤ, (1 : ℝ) * Q.transProb u v = (1 : ℝ) * Q.transProb v u)
    (I : Finset ℤ) (k : ℕ) (x : ℤ) {g : ℤ → ℝ}
    (hg : ∀ u ∈ I, 0 ≤ g u ∧ g u ≤ Q.transProbPow k x u) :
    ∑ u ∈ I, (g u) ^ 2 ≤ Q.transProbPow (2 * k) x x := by
  have hdiag := transProbPow_two_mul_self_div (κ := Q) (π := fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) hrev k x
  simp only [div_one, one_mul] at hdiag
  exact (Finset.sum_le_sum fun u hu ↦ pow_le_pow_left₀ (hg u hu).1 (hg u hu).2 2).trans
    ((hdiag.1.sum_le_tsum I fun _ _ ↦ sq_nonneg _).trans hdiag.2.symm.le)

section TwoSided

variable {κ : Kernel ℤ ℤ} [IsMarkovKernel κ]
  (hsym : ∀ x y : ℤ, κ.transProb x y = κ.transProb y x)
  {C₃ C₄ δ : ℝ} (hC₃ : 0 < C₃) (hC₄ : 0 < C₄) (hδ : 0 < δ)
  (hbounds : ∀ x y : ℤ,
    C₃ * logCauchyWeight δ (x - y) ≤ κ.transProb x y ∧
    κ.transProb x y ≤ C₄ * logCauchyWeight δ (x - y))
include hsym hC₃ hC₄ hδ hbounds

omit hsym hC₃ hδ in
private lemma daviesIter_mass_ge {C_tail M C_L : ℝ} (hC_tail : 0 < C_tail) (hM1 : 1 ≤ M)
    (hM_kill : C₄ * C_tail * (C_L / M) ≤ 1 / 2)
    (htail_bd : ∀ L : ℝ, 1 ≤ L →
      Summable (fun m : ℤ ↦ if L < |(m : ℝ)| then logCauchyWeight δ m else 0) ∧
      ∑' m : ℤ, (if L < |(m : ℝ)| then logCauchyWeight δ m else 0) ≤
        C_tail * (Real.log (Real.exp 1 + L)) ^ (2 + δ) / L)
    {x : ℤ} {n : ℕ} (hn : 1 ≤ n) {L : ℕ → ℝ}
    (hL_eq : ∀ k, L k = M * Real.sqrt ((n : ℝ) * ((k : ℝ) + 1)) *
      (Real.log ((n : ℝ) + 2)) ^ (2 + δ))
    (hL_ge1 : ∀ k, 1 ≤ L k) (hL_mono : ∀ {j k}, j ≤ k → L j ≤ L k)
    (hlog_Lk : ∀ k < n, (Real.log (Real.exp 1 + L k)) ^ (2 + δ) ≤
      C_L * (Real.log ((n : ℝ) + 2)) ^ (2 + δ)) :
    let I : Finset ℤ := Finset.Icc (x - (n : ℤ) * ((⌈L n⌉₊ : ℤ) + 1))
      (x + (n : ℤ) * ((⌈L n⌉₊ : ℤ) + 1))
    (3 / 4 : ℝ) ≤ ∑ u ∈ I, daviesIter I (fun k ↦ daviesTruncK κ I (L k)) x n u := by
  intro I; set Q := κ.stdLazyKernel.stdLazyKernel
  set K : ℕ → ℤ → ℤ → ℝ := fun k ↦ daviesTruncK κ I (L k)
  set h := daviesIter I K x
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hℓ_ge1 : 1 ≤ Real.log ((n : ℝ) + 2) := one_le_log_add_two (by exact_mod_cast hn)
  obtain ⟨hh_nn, hh_le_Q, hh_supp⟩ := daviesIter_basic (κ := κ) I L x n hL_mono
  have hstep : ∀ k < n, ∑ v ∈ I, h k v - ∑ v ∈ I, h (k + 1) v ≤
      (1 / 8 : ℝ) * (1 / Real.sqrt ((n : ℝ) * ((k : ℝ) + 1))) := fun k hk ↦ by
    have hdiff_eq : ∑ v ∈ I, h k v - ∑ v ∈ I, h (k + 1) v =
        (1 / 4 : ℝ) * ∑ u ∈ I, h k u * (1 - ∑ v ∈ I, K k u v) := by
      have hs : ∑ v ∈ I, h (k + 1) v =
          (3 / 4 : ℝ) * ∑ v ∈ I, h k v + (1 / 4 : ℝ) * ∑ u ∈ I, h k u * ∑ v ∈ I, K k u v := by
        simp only [h, daviesIter]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
        congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum]
      rw [hs]; simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]; ring
    have hkill_u : ∀ u ∈ I, h k u ≠ 0 →
        1 - ∑ v ∈ I, K k u v ≤ (1 / 2 : ℝ) * (1 / Real.sqrt ((n : ℝ) * ((k : ℝ) + 1))) := by
      intro u hu hku
      have hux := hh_supp k (by omega) u hku
      have hin : ∀ v : ℤ, |(u : ℝ) - (v : ℝ)| ≤ L k → v ∈ I := fun v hle ↦ by
        have huv := abs_sub_le_ceil_of_le hle (hL_mono (show k ≤ n by omega))
        have hvx : |v - x| ≤ (n : ℤ) * ((⌈L n⌉₊ : ℤ) + 1) := by
          have : |v - x| ≤ |v - u| + |u - x| := by
            simpa [sub_add_sub_cancel] using abs_add_le (v - u) (u - x)
          have : (k : ℤ) + 1 ≤ (n : ℤ) := by omega
          have : (0 : ℤ) ≤ (⌈L n⌉₊ : ℤ) := Nat.cast_nonneg _; nlinarith
        exact Finset.mem_Icc.mpr ⟨by linarith [(abs_le.mp hvx).1], by linarith [(abs_le.mp hvx).2]⟩
      calc 1 - ∑ v ∈ I, K k u v
          ≤ C₄ * (C_tail * (C_L * (Real.log ((n : ℝ) + 2)) ^ (2 + δ)) / L k) :=
            (davies_trunc_tail_loss hC₄ (fun a b ↦ (hbounds a b).2) (htail_bd (L k) (hL_ge1 k))
              I hu hin).trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hlog_Lk k hk) hC_tail.le) (by linarith [hL_ge1 k]))
                hC₄.le)
        _ = C₄ * C_tail * (C_L / M) * (1 / Real.sqrt ((n : ℝ) * ((k : ℝ) + 1))) := by
            rw [hL_eq k]; field_simp [(by linarith : (M : ℝ) ≠ 0),
              (Real.sqrt_pos.mpr (by positivity : 0 < (n : ℝ) * ((k : ℝ) + 1))).ne',
              (by positivity : (Real.log ((n : ℝ) + 2)) ^ (2 + δ) ≠ 0)]
        _ ≤ (1 / 2 : ℝ) * (1 / Real.sqrt ((n : ℝ) * ((k : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right hM_kill (by positivity)
    have htot_h : ∑ u ∈ I, h k u ≤ 1 := (Finset.sum_le_sum fun u _ ↦ hh_le_Q k u).trans
      (((summable_transProbPow Q k x).sum_le_tsum I fun _ _ ↦ transProbPow_nonneg ..).trans
        (transProbPow_tsum_eq_one Q k x).le)
    have hsum_kill : ∑ u ∈ I, h k u * (1 - ∑ v ∈ I, K k u v) ≤
        (1 / 2 : ℝ) * (1 / Real.sqrt ((n : ℝ) * ((k : ℝ) + 1))) :=
      ((by rw [Finset.sum_mul]; refine Finset.sum_le_sum fun u hu ↦ ?_
           rcases eq_or_ne (h k u) 0 with hku | hku
           · simp [hku]
           · exact mul_le_mul_of_nonneg_left (hkill_u u hu hku) (hh_nn k u) :
        ∑ u ∈ I, h k u * (1 - ∑ v ∈ I, K k u v) ≤
          (∑ u ∈ I, h k u) * ((1 / 2 : ℝ) * (1 / Real.sqrt ((n : ℝ) * ((k : ℝ) + 1))))).trans
        ((mul_le_mul_of_nonneg_right htot_h (by positivity)).trans (one_mul _).le))
    linarith
  have hS_nn : (0 : ℤ) ≤ (n : ℤ) * ((⌈L n⌉₊ : ℤ) + 1) := by positivity
  have h0 : ∑ v ∈ I, h 0 v = 1 := by
    simp only [h, daviesIter]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  have htele := (Finset.sum_range_sub' (fun k ↦ ∑ v ∈ I, h k v) n).symm
  have hsum_bd : ∑ k ∈ Finset.range n,
      (1 / 8 : ℝ) * (1 / Real.sqrt ((n : ℝ) * ((k : ℝ) + 1))) ≤ 1 / 4 := by
    rw [show ∑ k ∈ Finset.range n, (1 / 8 : ℝ) * (1 / Real.sqrt ((n : ℝ) * ((k : ℝ) + 1))) =
      (1 / (8 * Real.sqrt (n : ℝ))) * ∑ k ∈ Finset.range n, (1 / Real.sqrt ((k : ℝ) + 1)) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Real.sqrt_mul hn_pos.le]; ring]
    exact (mul_le_mul_of_nonneg_left (sum_inv_sqrt_succ_le n) (by positivity)).trans
      (le_of_eq (by field_simp [(Real.sqrt_pos.mpr hn_pos).ne']; ring))
  linarith [Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_range.mp hk)]

private lemma davies_truncation_mass_and_moment :
    ∃ C_E > 0, ∀ x : ℤ, ∀ n : ℕ, 1 ≤ n →
      ∃ (I : Finset ℤ) (g : ℤ → ℝ),
        (∀ u ∈ I, 0 ≤ g u ∧ g u ≤ κ.stdLazyKernel.stdLazyKernel.transProbPow n x u) ∧
        (3 / 4 : ℝ) ≤ ∑ u ∈ I, g u ∧
        ∑ u ∈ I, |(u : ℝ) - (x : ℝ)| ^ 2 * (g u) ^ 2 ≤
          C_E * ((n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ (2 + δ)) := by
  set Q := κ.stdLazyKernel.stdLazyKernel
  have hrev_Q : ∀ u v : ℤ, (1 : ℝ) * Q.transProb u v = (1 : ℝ) * Q.transProb v u :=
    transProb_stdLazyKernel_reversible (transProb_stdLazyKernel_reversible
      (fun u v ↦ by simp [hsym u v]))
  obtain ⟨C_Q, hC_Q, hQ_up⟩ :=
    exists_transProbPow_doubleLazy_diag_le_of_logCauchy_lower hsym hC₃ hδ fun u v ↦ (hbounds u v).1
  obtain ⟨C_tail, hC_tail, htail_bd⟩ := tsum_logCauchyWeight_gt_le hδ
  obtain ⟨C_mom, hC_mom, hmom_bd⟩ := sum_sq_mul_logCauchyWeight_le hδ
  obtain ⟨C_logq, hC_logq, hlogq_bd⟩ :=
    rpow_log_add_two_le (show 0 ≤ 2 + δ by linarith) (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨M, C_L, hM1, hC_L, hM_kill, hlog_Lk⟩ := davies_scale_constants hC₄ hC_tail hδ
  have hC_log2 : 0 < (Real.log 2) ^ (2 + δ) := Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _
  let C_E : ℝ := (1 / 2 : ℝ) * C₄ * C_mom * C_Q * M * C_L *
    (2 * C_logq / (Real.log 2) ^ (2 + δ) + 2 * (2 : ℝ) ^ (2 + δ))
  refine ⟨C_E, by positivity, fun x n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set ℓ_n : ℝ := Real.log ((n : ℝ) + 2)
  have hℓ_ge1 : 1 ≤ ℓ_n := one_le_log_add_two hn1
  let L : ℕ → ℝ := fun k ↦ M * Real.sqrt ((n : ℝ) * ((k : ℝ) + 1)) * ℓ_n ^ (2 + δ)
  have hL_ge1 : ∀ k, 1 ≤ L k := fun k ↦ one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hM1
      (Real.one_le_sqrt.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])))
    (Real.one_le_rpow hℓ_ge1 (by linarith))
  have hL_mono : ∀ {j k}, j ≤ k → L j ≤ L k := fun {j k} hjk ↦ by
    dsimp [L]; have : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by nlinarith)) (by linarith)) (by positivity)
  let I : Finset ℤ := Finset.Icc (x - (n : ℤ) * ((⌈L n⌉₊ : ℤ) + 1))
    (x + (n : ℤ) * ((⌈L n⌉₊ : ℤ) + 1))
  let K : ℕ → ℤ → ℤ → ℝ := fun k ↦ daviesTruncK κ I (L k)
  set h := daviesIter I K x
  obtain ⟨hh_nn, hh_le_Q, _⟩ := daviesIter_basic (κ := κ) I L x n hL_mono
  have hmass : (3 / 4 : ℝ) ≤ ∑ u ∈ I, h n u :=
    daviesIter_mass_ge hC₄ hbounds hC_tail hM1 hM_kill htail_bd hn
      (fun _ ↦ rfl) hL_ge1 hL_mono (hlog_Lk n hn)
  let φ : ℤ → ℝ := fun u ↦ |(u : ℝ) - (x : ℝ)|
  let Eseq : ℕ → ℝ := fun k ↦ ∑ u ∈ I, (φ u) ^ 2 * (h k u) ^ 2
  have hE0 : Eseq 0 = 0 := Finset.sum_eq_zero fun u _ ↦ by
    simp only [h, daviesIter, φ]; by_cases hux : u = x <;> simp [hux]
  have hL2_k : ∀ k : ℕ, ∑ u ∈ I, (h k u) ^ 2 ≤
      C_Q / (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2)) ^ (2 + δ)) := fun k ↦
    (sum_sq_le_transProbPow_two_mul hrev_Q I k x fun u _ ↦ ⟨hh_nn k u, hh_le_Q k u⟩).trans
      (hQ_up x k)
  have hstep_E : ∀ k < n, Eseq (k + 1) - Eseq k ≤ ((1 / 2 : ℝ) * C₄ * C_mom * C_Q * M * C_L) *
      (Real.sqrt (n : ℝ) * ℓ_n ^ (2 * (2 + δ)) /
        (Real.sqrt ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2)) ^ (2 + δ))) := fun k hk ↦ by
    have hdv := weighted_l2_step_le I (fun u _ v _ ↦ daviesTruncK_nonneg κ I (L k) u v)
      (fun u _ v _ ↦ daviesTruncK_symm hsym I (L k) u v)
      (fun u _ ↦ daviesTruncK_row_le κ I (L k) u) φ (h k)
    have hd_le : ∑ u ∈ I, ∑ v ∈ I, K k u v * (φ u - φ v) ^ 2 * (h k u) ^ 2 ≤
        (C₄ * C_mom * L k * (Real.log (Real.exp 1 + L k)) ^ (2 + δ)) * ∑ u ∈ I, (h k u) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u _ ↦ ?_; rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (davies_trunc_inner_moment hC₄ (fun a b ↦ (hbounds a b).2)
        (hmom_bd (L k) (hL_ge1 k)) I x u) (sq_nonneg _)
    have hlog_k2 : 0 < Real.log ((k : ℝ) + 2) :=
      Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hcomb : L k * (Real.log (Real.exp 1 + L k)) ^ (2 + δ) *
        (C_Q / (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2)) ^ (2 + δ))) ≤
        (C_Q * M * C_L) * (Real.sqrt (n : ℝ) * ℓ_n ^ (2 * (2 + δ)) /
          (Real.sqrt ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2)) ^ (2 + δ))) := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlog_Lk n hn k hk)
        (by linarith [hL_ge1 k])) (by positivity)).trans (le_of_eq ?_)
      have hpow2 : ℓ_n ^ (2 + δ) * ℓ_n ^ (2 + δ) = ℓ_n ^ (2 * (2 + δ)) := by
        rw [← Real.rpow_add (by linarith), two_mul]
      dsimp [L]; rw [Real.sqrt_mul hn_pos.le]
      field_simp [(by positivity : (k : ℝ) + 1 ≠ 0),
        (Real.sqrt_pos.mpr (by positivity : 0 < (k : ℝ) + 1)).ne',
        (by positivity : (Real.log ((k : ℝ) + 2)) ^ (2 + δ) ≠ 0)]
      rw [Real.sq_sqrt (by positivity)]; linear_combination ((k : ℝ) + 1) * hpow2
    have hlog_Lk_pos : 0 < Real.log (Real.exp 1 + L k) :=
      lt_of_lt_of_le zero_lt_one (one_le_log_exp_add (by linarith [hL_ge1 k]))
    have htot1 := hd_le.trans (mul_le_mul_of_nonneg_left (hL2_k k) (by positivity))
    have htot2 := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ C₄ * C_mom)
    change Eseq (k + 1) - Eseq k ≤ _ at hdv; linarith
  have hmom : Eseq n ≤ C_E * ((n : ℝ) * ℓ_n ^ (2 + δ)) := calc
    Eseq n = ∑ k ∈ Finset.range n, (Eseq (k + 1) - Eseq k) := by
        rw [Finset.sum_range_sub Eseq n, hE0, sub_zero]
    _ ≤ ((1 / 2 : ℝ) * C₄ * C_mom * C_Q * M * C_L) * ∑ k ∈ Finset.range n,
          Real.sqrt (n : ℝ) * ℓ_n ^ (2 * (2 + δ)) /
            (Real.sqrt ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2)) ^ (2 + δ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk ↦ hstep_E k (Finset.mem_range.mp hk)
    _ ≤ ((1 / 2 : ℝ) * C₄ * C_mom * C_Q * M * C_L) *
          ((2 * C_logq / (Real.log 2) ^ (2 + δ) + 2 * (2 : ℝ) ^ (2 + δ)) *
            ((n : ℝ) * ℓ_n ^ (2 + δ))) :=
        mul_le_mul_of_nonneg_left (davies_sum_log_denom_le hδ hC_logq hlogq_bd hn) (by positivity)
    _ = C_E * ((n : ℝ) * ℓ_n ^ (2 + δ)) := by dsimp [C_E]; ring
  exact ⟨I, h n, fun u _ ↦ ⟨hh_nn n u, hh_le_Q n u⟩, hmass, hmom⟩

private lemma exists_transProbPow_doubleLazy_diag_ge_of_logCauchy :
    ∃ c_Q > 0, ∀ x : ℤ, ∀ n : ℕ, 1 ≤ n →
      c_Q / ((n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ (2 + δ)) ≤
        κ.stdLazyKernel.stdLazyKernel.transProbPow (2 * n) x x := by
  set Q := κ.stdLazyKernel.stdLazyKernel
  have hrev_Q : ∀ u v : ℤ, (1 : ℝ) * Q.transProb u v = (1 : ℝ) * Q.transProb v u :=
    transProb_stdLazyKernel_reversible (transProb_stdLazyKernel_reversible
      (fun u v ↦ by simp [hsym u v]))
  obtain ⟨C_E, hC_E, hdav⟩ := davies_truncation_mass_and_moment hsym hC₃ hC₄ hδ hbounds
  refine ⟨1 / (12 * (1 + 64 * C_E)), by positivity, fun x n hn ↦ ?_⟩
  obtain ⟨I, g, hg_dom, hmass, hmom⟩ := hdav x n hn
  set R : ℝ := (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ (2 + δ)
  have hR_ge1 : 1 ≤ R := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn)
    (Real.one_le_rpow (one_le_log_add_two (by exact_mod_cast hn)) (by linarith))
  let B : ℝ := max 1 (64 * C_E * R)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_ge : 64 * C_E * R ≤ B := le_max_right _ _
  have hB_le : B ≤ (1 + 64 * C_E) * R := max_le (by nlinarith) (by nlinarith)
  let I_out : Finset ℤ := I.filter (fun u : ℤ ↦ B < |(u : ℝ) - (x : ℝ)|)
  let I_in : Finset ℤ := I.filter (fun u : ℤ ↦ ¬ B < |(u : ℝ) - (x : ℝ)|)
  have hout_le : ∑ u ∈ I_out, g u ≤ 1 / 4 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq I_out (fun u : ℤ ↦ |(u : ℝ) - (x : ℝ)|⁻¹)
      (fun u : ℤ ↦ |(u : ℝ) - (x : ℝ)| * g u)
    rw [show ∑ u ∈ I_out, |(u : ℝ) - (x : ℝ)|⁻¹ * (|(u : ℝ) - (x : ℝ)| * g u) =
      ∑ u ∈ I_out, g u from Finset.sum_congr rfl fun u hu ↦ by
        have hpos : 0 < |(u : ℝ) - (x : ℝ)| := by linarith [(Finset.mem_filter.mp hu).2]
        field_simp [hpos.ne']] at hcs
    have hsq : (∑ u ∈ I_out, g u) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      (hcs.trans (mul_le_mul (by simpa [inv_pow] using sum_inv_sq_tail_le I x hB1)
        (((Finset.sum_congr rfl fun _ _ ↦ mul_pow _ _ 2).le.trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ by positivity)).trans hmom)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))).trans
        (by rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith)
    nlinarith [Finset.sum_nonneg (s := I_out) fun u hu ↦ (hg_dom u (Finset.mem_filter.mp hu).1).1]
  have hin_ge : (1 / 2 : ℝ) ≤ ∑ u ∈ I_in, g u := by
    have hadd := Finset.sum_filter_add_sum_filter_not I (fun u : ℤ ↦ B < |(u : ℝ) - (x : ℝ)|) g
    change ∑ u ∈ I_out, g u + ∑ u ∈ I_in, g u = ∑ u ∈ I, g u at hadd; linarith
  have hcard_in : (I_in.card : ℝ) ≤ 3 * B :=
    (Nat.cast_le.mpr (Finset.card_le_card fun u hu ↦ by
      have hfl : |u - x| ≤ ⌊B⌋ := Int.le_floor.mpr (by
        simpa [Int.cast_abs] using le_of_not_gt (Finset.mem_filter.mp hu).2)
      have habs := abs_le.mp hfl; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans
      (card_Icc_floor_le x hB1)
  have hL2_ge : (1 / 4 : ℝ) ≤ (3 * B) * ∑ u ∈ I, (g u) ^ 2 :=
    ((by norm_num : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2).le.trans
      ((pow_le_pow_left₀ (by norm_num) hin_ge 2).trans (sq_sum_le_card_mul_sum_sq' I_in g))).trans
      (mul_le_mul hcard_in
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
  have hL2_le_Q : ∑ u ∈ I, (g u) ^ 2 ≤ Q.transProbPow (2 * n) x x :=
    sum_sq_le_transProbPow_two_mul hrev_Q I n x hg_dom
  have hQ_ge : 1 / (12 * B) ≤ Q.transProbPow (2 * n) x x := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  rw [show 1 / (12 * (1 + 64 * C_E)) / R = 1 / (12 * ((1 + 64 * C_E) * R)) by
    field_simp [(by positivity : 1 + 64 * C_E ≠ 0), (by linarith : R ≠ 0)]]
  exact (div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)).trans hQ_ge

/-- On-diagonal lower bound $C_1 / (n (\log(n + 1))^{2 + \delta}) \le p_n(x, x)$ for symmetric
Markov kernels on $\mathbb{Z}$ with two-sided logarithmic-Cauchy transition bounds. -/
theorem exists_transProbPow_diag_ge_of_logCauchy :
    ∃ C₁ > 0, ∀ x : ℤ, ∀ n : ℕ, 1 ≤ n →
      C₁ / ((n : ℝ) * (Real.log ((n : ℝ) + 1)) ^ (2 + δ)) ≤ κ.transProbPow n x x := by
  have hrev : ∀ u v : ℤ, (1 : ℝ) * κ.transProb u v = (1 : ℝ) * κ.transProb v u :=
    fun u v ↦ by simp [hsym u v]
  obtain ⟨c_Q, hc_Q, hQ_ge⟩ :=
    exists_transProbPow_doubleLazy_diag_ge_of_logCauchy hsym hC₃ hC₄ hδ hbounds
  obtain ⟨C_r, hC_r, hlog_r⟩ := rpow_log_add_two_le (show 0 ≤ 2 + δ by linarith) zero_lt_one
  let c₁ : ℝ := c_Q / (16 * (3 : ℝ) ^ (2 + δ))
  have hc₁ : 0 < c₁ := by positivity
  let r₀ : ℕ := max 1 ⌈864 * C_r / c₁⌉₊
  have heven : ∀ x : ℤ, ∀ r : ℕ, r₀ ≤ r →
      (c₁ / 2) / ((r : ℝ) * (Real.log ((r : ℝ) + 2)) ^ (2 + δ)) ≤ κ.transProbPow (2 * r) x x := by
    intro x r hr
    have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hr
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have hlog_r_pos : 0 < Real.log ((r : ℝ) + 2) := Real.log_pos (by linarith)
    have hlog16_pos : 0 < Real.log (((16 * r : ℕ) : ℝ) + 2) := Real.log_pos (by push_cast; linarith)
    have hdelaz1 := transProbPow_stdLazyKernel_two_mul_le (κ := κ.stdLazyKernel) (π := fun _ ↦ 1)
      (fun _ ↦ zero_lt_one) (transProb_stdLazyKernel_reversible hrev) (16 * r) x
    have hdelaz2 := transProbPow_stdLazyKernel_two_mul_le (κ := κ) (π := fun _ ↦ 1)
      (fun _ ↦ zero_lt_one) hrev (4 * r) x
    rw [show 16 * r / 4 = 4 * r by omega] at hdelaz1; rw [show 4 * r / 4 = r by omega] at hdelaz2
    have hexp_le : Real.exp (-((16 * r : ℕ) : ℝ) / 8) + Real.exp (-((4 * r : ℕ) : ℝ) / 8) ≤
        2 * Real.exp (-(r : ℝ) / 2) := by
      have h1 := Real.exp_le_exp.mpr
        (by push_cast; linarith : -((16 * r : ℕ) : ℝ) / 8 ≤ -(r : ℝ) / 2)
      have h2 : Real.exp (-((4 * r : ℕ) : ℝ) / 8) = Real.exp (-(r : ℝ) / 2) :=
        congrArg Real.exp (by push_cast; ring)
      linarith
    have hc1_le : c₁ / ((r : ℝ) * (Real.log ((r : ℝ) + 2)) ^ (2 + δ)) ≤
        c_Q / (((16 * r : ℕ) : ℝ) * (Real.log (((16 * r : ℕ) : ℝ) + 2)) ^ (2 + δ)) := by
      have hcube : ((16 * r : ℕ) : ℝ) + 2 ≤ ((r : ℝ) + 2) ^ 3 := by
        push_cast; nlinarith [sq_nonneg (r : ℝ), mul_nonneg hr_pos.le (sq_nonneg ((r : ℝ) - 1))]
      have hpow16 : (Real.log (((16 * r : ℕ) : ℝ) + 2)) ^ (2 + δ) ≤
          (3 : ℝ) ^ (2 + δ) * (Real.log ((r : ℝ) + 2)) ^ (2 + δ) := by
        simpa using rpow_log_le_mul_of_le_pow (k := 3) (by push_cast; linarith) (by linarith)
          (by linarith) hcube
      have hden : ((16 * r : ℕ) : ℝ) * (Real.log (((16 * r : ℕ) : ℝ) + 2)) ^ (2 + δ) ≤
          (16 * (3 : ℝ) ^ (2 + δ)) * ((r : ℝ) * (Real.log ((r : ℝ) + 2)) ^ (2 + δ)) := by
        have hm := mul_le_mul_of_nonneg_left hpow16 (by positivity : 0 ≤ ((16 * r : ℕ) : ℝ))
        push_cast at hm ⊢; linarith
      exact (le_of_eq (by dsimp [c₁]; ring)).trans
        (div_le_div_of_nonneg_left hc_Q.le (by positivity) hden)
    have hexp_abs : 2 * Real.exp (-(r : ℝ) / 2) ≤
        (c₁ / 2) / ((r : ℝ) * (Real.log ((r : ℝ) + 2)) ^ (2 + δ)) := by
      have hneg : Real.exp (-(r : ℝ) / 2) ≤ 216 / (r : ℝ) ^ 3 := by
        have h3 := pow_le_pow_left₀ (by positivity : 0 ≤ (r : ℝ) / 6)
          (show (r : ℝ) / 6 ≤ Real.exp ((r : ℝ) / 6) by
            linarith [Real.add_one_le_exp ((r : ℝ) / 6)]) 3
        rw [← Real.exp_nat_mul] at h3
        have : (r : ℝ) ^ 3 / 216 ≤ Real.exp ((r : ℝ) / 2) := by convert h3 using 1 <;> ring_nf
        rw [show -(r : ℝ) / 2 = -((r : ℝ) / 2) by ring, Real.exp_neg, inv_eq_one_div,
          div_le_div_iff₀ (Real.exp_pos _) (by positivity)]; nlinarith
      have hr_large : 864 * C_r / c₁ ≤ (r : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hr))
      rw [le_div_iff₀ (by positivity)]
      have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hneg (by norm_num : (0 : ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_left (by simpa [Real.rpow_one] using hlog_r (r : ℝ) hr_ge1)
          hr_pos.le) (by positivity) (by positivity)
      rw [show (2 : ℝ) * (216 / (r : ℝ) ^ 3) * ((r : ℝ) * (C_r * (r : ℝ))) = 432 * C_r / (r : ℝ) by
        field_simp [hr_pos.ne']; ring] at hprod
      refine hprod.trans ?_
      rw [div_le_div_iff₀ hr_pos (by norm_num)]
      have := mul_le_mul_of_nonneg_left hr_large hc₁.le
      rw [mul_div_cancel₀ _ hc₁.ne'] at this; linarith
    have hsplit : c₁ / ((r : ℝ) * (Real.log ((r : ℝ) + 2)) ^ (2 + δ)) =
        (c₁ / 2) / ((r : ℝ) * (Real.log ((r : ℝ) + 2)) ^ (2 + δ)) +
          (c₁ / 2) / ((r : ℝ) * (Real.log ((r : ℝ) + 2)) ^ (2 + δ)) := by ring
    linarith [hQ_ge x (16 * r) (by omega)]
  have hself_ge : ∀ x : ℤ, C₃ ≤ κ.transProb x x := fun x ↦ by
    have := (hbounds x x).1; rwa [sub_self, logCauchyWeight_zero, mul_one] at this
  have hsmall_pow : ∀ x : ℤ, ∀ m : ℕ, C₃ ^ m ≤ κ.transProbPow m x x := fun x m ↦ by
    induction m with
    | zero => rw [pow_zero, transProbPow_zero]; simp
    | succ m ih => exact ((pow_succ C₃ m).le.trans (mul_le_mul ih
        (by rw [transProbPow_one]; exact hself_ge x) hC₃.le
        (transProbPow_nonneg ..))).trans (transProbPow_self_mul_le m 1 x)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmin1 : 0 < min 1 C₃ := lt_min zero_lt_one hC₃
  let C_small : ℝ := (min 1 C₃) ^ (2 * r₀) * (Real.log 2) ^ (2 + δ)
  refine ⟨min (min 1 C₃ * (c₁ / 2)) C_small, lt_min (by positivity) (by positivity),
    fun x n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_n : 0 < Real.log ((n : ℝ) + 1) :=
    Real.log_pos (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
  by_cases hbig : 2 * r₀ ≤ n
  · let r : ℕ := n / 2
    have hr : r₀ ≤ r := by omega
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    have hlog_r2 : 0 < Real.log ((r : ℝ) + 2) := Real.log_pos (by linarith)
    have hden : (r : ℝ) * (Real.log ((r : ℝ) + 2)) ^ (2 + δ) ≤
        (n : ℝ) * (Real.log ((n : ℝ) + 1)) ^ (2 + δ) :=
      mul_le_mul (by exact_mod_cast (show r ≤ n by omega))
        (Real.rpow_le_rpow hlog_r2.le (Real.log_le_log (by linarith)
          (by exact_mod_cast (show r + 2 ≤ n + 1 by omega))) (by linarith))
        (by positivity) (by linarith)
    have hp_ge : min 1 C₃ * κ.transProbPow (2 * r) x x ≤ κ.transProbPow n x x := by
      rcases Nat.even_or_odd' n with ⟨k, hne | hno⟩
      · rw [hne, show k = r by omega]
        exact mul_le_of_le_one_left (transProbPow_nonneg ..) (min_le_left _ _)
      · rw [hno, show k = r by omega]
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (transProbPow_nonneg ..)).trans
          (((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left
            (by rw [transProbPow_one]; exact hself_ge x) (transProbPow_nonneg ..))).trans
            (transProbPow_self_mul_le (2 * r) 1 x))
    exact ((div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)).trans
      ((le_of_eq (mul_div_assoc ..)).trans
        ((mul_le_mul_of_nonneg_left (heven x r hr) hmin1.le).trans hp_ge))
  · push Not at hbig
    have hden_ge : (Real.log 2) ^ (2 + δ) ≤ (n : ℝ) * (Real.log ((n : ℝ) + 1)) ^ (2 + δ) :=
      (one_mul _).symm.le.trans (mul_le_mul (by exact_mod_cast hn) (Real.rpow_le_rpow hlog2.le
        (Real.log_le_log (by norm_num) (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]))
        (by linarith)) (by positivity) (by linarith))
    have hpow_le : (min 1 C₃) ^ (2 * r₀) ≤ C₃ ^ n :=
      (pow_le_pow_of_le_one hmin1.le (min_le_left _ _) (by omega)).trans
        (pow_le_pow_left₀ hmin1.le (min_le_right _ _) n)
    exact ((div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)).trans
      ((le_of_eq (by dsimp [C_small]; rw [mul_div_cancel_right₀ _ (by positivity)])).trans
        (hpow_le.trans (hsmall_pow x n)))

/-- Two-step-sum on-diagonal lower bound
$C_1 / (n (\log(n + 1))^{2 + \delta}) \le p_n(x, x) + p_{n + 1}(x, x)$ for symmetric Markov
kernels on $\mathbb{Z}$ with two-sided logarithmic-Cauchy transition bounds. -/
theorem exists_transProbPow_add_succ_ge_of_logCauchy :
    ∃ C₁ > 0, ∀ x : ℤ, ∀ n : ℕ, 1 ≤ n →
      C₁ / ((n : ℝ) * (Real.log ((n : ℝ) + 1)) ^ (2 + δ)) ≤
        κ.transProbPow n x x + κ.transProbPow (n + 1) x x := by
  obtain ⟨C₁, hC₁, hlo⟩ := exists_transProbPow_diag_ge_of_logCauchy hsym hC₃ hC₄ hδ hbounds
  exact ⟨C₁, hC₁, fun x n hn ↦ (hlo x n hn).trans (le_add_of_nonneg_right (transProbPow_nonneg ..))⟩

/-- Bundled two-sided logarithmic on-diagonal heat-kernel estimate for symmetric Markov kernels
on $\mathbb{Z}$ with transition probabilities comparable to $w_\delta(x - y)$ ($\delta > 0$). -/
theorem exists_twoSided_logDiag_of_logCauchy :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ x : ℤ, ∀ n : ℕ, 1 ≤ n →
      C₁ / ((n : ℝ) * (Real.log ((n : ℝ) + 1)) ^ (2 + δ)) ≤ κ.transProbPow n x x ∧
      κ.transProbPow n x x ≤ C₂ / ((n : ℝ) * (Real.log ((n : ℝ) + 1)) ^ (2 + δ)) := by
  obtain ⟨C₁, hC₁, hlo⟩ := exists_transProbPow_diag_ge_of_logCauchy hsym hC₃ hC₄ hδ hbounds
  obtain ⟨C₂, hC₂, hhi⟩ :=
    exists_transProbPow_diag_le_of_logCauchy_lower hsym hC₃ hδ fun x y ↦ (hbounds x y).1
  exact ⟨C₁, hC₁, C₂, hC₂, fun x n hn ↦ ⟨hlo x n hn, hhi x n hn⟩⟩

end TwoSided

/-- Concrete non-vacuity witness on $\mathbb{Z}$: the canonical normalized symmetric
logarithmic-Cauchy kernel `logCauchyIntKernel δ hδ` satisfies the two-sided logarithmic
on-diagonal asymptotics for every $\delta > 0$. -/
theorem exists_twoSided_logDiag_logCauchyIntKernel (δ : ℝ) (hδ : 0 < δ) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ x : ℤ, ∀ n : ℕ, 1 ≤ n →
      C₁ / ((n : ℝ) * (Real.log ((n : ℝ) + 1)) ^ (2 + δ)) ≤
          (logCauchyIntKernel δ hδ).transProbPow n x x ∧
      (logCauchyIntKernel δ hδ).transProbPow n x x ≤
          C₂ / ((n : ℝ) * (Real.log ((n : ℝ) + 1)) ^ (2 + δ)) := by
  obtain ⟨hc, hbd⟩ := transProb_logCauchyIntKernel_bounds δ hδ
  exact exists_twoSided_logDiag_of_logCauchy (transProb_logCauchyIntKernel_symm δ hδ) hc hc hδ hbd

end LowerBound

end ProbabilityTheory.Kernel
