module

public import PaperLib.Analysis.Distribution.Colombeau.Constants
public import PaperLib.Analysis.Ultradifferentiable.Weight

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries

/-!
# Komatsu Weight Sequences and Associated Growth Functions

This module develops Komatsu weight sequences `PaperLib.Colombeau.IsKomatsuSeq` (positivity,
normalization `M 0 = 1`, logarithmic convexity `(M.1)`, moderate growth `(M.2)`, and strong
non-quasianalyticity `(M.3)`), the factorial-adjusted sequence `PaperLib.Colombeau.komatsuStar`
($M^*_p = M_p / p!$), the associated growth functions `PaperLib.Colombeau.komatsuAssoc`
($M(\rho)$) and `PaperLib.Colombeau.komatsuStarAssoc` ($M^*(\rho)$), bridges to
`Ultradifferentiable.IsWeightSeq`, `Ultradifferentiable.assocWeight`, and
`PaperLib.Colombeau.IsNegligibleGrowth`, and Gevrey/non-Komatsu witnesses.

## Main declarations

* Komatsu weight sequences and factorial adjustment:
  `PaperLib.Colombeau.IsKomatsuSeq`, `PaperLib.Colombeau.IsKomatsuSeq.toIsWeightSeq`,
  `PaperLib.Colombeau.IsKomatsuSeq.hasModerateGrowth`,
  `PaperLib.Colombeau.IsKomatsuSeq.not_isQuasianalyticWeight`,
  `PaperLib.Colombeau.IsKomatsuSeq.weightQuot_mono`,
  `PaperLib.Colombeau.IsKomatsuSeq.mul_le_add`, `PaperLib.Colombeau.komatsuStar`,
  `PaperLib.Colombeau.IsKomatsuSeq.tendsto_div_factorial_ratio_atTop`,
  `PaperLib.Colombeau.IsKomatsuSeq.tendsto_komatsuStar_ratio_atTop`,
  `PaperLib.Colombeau.IsKomatsuSeq.tendsto_pow_div_komatsuStar_zero`,
  `PaperLib.Colombeau.IsKomatsuSeq.tendsto_pow_div_zero`,
  `PaperLib.Colombeau.IsKomatsuSeq.isProperWeight`,
  `PaperLib.Colombeau.IsKomatsuSeq.komatsuStar_moderateGrowth`.
* Associated growth functions and `(M.2)` doubling calculus:
  `PaperLib.Colombeau.komatsuAssoc`, `PaperLib.Colombeau.komatsuAssoc_eq_assocWeight`,
  `PaperLib.Colombeau.komatsuStarAssoc`, `PaperLib.Colombeau.komatsuStarAssoc_eq_assocWeight`,
  `PaperLib.Colombeau.IsKomatsuSeq.komatsuAssoc_bddAbove`,
  `PaperLib.Colombeau.IsKomatsuSeq.komatsuStarAssoc_bddAbove`,
  `PaperLib.Colombeau.IsKomatsuSeq.two_mul_komatsuStarAssoc_le`,
  `PaperLib.Colombeau.IsKomatsuSeq.nat_mul_komatsuStarAssoc_le`,
  `PaperLib.Colombeau.IsKomatsuSeq.isModerateGrowth_exp_komatsuStarAssoc_add`,
  `PaperLib.Colombeau.IsKomatsuSeq.exp_komatsuStarAssoc_sub_le`,
  `PaperLib.Colombeau.IsKomatsuSeq.isNegligibleGrowth_exp_neg_komatsuStarAssoc`.
* Gevrey and non-Komatsu witnesses:
  `PaperLib.Colombeau.gevreySeq`, `PaperLib.Colombeau.isKomatsuSeq_gevrey`,
  `PaperLib.Colombeau.komatsuStarAssoc_gevreySeq_two_le`,
  `PaperLib.Colombeau.komatsuStarAssoc_gevreySeq_two_ge`,
  `PaperLib.Colombeau.komatsuStarAssoc_gevreySeq_three_le`,
  `PaperLib.Colombeau.komatsuStarAssoc_gevreySeq_three_lt_two`,
  `PaperLib.Colombeau.not_isKomatsuSeq_const_one`,
  `PaperLib.Colombeau.not_isKomatsuSeq_gevrey_one`,
  `PaperLib.Colombeau.not_isKomatsuSeq_factorial`.

## References

* J. F. Colombeau, *Multiplication of Distributions*, Lecture Notes in Mathematics,
  Springer, 1992 (DOI: `10.1007/bfb0088952`, ISBN: `978-3-540-56288-7`).
* M. Grosser, M. Kunzinger, M. Oberguggenberger, R. Steinbauer, *Geometric Theory of
  Generalized Functions with Applications to General Relativity*, Springer, 2001
  (DOI: `10.1007/978-94-015-9845-3`, ISBN: `978-90-481-5880-5`).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Colombeau

/-! ### 1. Komatsu weight sequences and factorial adjustment -/

/-- A Komatsu weight sequence `M : ℕ → ℝ` satisfies normalization `M 0 = 1`, strict positivity,
logarithmic convexity `(M.1)`, moderate growth `(M.2)`, and strong non-quasianalyticity `(M.3)`. -/
@[expose]
def IsKomatsuSeq (M : ℕ → ℝ) : Prop :=
  M 0 = 1 ∧ (∀ p : ℕ, 0 < M p) ∧ (∀ p : ℕ, 1 ≤ p → M p ^ 2 ≤ M (p - 1) * M (p + 1)) ∧
  (∃ c ≥ (1 : ℝ), ∃ H ≥ (1 : ℝ), ∀ p q : ℕ, q ≤ p → M p ≤ c * H ^ p * M q * M (p - q)) ∧
  Summable (fun p : ℕ ↦ M p / M (p + 1))

theorem isKomatsuSeq_def (M : ℕ → ℝ) :
    IsKomatsuSeq M = (M 0 = 1 ∧ (∀ p : ℕ, 0 < M p) ∧
      (∀ p : ℕ, 1 ≤ p → M p ^ 2 ≤ M (p - 1) * M (p + 1)) ∧
      (∃ c ≥ (1 : ℝ), ∃ H ≥ (1 : ℝ), ∀ p q : ℕ, q ≤ p → M p ≤ c * H ^ p * M q * M (p - q)) ∧
      Summable (fun p : ℕ ↦ M p / M (p + 1))) := rfl

@[grind =]
theorem isKomatsuSeq_iff (M : ℕ → ℝ) :
    IsKomatsuSeq M ↔ M 0 = 1 ∧ (∀ p : ℕ, 0 < M p) ∧
      (∀ p : ℕ, 1 ≤ p → M p ^ 2 ≤ M (p - 1) * M (p + 1)) ∧
      (∃ c ≥ (1 : ℝ), ∃ H ≥ (1 : ℝ), ∀ p q : ℕ, q ≤ p → M p ≤ c * H ^ p * M q * M (p - q)) ∧
      Summable (fun p : ℕ ↦ M p / M (p + 1)) := Iff.rfl

section KomatsuWeightSeq

variable {M : ℕ → ℝ}

theorem IsKomatsuSeq.zero_eq (hM : IsKomatsuSeq M) : M 0 = 1 := hM.1

theorem IsKomatsuSeq.pos (hM : IsKomatsuSeq M) (p : ℕ) : 0 < M p := hM.2.1 p

theorem IsKomatsuSeq.ne_zero (hM : IsKomatsuSeq M) (p : ℕ) : M p ≠ 0 := (hM.pos p).ne'

theorem IsKomatsuSeq.logConvex (hM : IsKomatsuSeq M) {p : ℕ} (hp : 1 ≤ p) :
    M p ^ 2 ≤ M (p - 1) * M (p + 1) := hM.2.2.1 p hp

theorem IsKomatsuSeq.moderateGrowth (hM : IsKomatsuSeq M) :
    ∃ c ≥ (1 : ℝ), ∃ H ≥ (1 : ℝ), ∀ p q : ℕ, q ≤ p → M p ≤ c * H ^ p * M q * M (p - q) :=
  hM.2.2.2.1

theorem IsKomatsuSeq.summable_ratio (hM : IsKomatsuSeq M) :
    Summable (fun p : ℕ ↦ M p / M (p + 1)) := hM.2.2.2.2

/-- Additive form of `(M.2)` for a Komatsu weight sequence. -/
theorem IsKomatsuSeq.moderateGrowth_add (hM : IsKomatsuSeq M) :
    ∃ c ≥ (1 : ℝ), ∃ H ≥ (1 : ℝ), ∀ j k : ℕ, M (j + k) ≤ c * H ^ (j + k) * M j * M k := by
  obtain ⟨c, hc, H, hH, hbd⟩ := hM.moderateGrowth
  exact ⟨c, hc, H, hH, fun j k ↦ by
    simpa [Nat.add_sub_cancel_left] using hbd (j + k) j (Nat.le_add_right j k)⟩

/-- A monotone Komatsu weight sequence is an `Ultradifferentiable.IsWeightSeq`. -/
theorem IsKomatsuSeq.toIsWeightSeq (hM : IsKomatsuSeq M) (hm : Monotone M) :
    Ultradifferentiable.IsWeightSeq M :=
  (Ultradifferentiable.isWeightSeq_iff M).mpr ⟨hM.zero_eq, hm, fun _ hk ↦ hM.logConvex hk⟩

/-- Every Komatsu weight sequence satisfies `Ultradifferentiable.HasModerateGrowth`. -/
theorem IsKomatsuSeq.hasModerateGrowth (hM : IsKomatsuSeq M) :
    Ultradifferentiable.HasModerateGrowth M := by
  obtain ⟨c, hc, H, hH, hbd⟩ := hM.moderateGrowth_add
  rw [Ultradifferentiable.hasModerateGrowth_iff]
  refine ⟨c * H, by nlinarith, fun j k ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (j + k) with hjk | hjk
  · obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 0 := ⟨by omega, by omega⟩; simp [hM.zero_eq]
  · have hcpow : c ≤ c ^ (j + k) := by simpa using pow_le_pow_right₀ hc hjk
    have hnn : 0 ≤ H ^ (j + k) * M j * M k :=
      mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (hM.pos j).le) (hM.pos k).le
    calc M (j + k) ≤ c * (H ^ (j + k) * M j * M k) := by linarith [hbd j k]
      _ ≤ c ^ (j + k) * (H ^ (j + k) * M j * M k) := mul_le_mul_of_nonneg_right hcpow hnn
      _ = (c * H) ^ (j + k) * M j * M k := by rw [mul_pow]; ring

/-- Strong non-quasianalyticity `(M.3)` implies `¬ Ultradifferentiable.IsQuasianalyticWeight M`. -/
theorem IsKomatsuSeq.not_isQuasianalyticWeight (hM : IsKomatsuSeq M) :
    ¬ Ultradifferentiable.IsQuasianalyticWeight M := by
  rw [Ultradifferentiable.isQuasianalyticWeight_iff, not_not]
  refine hM.summable_ratio.of_nonneg_of_le
    (fun p ↦ div_nonneg (hM.pos p).le (mul_nonneg (by positivity) (hM.pos (p + 1)).le))
    (fun p ↦ ?_)
  rw [show M p / ((p + 1 : ℝ) * M (p + 1)) = (M p / M (p + 1)) / (p + 1 : ℝ) by
    field_simp [hM.ne_zero (p + 1)]]
  exact div_le_self (div_nonneg (hM.pos p).le (hM.pos (p + 1)).le)
    (by linarith [Nat.cast_nonneg (α := ℝ) p])

theorem IsKomatsuSeq.weightQuot_pos (hM : IsKomatsuSeq M) (p : ℕ) :
    0 < Ultradifferentiable.weightQuot M p := by
  rw [Ultradifferentiable.weightQuot_def]; exact div_pos (hM.pos p) (hM.pos (p - 1))

/-- Monotonicity of `weightQuot M p = M p / M (p - 1)` for `1 ≤ i ≤ j` without `Monotone M`. -/
theorem IsKomatsuSeq.weightQuot_mono (hM : IsKomatsuSeq M) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    Ultradifferentiable.weightQuot M i ≤ Ultradifferentiable.weightQuot M j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    refine ih.trans ?_
    rw [Ultradifferentiable.weightQuot_def, Ultradifferentiable.weightQuot_succ,
      div_le_div_iff₀ (hM.pos (m - 1)) (hM.pos m)]
    simpa [sq, mul_comm] using hM.logConvex (hi.trans hm)

/-- Monotonicity of successive quotients `M i / M (i - 1) ≤ M j / M (j - 1)` for `1 ≤ i ≤ j`. -/
theorem IsKomatsuSeq.ratio_mono (hM : IsKomatsuSeq M) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    M i / M (i - 1) ≤ M j / M (j - 1) := by
  simpa only [Ultradifferentiable.weightQuot_def] using hM.weightQuot_mono hi hij

/-- Supermultiplicativity `M j * M k ≤ M (j + k)` of a Komatsu weight sequence, proved directly
from normalization, positivity, and `(M.1)` without assuming monotonicity of `M`. -/
theorem IsKomatsuSeq.mul_le_add (hM : IsKomatsuSeq M) (j k : ℕ) : M j * M k ≤ M (j + k) := by
  induction k with
  | zero => simp [hM.zero_eq]
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_right ih (hM.weightQuot_pos (n + 1)).le
    have h2 := mul_le_mul_of_nonneg_left
      (hM.weightQuot_mono (Nat.succ_pos n) (by omega : n + 1 ≤ j + n + 1)) (hM.pos (j + n)).le
    have hl : M j * M (n + 1) = (M j * M n) * Ultradifferentiable.weightQuot M (n + 1) := by
      rw [Ultradifferentiable.weightQuot_succ]; field_simp [hM.ne_zero n]
    have hr : M (j + n) * Ultradifferentiable.weightQuot M (j + n + 1) = M (j + (n + 1)) := by
      rw [Ultradifferentiable.weightQuot_succ, Nat.add_assoc]; field_simp [hM.ne_zero (j + n)]
    linarith

/-- Komatsu factorial-adjusted weight sequence `M^*_p = M_p / p!`. -/
@[expose]
noncomputable def komatsuStar (M : ℕ → ℝ) (p : ℕ) : ℝ := M p / (p.factorial : ℝ)

theorem komatsuStar_def (M : ℕ → ℝ) (p : ℕ) :
    komatsuStar M p = M p / (p.factorial : ℝ) := rfl

@[simp, grind =]
theorem komatsuStar_zero (M : ℕ → ℝ) : komatsuStar M 0 = M 0 := by simp [komatsuStar_def]

theorem IsKomatsuSeq.komatsuStar_zero (hM : IsKomatsuSeq M) : komatsuStar M 0 = 1 := by
  simp [hM.zero_eq]

theorem IsKomatsuSeq.komatsuStar_pos (hM : IsKomatsuSeq M) (p : ℕ) : 0 < komatsuStar M p := by
  rw [komatsuStar_def]; exact div_pos (hM.pos p) (Nat.cast_pos.mpr (Nat.factorial_pos p))

theorem IsKomatsuSeq.komatsuStar_ne_zero (hM : IsKomatsuSeq M) (p : ℕ) : komatsuStar M p ≠ 0 :=
  (hM.komatsuStar_pos p).ne'

/-- Factorial-adjusted moderate growth `(M.2)` for `komatsuStar M`:
`M^*_{q₁ + q₂} ≤ c * H ^ (q₁ + q₂) * M^*_{q₁} * M^*_{q₂}`. -/
theorem IsKomatsuSeq.komatsuStar_moderateGrowth (hM : IsKomatsuSeq M) :
    ∃ c ≥ (1 : ℝ), ∃ H ≥ (1 : ℝ), ∀ q₁ q₂ : ℕ,
      komatsuStar M (q₁ + q₂) ≤ c * H ^ (q₁ + q₂) * komatsuStar M q₁ * komatsuStar M q₂ := by
  obtain ⟨c, hc, H, hH, hbd⟩ := hM.moderateGrowth_add
  refine ⟨c, hc, H, hH, fun q₁ q₂ ↦ ?_⟩
  rw [komatsuStar_def, komatsuStar_def, komatsuStar_def]
  have hfac_nat : q₁.factorial * q₂.factorial ≤ (q₁ + q₂).factorial := by
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right q₁ q₂)
    rw [Nat.add_sub_cancel_left] at hch
    calc q₁.factorial * q₂.factorial ≤ (q₁ + q₂).choose q₁ * (q₁.factorial * q₂.factorial) :=
          Nat.le_mul_of_pos_left _ (Nat.choose_pos (Nat.le_add_right q₁ q₂))
      _ = (q₁ + q₂).factorial := by rw [← mul_assoc, hch]
  have hq₁ : (0 : ℝ) < q₁.factorial := Nat.cast_pos.mpr (Nat.factorial_pos q₁)
  have hq₂ : (0 : ℝ) < q₂.factorial := Nat.cast_pos.mpr (Nat.factorial_pos q₂)
  have hnum_nn : 0 ≤ c * H ^ (q₁ + q₂) * M q₁ * M q₂ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
      (hM.pos q₁).le) (hM.pos q₂).le
  calc M (q₁ + q₂) / ((q₁ + q₂).factorial : ℝ)
      ≤ (c * H ^ (q₁ + q₂) * M q₁ * M q₂) / ((q₁ + q₂).factorial : ℝ) :=
        div_le_div_of_nonneg_right (hbd q₁ q₂) (Nat.cast_nonneg _)
    _ ≤ (c * H ^ (q₁ + q₂) * M q₁ * M q₂) / ((q₁.factorial : ℝ) * (q₂.factorial : ℝ)) :=
        div_le_div_of_nonneg_left hnum_nn (mul_pos hq₁ hq₂) (by exact_mod_cast hfac_nat)
    _ = c * H ^ (q₁ + q₂) * (M q₁ / (q₁.factorial : ℝ)) * (M q₂ / (q₂.factorial : ℝ)) := by
        field_simp [hq₁.ne', hq₂.ne']

private lemma antitone_summable_nat_mul_tendsto_zero {a : ℕ → ℝ} (ha_nn : ∀ p, 0 ≤ a p)
    (ha_anti : Antitone a) (ha_sum : Summable a) :
    Tendsto (fun p : ℕ ↦ (p + 1 : ℝ) * a p) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha_sum.hasSum.tendsto_sum_nat (ε / 4) (by positivity)
  refine ⟨max (2 * N) 1, fun p hp ↦ ?_⟩
  have hp2N : 2 * N ≤ p := (le_max_left _ _).trans hp
  have hp1 : 1 ≤ p := (le_max_right _ _).trans hp
  have hsum_Ico : ∑ k ∈ Finset.Ico (p / 2) p, a k < ε / 4 := by
    have hle_tail : ∑ k ∈ Finset.Ico (p / 2) p, a k ≤ ∑ k ∈ Finset.Ico N p, a k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (by omega))
        (fun _ _ _ ↦ ha_nn _)
    have hsplit := (Finset.sum_range_add_sum_Ico a (by omega : N ≤ p)).symm
    have hrange_le := ha_sum.sum_le_tsum (Finset.range p) (fun _ _ ↦ ha_nn _)
    have hdist := hN N le_rfl; rw [Real.dist_eq, abs_sub_comm] at hdist
    linarith [(le_abs_self _).trans_lt hdist]
  have hcard_mul : ((p - p / 2 : ℕ) : ℝ) * a p ≤ ∑ k ∈ Finset.Ico (p / 2) p, a k := by
    rw [← nsmul_eq_mul, ← Nat.card_Ico (p / 2) p, ← Finset.sum_const]
    exact Finset.sum_le_sum fun k hk ↦ ha_anti (Finset.mem_Ico.mp hk).2.le
  have hp_le_card : ((p + 1 : ℕ) : ℝ) ≤ 4 * ((p - p / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : p + 1 ≤ 4 * (p - p / 2))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (ha_nn p))]
  calc (p + 1 : ℝ) * a p ≤ 4 * (((p - p / 2 : ℕ) : ℝ) * a p) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by simpa using hp_le_card) (ha_nn p)
    _ ≤ 4 * (∑ k ∈ Finset.Ico (p / 2) p, a k) := by gcongr
    _ < 4 * (ε / 4) := by gcongr
    _ = ε := by ring

/-- From `(M.1)` and `(M.3)`, `(p + 1) * (M p / M (p + 1)) → 0` as `p → ∞`. -/
theorem IsKomatsuSeq.tendsto_nat_mul_ratio_zero (hM : IsKomatsuSeq M) :
    Tendsto (fun p : ℕ ↦ (p + 1 : ℝ) * (M p / M (p + 1))) atTop (𝓝 0) := by
  refine antitone_summable_nat_mul_tendsto_zero
    (fun p ↦ div_nonneg (hM.pos p).le (hM.pos (p + 1)).le) (fun i j hij ↦ ?_) hM.summable_ratio
  have hq := hM.weightQuot_mono (Nat.succ_pos i) (Nat.succ_le_succ hij)
  rw [Ultradifferentiable.weightQuot_succ, Ultradifferentiable.weightQuot_succ] at hq
  simpa only [inv_div] using inv_anti₀ (div_pos (hM.pos (i + 1)) (hM.pos i)) hq

/-- From `(M.1)` and `(M.3)`, `p / (M p / M (p - 1)) → 0` as `p → ∞`. -/
theorem IsKomatsuSeq.tendsto_div_weightQuot_zero (hM : IsKomatsuSeq M) :
    Tendsto (fun p : ℕ ↦ (p : ℝ) / Ultradifferentiable.weightQuot M p) atTop (𝓝 0) := by
  refine (tendsto_add_atTop_iff_nat 1).mp (hM.tendsto_nat_mul_ratio_zero.congr fun p ↦ ?_)
  rw [Ultradifferentiable.weightQuot_succ]; push_cast; field_simp [hM.ne_zero p, hM.ne_zero (p + 1)]

/-- From `(M.1)` and `(M.3)`, `(M (p + 1) / M p) / (p + 1) → ∞` as `p → ∞`. -/
theorem IsKomatsuSeq.tendsto_div_factorial_ratio_atTop (hM : IsKomatsuSeq M) :
    Tendsto (fun p : ℕ ↦ (M (p + 1) / M p) / (p + 1 : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro B
  let A : ℝ := max B 1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hM.tendsto_nat_mul_ratio_zero A⁻¹
    (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right B 1)))
  refine ⟨N, fun p hp ↦ ?_⟩
  have hpos : 0 < (p + 1 : ℝ) * (M p / M (p + 1)) :=
    mul_pos (by positivity) (div_pos (hM.pos p) (hM.pos (p + 1)))
  have hdist := hN p hp; rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hdist
  have hinv : A < ((p + 1 : ℝ) * (M p / M (p + 1)))⁻¹ := by
    simpa only [inv_inv] using inv_strictAnti₀ hpos hdist
  have heq : ((p + 1 : ℝ) * (M p / M (p + 1)))⁻¹ = (M (p + 1) / M p) / (p + 1 : ℝ) := by
    field_simp [hM.ne_zero p, hM.ne_zero (p + 1)]
  linarith [le_max_left B 1, heq ▸ hinv]

/-- The successive quotient `komatsuStar M (p + 1) / komatsuStar M p` tends to `+∞`. -/
theorem IsKomatsuSeq.tendsto_komatsuStar_ratio_atTop (hM : IsKomatsuSeq M) :
    Tendsto (fun p : ℕ ↦ komatsuStar M (p + 1) / komatsuStar M p) atTop atTop := by
  refine hM.tendsto_div_factorial_ratio_atTop.congr fun p ↦ ?_
  rw [komatsuStar_def, komatsuStar_def, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  field_simp [hM.ne_zero p, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p),
    (by positivity : (p : ℝ) + 1 ≠ 0)]

/-- The successive quotient `M (p + 1) / M p` tends to `+∞`. -/
theorem IsKomatsuSeq.tendsto_ratio_atTop (hM : IsKomatsuSeq M) :
    Tendsto (fun p : ℕ ↦ M (p + 1) / M p) atTop atTop :=
  tendsto_atTop_mono (fun p ↦ div_le_self (div_nonneg (hM.pos (p + 1)).le (hM.pos p).le)
    (by linarith [Nat.cast_nonneg (α := ℝ) p])) hM.tendsto_div_factorial_ratio_atTop

private lemma tendsto_pow_div_zero_of_ratio {N : ℕ → ℝ} (hNpos : ∀ p, 0 < N p)
    (hratio : Tendsto (fun p : ℕ ↦ N (p + 1) / N p) atTop atTop) (R : ℝ) :
    Tendsto (fun p : ℕ ↦ R ^ p / N p) atTop (𝓝 0) := by
  have hB : 0 < 2 * (|R| + 1) := by positivity
  obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hratio (2 * (|R| + 1))
  have hdecay : ∀ m : ℕ, |R ^ (K + m) / N (K + m)| ≤ (2⁻¹ : ℝ) ^ m * |R ^ K / N K| := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hfac : |R ^ (K + (m + 1)) / N (K + (m + 1))| =
          (|R| / (N (K + m + 1) / N (K + m))) * |R ^ (K + m) / N (K + m)| := by
        rw [show K + (m + 1) = K + m + 1 by omega, pow_succ, abs_div, abs_mul,
          abs_div, abs_of_pos (hNpos _), abs_of_pos (hNpos _)]
        field_simp [(hNpos (K + m)).ne', (hNpos (K + m + 1)).ne']
      have hquot_le : |R| / (N (K + m + 1) / N (K + m)) ≤ 2⁻¹ := by
        have hstep_ratio := hK (K + m) (Nat.le_add_right K m)
        rw [div_le_iff₀ (lt_of_lt_of_le hB hstep_ratio)]; linarith
      calc |R ^ (K + (m + 1)) / N (K + (m + 1))|
          ≤ 2⁻¹ * |R ^ (K + m) / N (K + m)| :=
            hfac ▸ mul_le_mul_of_nonneg_right hquot_le (abs_nonneg _)
        _ ≤ 2⁻¹ * ((2⁻¹ : ℝ) ^ m * |R ^ K / N K|) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (2⁻¹ : ℝ) ^ (m + 1) * |R ^ K / N K| := by rw [pow_succ']; ring
  have hlim : Tendsto (fun m : ℕ ↦ (2⁻¹ : ℝ) ^ m * |R ^ K / N K|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ))
      (by norm_num) (by norm_num)).mul_const |R ^ K / N K|
  rw [Metric.tendsto_atTop] at hlim ⊢; intro ε hε
  obtain ⟨M₀, hM₀⟩ := hlim ε hε
  refine ⟨K + M₀, fun p hp ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hp
  have hm := hM₀ (M₀ + m) (Nat.le_add_right M₀ m)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm
  rw [Real.dist_eq, sub_zero, Nat.add_assoc]; exact (hdecay (M₀ + m)).trans_lt hm

/-- For every `R : ℝ`, `R ^ p / M^*_p → 0` as `p → ∞`. -/
theorem IsKomatsuSeq.tendsto_pow_div_komatsuStar_zero (hM : IsKomatsuSeq M) (R : ℝ) :
    Tendsto (fun p : ℕ ↦ R ^ p / komatsuStar M p) atTop (𝓝 0) :=
  tendsto_pow_div_zero_of_ratio hM.komatsuStar_pos hM.tendsto_komatsuStar_ratio_atTop R

/-- For every `R : ℝ`, `R ^ p / M_p → 0` as `p → ∞`. -/
theorem IsKomatsuSeq.tendsto_pow_div_zero (hM : IsKomatsuSeq M) (R : ℝ) :
    Tendsto (fun p : ℕ ↦ R ^ p / M p) atTop (𝓝 0) :=
  tendsto_pow_div_zero_of_ratio hM.pos hM.tendsto_ratio_atTop R

private lemma isProperWeight_of_ratio {N : ℕ → ℝ} (hNpos : ∀ p, 0 < N p)
    (hratio : Tendsto (fun p : ℕ ↦ N (p + 1) / N p) atTop atTop) :
    Ultradifferentiable.IsProperWeight N := by
  rw [Ultradifferentiable.isProperWeight_iff, tendsto_atTop_atTop]; intro B
  let A : ℝ := max B 2
  have hA2 : 2 ≤ A := le_max_right B 2
  have hA0 : 0 < A := by linarith
  obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hratio (A ^ 2)
  have hmul_pow : ∀ m : ℕ, N K * (A ^ 2) ^ m ≤ N (K + m) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hstep := (le_div_iff₀ (hNpos (K + m))).mp (hK (K + m) (Nat.le_add_right K m))
      calc N K * (A ^ 2) ^ (m + 1) = (N K * (A ^ 2) ^ m) * A ^ 2 := by rw [pow_succ]; ring
        _ ≤ N (K + m) * A ^ 2 := mul_le_mul_of_nonneg_right ih (by positivity)
        _ ≤ N (K + m + 1) := by rwa [mul_comm]
  obtain ⟨M₁, hM₁⟩ := tendsto_atTop_atTop.mp
    (tendsto_pow_atTop_atTop_of_one_lt (by linarith : (1 : ℝ) < A)) (N K)⁻¹
  refine ⟨max (2 * K + M₁) 1, fun k hk ↦ ?_⟩
  have hk2K : 2 * K + M₁ ≤ k := (le_max_left _ _).trans hk
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
  have hA_tail : 1 ≤ N K * A ^ (k - 2 * K) := by
    have hmul := mul_le_mul_of_nonneg_left (hM₁ (k - 2 * K) (by omega)) (hNpos K).le
    rwa [mul_inv_cancel₀ (hNpos K).ne'] at hmul
  have hNk : A ^ k ≤ N k := by
    have hpow_eq : (A ^ 2) ^ (k - K) = A ^ (k - 2 * K) * A ^ k := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    calc A ^ k = 1 * A ^ k := (one_mul _).symm
      _ ≤ (N K * A ^ (k - 2 * K)) * A ^ k := mul_le_mul_of_nonneg_right hA_tail (by positivity)
      _ = N K * (A ^ 2) ^ (k - K) := by rw [hpow_eq]; ring
      _ ≤ N (K + (k - K)) := hmul_pow (k - K)
      _ = N k := by rw [Nat.add_sub_cancel' (by omega)]
  have hrpow : A ≤ (N k) ^ ((k : ℝ)⁻¹) := by
    calc A = (A ^ k) ^ ((k : ℝ)⁻¹) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
      _ ≤ (N k) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hNk (by positivity)
  exact (le_max_left B 2).trans hrpow

/-- Every Komatsu weight sequence is proper (`(M p) ^ (1 / p) → ∞`). -/
theorem IsKomatsuSeq.isProperWeight (hM : IsKomatsuSeq M) :
    Ultradifferentiable.IsProperWeight M :=
  isProperWeight_of_ratio hM.pos hM.tendsto_ratio_atTop

/-- The factorial-adjusted sequence `komatsuStar M` is proper (`(M^*_p) ^ (1 / p) → ∞`). -/
theorem IsKomatsuSeq.isProperWeight_komatsuStar (hM : IsKomatsuSeq M) :
    Ultradifferentiable.IsProperWeight (komatsuStar M) :=
  isProperWeight_of_ratio hM.komatsuStar_pos hM.tendsto_komatsuStar_ratio_atTop

end KomatsuWeightSeq

/-! ### 2. Associated growth functions `M(ρ)` and `M*(ρ)` -/

/-- Komatsu associated function `M(ρ) = sup_{p ≥ 0} log (ρ ^ p / M_p)`. -/
@[expose]
noncomputable def komatsuAssoc (M : ℕ → ℝ) (ρ : ℝ) : ℝ := ⨆ p : ℕ, Real.log (ρ ^ p / M p)

theorem komatsuAssoc_def (M : ℕ → ℝ) (ρ : ℝ) :
    komatsuAssoc M ρ = ⨆ p : ℕ, Real.log (ρ ^ p / M p) := rfl

/-- Bridge identifying `PaperLib.Colombeau.komatsuAssoc` with `Ultradifferentiable.assocWeight`. -/
theorem komatsuAssoc_eq_assocWeight (M : ℕ → ℝ) (ρ : ℝ) :
    komatsuAssoc M ρ = Ultradifferentiable.assocWeight M ρ :=
  (Ultradifferentiable.assocWeight_def M ρ).symm

/-- Komatsu factorial-adjusted growth function `M^*(ρ) = sup_{p ≥ 0} log (ρ ^ p / M^*_p)`. -/
@[expose]
noncomputable def komatsuStarAssoc (M : ℕ → ℝ) (ρ : ℝ) : ℝ :=
  ⨆ p : ℕ, Real.log (ρ ^ p / komatsuStar M p)

theorem komatsuStarAssoc_def (M : ℕ → ℝ) (ρ : ℝ) :
    komatsuStarAssoc M ρ = ⨆ p : ℕ, Real.log (ρ ^ p / komatsuStar M p) := rfl

theorem komatsuStarAssoc_eq_komatsuAssoc (M : ℕ → ℝ) (ρ : ℝ) :
    komatsuStarAssoc M ρ = komatsuAssoc (komatsuStar M) ρ := rfl

/-- Bridge identifying `PaperLib.Colombeau.komatsuStarAssoc M` with
`Ultradifferentiable.assocWeight (komatsuStar M)`. -/
theorem komatsuStarAssoc_eq_assocWeight (M : ℕ → ℝ) (ρ : ℝ) :
    komatsuStarAssoc M ρ = Ultradifferentiable.assocWeight (komatsuStar M) ρ :=
  (Ultradifferentiable.assocWeight_def (komatsuStar M) ρ).symm

section AssocFunctions

private lemma komatsuAssoc_bddAbove_aux {N : ℕ → ℝ} (hNpos : ∀ p, 0 < N p)
    (hlim : ∀ R : ℝ, Tendsto (fun p : ℕ ↦ R ^ p / N p) atTop (𝓝 0))
    {ρ : ℝ} (hρ : 0 < ρ) :
    BddAbove (Set.range fun p : ℕ ↦ Real.log (ρ ^ p / N p)) := by
  obtain ⟨P, hP⟩ := Metric.tendsto_atTop.mp (hlim ρ) 1 zero_lt_one
  let S : Finset ℝ := (Finset.range (P + 1)).image (fun p ↦ Real.log (ρ ^ p / N p))
  have hSne : S.Nonempty := ⟨Real.log (ρ ^ 0 / N 0), Finset.mem_image_of_mem _ (by simp)⟩
  refine ⟨max (S.max' hSne) 0, ?_⟩
  rintro _ ⟨p, rfl⟩
  by_cases hp : p ≤ P
  · exact le_max_of_le_left
      (Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))
  · have hpos : 0 < ρ ^ p / N p := div_pos (pow_pos hρ p) (hNpos p)
    have hlt1 : ρ ^ p / N p < 1 := by
      have hd := hP p (by omega); rwa [Real.dist_eq, sub_zero, abs_of_pos hpos] at hd
    exact le_max_of_le_right (Real.log_nonpos hpos.le hlt1.le)

private lemma komatsuAssoc_mono_aux {N : ℕ → ℝ} (hNpos : ∀ p, 0 < N p)
    (hlim : ∀ R : ℝ, Tendsto (fun p : ℕ ↦ R ^ p / N p) atTop (𝓝 0))
    {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁) (h₁₂ : ρ₁ ≤ ρ₂) :
    komatsuAssoc N ρ₁ ≤ komatsuAssoc N ρ₂ := by
  have hbdd := komatsuAssoc_bddAbove_aux hNpos hlim (lt_of_lt_of_le h₁ h₁₂)
  exact ciSup_le fun p ↦ (Real.log_le_log (div_pos (pow_pos h₁ p) (hNpos p))
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ h₁.le h₁₂ p) (hNpos p).le)).trans
    (le_ciSup hbdd p)

private lemma tendsto_komatsuAssoc_atTop_aux {N : ℕ → ℝ} (hNpos : ∀ p, 0 < N p)
    (hlim : ∀ R : ℝ, Tendsto (fun p : ℕ ↦ R ^ p / N p) atTop (𝓝 0)) :
    Tendsto (komatsuAssoc N) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (hNpos 1)))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
  simpa [komatsuAssoc_def] using le_ciSup (komatsuAssoc_bddAbove_aux hNpos hlim hρ) 1

private lemma two_mul_komatsuAssoc_le_aux {N : ℕ → ℝ} (hNpos : ∀ p, 0 < N p)
    (hlim : ∀ R : ℝ, Tendsto (fun p : ℕ ↦ R ^ p / N p) atTop (𝓝 0))
    {c H : ℝ} (hc : 1 ≤ c) (hH : 1 ≤ H)
    (hmg : ∀ q₁ q₂ : ℕ, N (q₁ + q₂) ≤ c * H ^ (q₁ + q₂) * N q₁ * N q₂)
    {ρ : ℝ} (hρ : 0 < ρ) :
    2 * komatsuAssoc N ρ ≤ komatsuAssoc N (H * ρ) + Real.log c := by
  have hc0 : 0 < c := by linarith
  have hHρ : 0 < H * ρ := mul_pos (by linarith) hρ
  have hbdd := komatsuAssoc_bddAbove_aux hNpos hlim hHρ
  have hpair : ∀ q₁ q₂ : ℕ, Real.log (ρ ^ q₁ / N q₁) + Real.log (ρ ^ q₂ / N q₂) ≤
      komatsuAssoc N (H * ρ) + Real.log c := fun q₁ q₂ ↦ by
    have h1 : 0 < ρ ^ q₁ / N q₁ := div_pos (pow_pos hρ q₁) (hNpos q₁)
    have h2 : 0 < ρ ^ q₂ / N q₂ := div_pos (pow_pos hρ q₂) (hNpos q₂)
    have hmul : (ρ ^ q₁ / N q₁) * (ρ ^ q₂ / N q₂) ≤ c * ((H * ρ) ^ (q₁ + q₂) / N (q₁ + q₂)) := by
      rw [div_mul_div_comm, ← pow_add, ← mul_div_assoc,
        div_le_div_iff₀ (mul_pos (hNpos q₁) (hNpos q₂)) (hNpos (q₁ + q₂)), mul_pow]
      linarith [mul_le_mul_of_nonneg_left (hmg q₁ q₂) (pow_nonneg hρ.le (q₁ + q₂))]
    have hlog := Real.log_le_log (mul_pos h1 h2) hmul
    rw [Real.log_mul h1.ne' h2.ne',
      Real.log_mul hc0.ne' (div_pos (pow_pos hHρ (q₁ + q₂)) (hNpos (q₁ + q₂))).ne'] at hlog
    have hsup := le_ciSup hbdd (q₁ + q₂); rw [← komatsuAssoc_def] at hsup; linarith
  have hstep1 : ∀ q₂ : ℕ, komatsuAssoc N ρ + Real.log (ρ ^ q₂ / N q₂) ≤
      komatsuAssoc N (H * ρ) + Real.log c := fun q₂ ↦ by
    have hci : komatsuAssoc N ρ ≤
        komatsuAssoc N (H * ρ) + Real.log c - Real.log (ρ ^ q₂ / N q₂) :=
      ciSup_le fun q₁ ↦ by linarith [hpair q₁ q₂]
    linarith
  have hstep2 : komatsuAssoc N ρ ≤ komatsuAssoc N (H * ρ) + Real.log c - komatsuAssoc N ρ :=
    ciSup_le fun q₂ ↦ by linarith [hstep1 q₂]
  linarith

variable {M : ℕ → ℝ}

/-- Upper boundedness of `p ↦ log (ρ ^ p / M p)` for `ρ > 0`. -/
theorem IsKomatsuSeq.komatsuAssoc_bddAbove (hM : IsKomatsuSeq M) {ρ : ℝ} (hρ : 0 < ρ) :
    BddAbove (Set.range fun p : ℕ ↦ Real.log (ρ ^ p / M p)) :=
  komatsuAssoc_bddAbove_aux hM.pos hM.tendsto_pow_div_zero hρ

theorem IsKomatsuSeq.le_komatsuAssoc (hM : IsKomatsuSeq M) {ρ : ℝ} (hρ : 0 < ρ) (p : ℕ) :
    Real.log (ρ ^ p / M p) ≤ komatsuAssoc M ρ :=
  le_ciSup (hM.komatsuAssoc_bddAbove hρ) p

theorem IsKomatsuSeq.komatsuAssoc_nonneg (hM : IsKomatsuSeq M) {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ komatsuAssoc M ρ := by
  simpa [hM.zero_eq] using hM.le_komatsuAssoc hρ 0

theorem IsKomatsuSeq.komatsuAssoc_mono (hM : IsKomatsuSeq M) {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁)
    (h₁₂ : ρ₁ ≤ ρ₂) : komatsuAssoc M ρ₁ ≤ komatsuAssoc M ρ₂ :=
  komatsuAssoc_mono_aux hM.pos hM.tendsto_pow_div_zero h₁ h₁₂

theorem IsKomatsuSeq.monotoneOn_komatsuAssoc (hM : IsKomatsuSeq M) :
    MonotoneOn (komatsuAssoc M) (Set.Ioi 0) :=
  fun _ h₁ _ _ h₁₂ ↦ hM.komatsuAssoc_mono h₁ h₁₂

theorem IsKomatsuSeq.tendsto_komatsuAssoc_atTop (hM : IsKomatsuSeq M) :
    Tendsto (komatsuAssoc M) atTop atTop :=
  tendsto_komatsuAssoc_atTop_aux hM.pos hM.tendsto_pow_div_zero

/-- Upper boundedness of `p ↦ log (ρ ^ p / M^*_p)` for `ρ > 0`. -/
theorem IsKomatsuSeq.komatsuStarAssoc_bddAbove (hM : IsKomatsuSeq M) {ρ : ℝ} (hρ : 0 < ρ) :
    BddAbove (Set.range fun p : ℕ ↦ Real.log (ρ ^ p / komatsuStar M p)) :=
  komatsuAssoc_bddAbove_aux hM.komatsuStar_pos hM.tendsto_pow_div_komatsuStar_zero hρ

theorem IsKomatsuSeq.le_komatsuStarAssoc (hM : IsKomatsuSeq M) {ρ : ℝ} (hρ : 0 < ρ) (p : ℕ) :
    Real.log (ρ ^ p / komatsuStar M p) ≤ komatsuStarAssoc M ρ :=
  le_ciSup (hM.komatsuStarAssoc_bddAbove hρ) p

theorem IsKomatsuSeq.komatsuStarAssoc_nonneg (hM : IsKomatsuSeq M) {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ komatsuStarAssoc M ρ := by
  simpa [hM.komatsuStar_zero] using hM.le_komatsuStarAssoc hρ 0

theorem IsKomatsuSeq.komatsuStarAssoc_mono (hM : IsKomatsuSeq M) {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁)
    (h₁₂ : ρ₁ ≤ ρ₂) : komatsuStarAssoc M ρ₁ ≤ komatsuStarAssoc M ρ₂ :=
  komatsuAssoc_mono_aux hM.komatsuStar_pos hM.tendsto_pow_div_komatsuStar_zero h₁ h₁₂

theorem IsKomatsuSeq.monotoneOn_komatsuStarAssoc (hM : IsKomatsuSeq M) :
    MonotoneOn (komatsuStarAssoc M) (Set.Ioi 0) :=
  fun _ h₁ _ _ h₁₂ ↦ hM.komatsuStarAssoc_mono h₁ h₁₂

theorem IsKomatsuSeq.tendsto_komatsuStarAssoc_atTop (hM : IsKomatsuSeq M) :
    Tendsto (komatsuStarAssoc M) atTop atTop :=
  tendsto_komatsuAssoc_atTop_aux hM.komatsuStar_pos hM.tendsto_pow_div_komatsuStar_zero

/-- Komatsu `(M.2)` doubling inequality for `M(ρ)`: `2 * M(ρ) ≤ M(H * ρ) + log c`. -/
theorem IsKomatsuSeq.two_mul_komatsuAssoc_le (hM : IsKomatsuSeq M) :
    ∃ c ≥ (1 : ℝ), ∃ H ≥ (1 : ℝ), ∀ {ρ : ℝ}, 0 < ρ →
      2 * komatsuAssoc M ρ ≤ komatsuAssoc M (H * ρ) + Real.log c := by
  obtain ⟨c, hc, H, hH, hbd⟩ := hM.moderateGrowth_add
  exact ⟨c, hc, H, hH, fun hρ ↦
    two_mul_komatsuAssoc_le_aux hM.pos hM.tendsto_pow_div_zero hc hH hbd hρ⟩

/-- Komatsu `(M.2)` doubling inequality for `M^*(ρ)`: `2 * M^*(ρ) ≤ M^*(H * ρ) + log c`. -/
theorem IsKomatsuSeq.two_mul_komatsuStarAssoc_le (hM : IsKomatsuSeq M) :
    ∃ c ≥ (1 : ℝ), ∃ H ≥ (1 : ℝ), ∀ {ρ : ℝ}, 0 < ρ →
      2 * komatsuStarAssoc M ρ ≤ komatsuStarAssoc M (H * ρ) + Real.log c := by
  obtain ⟨c, hc, H, hH, hbd⟩ := hM.komatsuStar_moderateGrowth
  exact ⟨c, hc, H, hH, fun hρ ↦ two_mul_komatsuAssoc_le_aux hM.komatsuStar_pos
    hM.tendsto_pow_div_komatsuStar_zero hc hH hbd hρ⟩

/-- Iterated Komatsu `(M.2)` scaling bound for `m * M^*(ρ)` for any `m : ℕ`. -/
theorem IsKomatsuSeq.nat_mul_komatsuStarAssoc_le (hM : IsKomatsuSeq M) (m : ℕ) :
    ∃ c ≥ (1 : ℝ), ∃ H ≥ (1 : ℝ), ∀ {ρ : ℝ}, 0 < ρ →
      (m : ℝ) * komatsuStarAssoc M ρ ≤ komatsuStarAssoc M (H * ρ) + Real.log c := by
  obtain ⟨c₀, hc₀, H₀, hH₀, htwo⟩ := hM.two_mul_komatsuStarAssoc_le
  have hmain : ∀ m : ℕ, ∀ {ρ : ℝ}, 0 < ρ → (m : ℝ) * komatsuStarAssoc M ρ ≤
      komatsuStarAssoc M (H₀ ^ m * ρ) + (m : ℝ) * Real.log c₀ := by
    intro n; induction n with
    | zero => intro ρ hρ; simpa using hM.komatsuStarAssoc_nonneg hρ
    | succ n ih =>
      intro ρ hρ
      have hHpow : 1 ≤ H₀ ^ n := one_le_pow₀ hH₀
      have hmono := hM.komatsuStarAssoc_mono hρ (le_mul_of_one_le_left hρ.le hHpow)
      have hstep := htwo (mul_pos (lt_of_lt_of_le zero_lt_one hHpow) hρ)
      rw [show H₀ * (H₀ ^ n * ρ) = H₀ ^ (n + 1) * ρ by rw [pow_succ']; ring] at hstep
      have ihn := ih hρ; push_cast; linarith
  refine ⟨c₀ ^ m, one_le_pow₀ hc₀, H₀ ^ m, one_le_pow₀ hH₀, fun hρ ↦ ?_⟩
  rw [Real.log_pow]; exact hmain m hρ

/-- Exponential `(M.2)` product absorption on `(0, 1]`:
`exp (M^*(k₁ / ε) + M^*(k₂ / ε)) ≤ C * exp (M^*(k / ε))`. -/
theorem IsKomatsuSeq.isModerateGrowth_exp_komatsuStarAssoc_add (hM : IsKomatsuSeq M)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    ∃ k > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1,
      Real.exp (komatsuStarAssoc M (k₁ / ε) + komatsuStarAssoc M (k₂ / ε)) ≤
        C * Real.exp (komatsuStarAssoc M (k / ε)) := by
  obtain ⟨c, hc, H, hH, htwo⟩ := hM.two_mul_komatsuStarAssoc_le
  have hc0 : 0 < c := by linarith
  have hkmax : 0 < max k₁ k₂ := lt_max_iff.mpr (Or.inl hk₁)
  refine ⟨H * max k₁ k₂, mul_pos (by linarith) hkmax, c, by linarith, fun ε hε ↦ ?_⟩
  have h1 := hM.komatsuStarAssoc_mono (div_pos hk₁ hε.1)
    (div_le_div_of_nonneg_right (le_max_left k₁ k₂) hε.1.le)
  have h2 := hM.komatsuStarAssoc_mono (div_pos hk₂ hε.1)
    (div_le_div_of_nonneg_right (le_max_right k₁ k₂) hε.1.le)
  have hdouble := htwo (div_pos hkmax hε.1)
  rw [show H * (max k₁ k₂ / ε) = H * max k₁ k₂ / ε by ring] at hdouble
  have hexp := Real.exp_le_exp.mpr (by linarith :
    komatsuStarAssoc M (k₁ / ε) + komatsuStarAssoc M (k₂ / ε) ≤
      komatsuStarAssoc M (H * max k₁ k₂ / ε) + Real.log c)
  rw [Real.exp_add (komatsuStarAssoc M (H * max k₁ k₂ / ε)), Real.exp_log hc0] at hexp
  linarith

/-- Exponential `(M.2)` ideal absorption on `(0, 1]`: for any `k₁, k > 0` there exist `k₂ > 0` and
`C ≥ 0` such that `exp (M^*(k₁ / ε) - M^*(k₂ / ε)) ≤ C * exp (-M^*(k / ε))`. -/
theorem IsKomatsuSeq.exp_komatsuStarAssoc_sub_le (hM : IsKomatsuSeq M)
    {k₁ k : ℝ} (hk₁ : 0 < k₁) (hk : 0 < k) :
    ∃ k₂ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1,
      Real.exp (komatsuStarAssoc M (k₁ / ε) - komatsuStarAssoc M (k₂ / ε)) ≤
        C * Real.exp (-komatsuStarAssoc M (k / ε)) := by
  obtain ⟨k₂, hk₂, C, hC, hbd⟩ := hM.isModerateGrowth_exp_komatsuStarAssoc_add hk₁ hk
  refine ⟨k₂, hk₂, C, hC, fun ε hε ↦ ?_⟩
  have hεbd := hbd ε hε; rw [Real.exp_add] at hεbd
  have hpos2 : 0 < Real.exp (komatsuStarAssoc M (k / ε)) := Real.exp_pos _
  rw [Real.exp_sub, Real.exp_neg, div_le_iff₀ (Real.exp_pos _)]
  calc Real.exp (komatsuStarAssoc M (k₁ / ε))
      = (Real.exp (komatsuStarAssoc M (k₁ / ε)) * Real.exp (komatsuStarAssoc M (k / ε))) *
          (Real.exp (komatsuStarAssoc M (k / ε)))⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hpos2.ne', mul_one]
    _ ≤ (C * Real.exp (komatsuStarAssoc M (k₂ / ε))) *
          (Real.exp (komatsuStarAssoc M (k / ε)))⁻¹ :=
        mul_le_mul_of_nonneg_right hεbd (inv_pos.mpr hpos2).le
    _ = C * (Real.exp (komatsuStarAssoc M (k / ε)))⁻¹ *
          Real.exp (komatsuStarAssoc M (k₂ / ε)) := by ring

/-- Polynomial domination on `(0, 1]`: for every `k > 0` and `n : ℕ`,
`ε⁻¹ ^ n ≤ C * exp (M^*(k / ε))`. -/
theorem IsKomatsuSeq.pow_inv_le_mul_exp_komatsuStarAssoc (hM : IsKomatsuSeq M)
    {k : ℝ} (hk : 0 < k) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1,
      (ε : ℝ)⁻¹ ^ n ≤ C * Real.exp (komatsuStarAssoc M (k / ε)) := by
  refine ⟨komatsuStar M n / k ^ n,
    div_nonneg (hM.komatsuStar_pos n).le (pow_nonneg hk.le n), fun ε hε ↦ ?_⟩
  have hterm : (k / ε) ^ n / komatsuStar M n ≤ Real.exp (komatsuStarAssoc M (k / ε)) := by
    have hlog := Real.exp_le_exp.mpr (hM.le_komatsuStarAssoc (div_pos hk hε.1) n)
    rwa [Real.exp_log (div_pos (pow_pos (div_pos hk hε.1) n) (hM.komatsuStar_pos n))] at hlog
  have hmul := mul_le_mul_of_nonneg_left hterm
    (div_nonneg (hM.komatsuStar_pos n).le (pow_nonneg hk.le n))
  have hid : (komatsuStar M n / k ^ n) * ((k / ε) ^ n / komatsuStar M n) = ε⁻¹ ^ n := by
    rw [div_pow, inv_pow]; field_simp [hk.ne', hε.1.ne', hM.komatsuStar_ne_zero n]
  exact hid ▸ hmul

/-- Bridge to `PaperLib.Colombeau.IsNegligibleGrowth`: for any Komatsu weight sequence `M` and
`k > 0`, `ε ↦ exp (-M^*(k / ε))` is negligible on `Set.Ioc (0 : ℝ) 1`. -/
theorem IsKomatsuSeq.isNegligibleGrowth_exp_neg_komatsuStarAssoc (hM : IsKomatsuSeq M)
    {k : ℝ} (hk : 0 < k) :
    IsNegligibleGrowth (fun ε : Ioc (0 : ℝ) 1 ↦ Real.exp (-komatsuStarAssoc M (k / ε))) := by
  intro p
  obtain ⟨C, hC, hbd⟩ := hM.pow_inv_le_mul_exp_komatsuStarAssoc hk p
  refine ⟨C, hC, 1, ⟨zero_lt_one, le_rfl⟩, fun ε _ ↦ ?_⟩
  have hε := hbd ε.1 ε.2
  have hexp_pos : 0 < Real.exp (komatsuStarAssoc M (k / ε.1)) := Real.exp_pos _
  have hεp_pos : 0 < (ε : ℝ) ^ p := pow_pos ε.2.1 p
  rw [inv_pow] at hε; dsimp only; rw [Real.exp_neg, ← one_div, div_le_iff₀ hexp_pos]
  calc (1 : ℝ) = (ε : ℝ) ^ p * ((ε : ℝ) ^ p)⁻¹ := (mul_inv_cancel₀ hεp_pos.ne').symm
    _ ≤ (ε : ℝ) ^ p * (C * Real.exp (komatsuStarAssoc M (k / ε.1))) :=
        mul_le_mul_of_nonneg_left hε hεp_pos.le
    _ = C * (ε : ℝ) ^ p * Real.exp (komatsuStarAssoc M (k / ε.1)) := by ring

end AssocFunctions

/-! ### 3. Gevrey witnesses and non-Komatsu counterexamples -/

/-- The Gevrey sequence `gevreySeq s p = (p!) ^ s` for `s : ℝ`. -/
@[expose]
noncomputable def gevreySeq (s : ℝ) (p : ℕ) : ℝ := (p.factorial : ℝ) ^ s

theorem gevreySeq_def (s : ℝ) (p : ℕ) : gevreySeq s p = (p.factorial : ℝ) ^ s := rfl

@[simp, grind =]
theorem gevreySeq_zero (s : ℝ) : gevreySeq s 0 = 1 := by simp [gevreySeq_def]

theorem gevreySeq_pos (s : ℝ) (p : ℕ) : 0 < gevreySeq s p := by
  rw [gevreySeq_def]; exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos p)) s

theorem gevreySeq_one (p : ℕ) : gevreySeq 1 p = (p.factorial : ℝ) := by simp [gevreySeq_def]

theorem gevreySeq_two (p : ℕ) : gevreySeq 2 p = (p.factorial : ℝ) ^ 2 := by
  rw [gevreySeq_def, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem gevreySeq_three (p : ℕ) : gevreySeq 3 p = (p.factorial : ℝ) ^ 3 := by
  rw [gevreySeq_def, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem monotone_gevreySeq {s : ℝ} (hs : 0 ≤ s) : Monotone (gevreySeq s) := fun _ _ hij ↦ by
  rw [gevreySeq_def, gevreySeq_def]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.factorial_le hij)) hs

/-- Every Gevrey sequence `gevreySeq s` with `s > 1` is a Komatsu weight sequence. -/
theorem isKomatsuSeq_gevrey {s : ℝ} (hs : 1 < s) : IsKomatsuSeq (gevreySeq s) := by
  have hs0 : 0 ≤ s := by linarith
  rw [isKomatsuSeq_iff]
  refine ⟨gevreySeq_zero s, gevreySeq_pos s, fun p hp ↦ ?_, ?_, ?_⟩
  · have hnat : p.factorial ^ 2 ≤ (p - 1).factorial * (p + 1).factorial := by
      have h1 : p.factorial = p * (p - 1).factorial := by
        cases p with | zero => omega | succ n => simp [Nat.factorial_succ]
      calc p.factorial ^ 2 = (p * (p - 1).factorial) * p.factorial := by rw [sq, ← h1]
        _ ≤ ((p + 1) * (p - 1).factorial) * p.factorial :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ p))
        _ = (p - 1).factorial * (p + 1).factorial := by rw [Nat.factorial_succ p]; ring
    have hrpow := Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hnat : (p.factorial : ℝ) ^ 2 ≤ ((p - 1).factorial : ℝ) *
        ((p + 1).factorial : ℝ)) hs0
    rw [← Real.rpow_natCast (p.factorial : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
      mul_comm ((2 : ℕ) : ℝ) s, Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hrpow
    rw [gevreySeq_def, gevreySeq_def, gevreySeq_def]; exact hrpow
  · refine ⟨1, le_rfl, (2 : ℝ) ^ s, Real.one_le_rpow (by norm_num) hs0, fun p q hq ↦ ?_⟩
    have hch_nat : p.factorial ≤ 2 ^ p * q.factorial * (p - q).factorial := by
      have hmul := Nat.mul_le_mul_right (q.factorial * (p - q).factorial)
        (Nat.choose_le_two_pow p q)
      rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hq] at hmul
      simpa [mul_assoc] using hmul
    have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast hch_nat :
        (p.factorial : ℝ) ≤ (2 : ℝ) ^ p * (q.factorial : ℝ) * ((p - q).factorial : ℝ)) hs0
    have h2pow : ((2 : ℝ) ^ p) ^ s = ((2 : ℝ) ^ s) ^ p := by
      rw [← Real.rpow_natCast (2 : ℝ) p, ← Real.rpow_mul (by norm_num),
        mul_comm (p : ℝ) s, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
      Real.mul_rpow (by positivity) (Nat.cast_nonneg _), h2pow] at hrpow
    simpa only [gevreySeq_def, one_mul] using hrpow
  · refine ((summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ s) 1).mpr
      (Real.summable_one_div_nat_rpow.mpr hs)).congr fun p ↦ ?_
    rw [gevreySeq_def, gevreySeq_def, Nat.factorial_succ, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hfac_pos : (0 : ℝ) < (p.factorial : ℝ) ^ s :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos p)) s
    rw [← div_div, div_right_comm, div_self hfac_pos.ne', one_div, Nat.cast_add, Nat.cast_one]

/-- Every Gevrey sequence `gevreySeq s` with `s > 1` is also an
`Ultradifferentiable.IsWeightSeq`. -/
theorem isWeightSeq_gevrey {s : ℝ} (hs : 1 < s) :
    Ultradifferentiable.IsWeightSeq (gevreySeq s) :=
  (isKomatsuSeq_gevrey hs).toIsWeightSeq (monotone_gevreySeq (by linarith))

theorem komatsuStar_gevreySeq_two (p : ℕ) :
    komatsuStar (gevreySeq 2) p = (p.factorial : ℝ) := by
  rw [komatsuStar_def, gevreySeq_two, sq,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))]

theorem komatsuStar_gevreySeq_three (p : ℕ) :
    komatsuStar (gevreySeq 3) p = (p.factorial : ℝ) ^ 2 := by
  rw [komatsuStar_def, gevreySeq_three, pow_succ,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))]

/-- Upper bound for the Gevrey `s = 2` growth function: `M^*(ρ) ≤ ρ` for all `ρ > 0`. -/
theorem komatsuStarAssoc_gevreySeq_two_le {ρ : ℝ} (hρ : 0 < ρ) :
    komatsuStarAssoc (gevreySeq 2) ρ ≤ ρ := by
  rw [komatsuStarAssoc_def]
  refine ciSup_le fun p ↦ ?_
  rw [komatsuStar_gevreySeq_two]
  have hlog := Real.log_le_log
    (div_pos (pow_pos hρ p) (Nat.cast_pos.mpr (Nat.factorial_pos p)))
    (Real.pow_div_factorial_le_exp ρ hρ.le p)
  rwa [Real.log_exp] at hlog

private lemma factorial_le_half_succ_pow (p : ℕ) :
    (p.factorial : ℝ) ≤ ((p + 1 : ℝ) / 2) ^ p := by
  have hprod1 : (p.factorial : ℝ) = ∏ i ∈ Finset.range p, (i + 1 : ℝ) := by
    exact_mod_cast (Finset.prod_range_add_one_eq_factorial p).symm
  have hprod2 : (p.factorial : ℝ) = ∏ i ∈ Finset.range p, ((p - i : ℕ) : ℝ) := by
    have href : (∏ i ∈ Finset.range p, ((p - 1 - i + 1 : ℕ) : ℝ)) =
        ∏ i ∈ Finset.range p, (i + 1 : ℝ) := by
      exact_mod_cast Finset.prod_range_reflect (fun i : ℕ ↦ i + 1) p
    rw [hprod1, ← href]
    exact Finset.prod_congr rfl fun i hi ↦ by
      simp only [Finset.mem_range] at hi; congr 1; omega
  have hsq : (p.factorial : ℝ) ^ 2 ≤ (((p + 1 : ℝ) / 2) ^ p) ^ 2 := by
    calc (p.factorial : ℝ) ^ 2
        = (∏ i ∈ Finset.range p, (i + 1 : ℝ)) * (∏ i ∈ Finset.range p, ((p - i : ℕ) : ℝ)) := by
          rw [sq]; nth_rw 1 [hprod1]; rw [hprod2]
      _ = ∏ i ∈ Finset.range p, (i + 1 : ℝ) * ((p - i : ℕ) : ℝ) := Finset.prod_mul_distrib.symm
      _ ≤ ∏ _i ∈ Finset.range p, ((p + 1 : ℝ) / 2) ^ 2 := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
          have hsum : (i + 1 : ℝ) + ((p - i : ℕ) : ℝ) = p + 1 := by
            rw [Nat.cast_sub (Finset.mem_range.mp hi).le]; ring
          nlinarith [sq_nonneg ((i + 1 : ℝ) - ((p - i : ℕ) : ℝ))]
      _ = (((p + 1 : ℝ) / 2) ^ 2) ^ p := by rw [Finset.prod_const, Finset.card_range]
      _ = (((p + 1 : ℝ) / 2) ^ p) ^ 2 := by rw [← pow_mul, mul_comm 2 p, pow_mul]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Linear lower bound for the Gevrey `s = 2` growth function: `ρ / 2 ≤ M^*(ρ) + 1` for `ρ > 0`. -/
theorem komatsuStarAssoc_gevreySeq_two_ge {ρ : ℝ} (hρ : 0 < ρ) :
    ρ / 2 ≤ komatsuStarAssoc (gevreySeq 2) ρ + 1 := by
  have hK : IsKomatsuSeq (gevreySeq 2) := isKomatsuSeq_gevrey (by norm_num)
  by_cases hρ2 : ρ ≤ 2
  · linarith [hK.komatsuStarAssoc_nonneg hρ]
  · push Not at hρ2
    have hexp_half : Real.exp (1 / 2 : ℝ) < 1.649 := by
      have h1 : Real.exp 1 < (1.649 : ℝ) ^ 2 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp (1 / 2 : ℝ) = Real.sqrt (Real.exp 1) := by
            rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; norm_num
        _ < Real.sqrt ((1.649 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (Real.exp_pos _).le h1
        _ = 1.649 := Real.sqrt_sq (by norm_num)
    by_cases hρ5 : ρ < 5
    · have hle : Real.exp (ρ / 2 - 1) ≤ ρ ^ 2 / 2 := by
        by_cases hρ3 : ρ ≤ 3
        · have h1 := Real.exp_le_exp.mpr (by linarith : ρ / 2 - 1 ≤ 1 / 2)
          have h2 : (1.649 : ℝ) ≤ ρ ^ 2 / 2 := by nlinarith
          linarith
        · push Not at hρ3
          have he : Real.exp (3 / 2 : ℝ) = Real.exp 1 * Real.exp (1 / 2 : ℝ) := by
            rw [← Real.exp_add]; norm_num
          have h32 : Real.exp (3 / 2 : ℝ) < 9 / 2 := by
            nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
          have h2 := Real.exp_le_exp.mpr (by linarith : ρ / 2 - 1 ≤ 3 / 2)
          have h3 : (9 / 2 : ℝ) ≤ ρ ^ 2 / 2 := by nlinarith
          linarith
      have hlog : ρ / 2 - 1 ≤ Real.log (ρ ^ 2 / komatsuStar (gevreySeq 2) 2) := by
        rw [komatsuStar_gevreySeq_two]
        simpa [Nat.factorial_two, Nat.cast_ofNat] using
          (Real.log_le_log (Real.exp_pos _) hle).trans_eq' (Real.log_exp _)
      linarith [hK.le_komatsuStarAssoc hρ 2]
    · push Not at hρ5
      let p : ℕ := Nat.floor ρ
      have hp_le : (p : ℝ) ≤ ρ := Nat.floor_le hρ.le
      have hp_gt : ρ - 1 < (p : ℝ) := by linarith [Nat.lt_floor_add_one ρ]
      have hp5 : 5 ≤ p := Nat.le_floor hρ5
      have hp_pos : 0 < (p : ℝ) := by positivity
      have hratio : (5 / 3 : ℝ) ≤ ρ / ((p + 1 : ℝ) / 2) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hterm : (5 / 3 : ℝ) ^ p ≤ ρ ^ p / komatsuStar (gevreySeq 2) p := by
        rw [komatsuStar_gevreySeq_two]
        have hpow : (5 / 3 : ℝ) ^ p ≤ ρ ^ p / ((p + 1 : ℝ) / 2) ^ p :=
          (pow_le_pow_left₀ (by norm_num) hratio p).trans_eq (div_pow _ _ _)
        exact hpow.trans (div_le_div_of_nonneg_left (pow_nonneg hρ.le p)
          (Nat.cast_pos.mpr (Nat.factorial_pos p)) (factorial_le_half_succ_pow p))
      have hlog_53 : (1 / 2 : ℝ) < Real.log (5 / 3 : ℝ) := by
        have h := Real.log_lt_log (Real.exp_pos _) (by linarith : Real.exp (1 / 2 : ℝ) < 5 / 3)
        rwa [Real.log_exp] at h
      have h1 := Real.log_le_log (by positivity) hterm; rw [Real.log_pow] at h1
      have h2 := mul_le_mul_of_nonneg_left hlog_53.le hp_pos.le
      linarith [hK.le_komatsuStarAssoc hρ p]

/-- Sublinear upper bound for the Gevrey `s = 3` growth function: `M^*(ρ) ≤ 2 * √ρ` for `ρ > 0`. -/
theorem komatsuStarAssoc_gevreySeq_three_le {ρ : ℝ} (hρ : 0 < ρ) :
    komatsuStarAssoc (gevreySeq 3) ρ ≤ 2 * Real.sqrt ρ := by
  rw [komatsuStarAssoc_def]; refine ciSup_le fun p ↦ ?_; rw [komatsuStar_gevreySeq_three]
  have hsq : ρ ^ p / (p.factorial : ℝ) ^ 2 = ((Real.sqrt ρ) ^ p / (p.factorial : ℝ)) ^ 2 := by
    rw [div_pow, ← pow_mul, mul_comm p 2, pow_mul, Real.sq_sqrt hρ.le]
  have hsq_le : ρ ^ p / (p.factorial : ℝ) ^ 2 ≤ Real.exp (2 * Real.sqrt ρ) := by
    rw [hsq, show 2 * Real.sqrt ρ = ((2 : ℕ) : ℝ) * Real.sqrt ρ by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀
      (div_nonneg (pow_nonneg (Real.sqrt_nonneg ρ) p) (Nat.cast_nonneg _))
      (Real.pow_div_factorial_le_exp (Real.sqrt ρ) (Real.sqrt_nonneg ρ) p) 2
  have hlog := Real.log_le_log
    (div_pos (pow_pos hρ p) (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos p)) 2)) hsq_le
  rwa [Real.log_exp] at hlog

/-- Separation of the Gevrey `s = 2` and `s = 3` scales: at arbitrary positive rescalings,
`M^*_{s=2}` dominates `M^*_{s=3}` by arbitrarily large additive margins. -/
theorem komatsuStarAssoc_gevreySeq_three_lt_two {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (C : ℝ) :
    ∃ ρ > (0 : ℝ),
      C + komatsuStarAssoc (gevreySeq 3) (k₁ * ρ) < komatsuStarAssoc (gevreySeq 2) (k₂ * ρ) := by
  let t : ℝ := max 1 ((4 * Real.sqrt k₁ + 2 * max C 0 + 4) / k₂)
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht0 : 0 < t := by linarith
  refine ⟨t ^ 2, pow_pos ht0 2, ?_⟩
  have h3 := komatsuStarAssoc_gevreySeq_three_le (mul_pos hk₁ (pow_pos ht0 2))
  have h2 := komatsuStarAssoc_gevreySeq_two_ge (mul_pos hk₂ (pow_pos ht0 2))
  have hsqrt : Real.sqrt (k₁ * t ^ 2) = Real.sqrt k₁ * t := by
    rw [Real.sqrt_mul hk₁.le, Real.sqrt_sq ht0.le]
  have hk₂t : 4 * Real.sqrt k₁ + 2 * max C 0 + 4 ≤ k₂ * t := by
    rw [mul_comm k₂ t]; exact (div_le_iff₀ hk₂).mp (le_max_right 1 _)
  have hk₂t2 : (4 * Real.sqrt k₁ + 2 * max C 0 + 4) * t ≤ k₂ * t ^ 2 := by
    rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hk₂t ht0.le
  have hCt : max C 0 + 2 ≤ (max C 0 + 2) * t := le_mul_of_one_le_right (by positivity) ht1
  linarith [le_max_left C 0]

/-- The constant weight `M_p = 1` fails `(M.3)` and is not a Komatsu weight sequence. -/
theorem not_isKomatsuSeq_const_one : ¬ IsKomatsuSeq (fun _ : ℕ ↦ (1 : ℝ)) := by
  intro h
  have hsum : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by simpa only [div_one] using h.summable_ratio
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)

/-- The Gevrey `s = 1` sequence `gevreySeq 1 p = p!` fails `(M.3)` (the harmonic series diverges)
and is not a Komatsu weight sequence. -/
theorem not_isKomatsuSeq_gevrey_one : ¬ IsKomatsuSeq (gevreySeq 1) := by
  intro h
  have hsum : Summable (fun p : ℕ ↦ 1 / ((p + 1 : ℕ) : ℝ)) := by
    refine h.summable_ratio.congr fun p ↦ ?_
    rw [gevreySeq_one, gevreySeq_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p), (by positivity : (p : ℝ) + 1 ≠ 0)]
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hsum)

/-- The factorial sequence `p ↦ (p! : ℝ)` is not a Komatsu weight sequence. -/
theorem not_isKomatsuSeq_factorial : ¬ IsKomatsuSeq (fun p : ℕ ↦ (p.factorial : ℝ)) := by
  rw [show (fun p : ℕ ↦ (p.factorial : ℝ)) = gevreySeq 1 by ext p; exact (gevreySeq_one p).symm]
  exact not_isKomatsuSeq_gevrey_one

end PaperLib.Colombeau
