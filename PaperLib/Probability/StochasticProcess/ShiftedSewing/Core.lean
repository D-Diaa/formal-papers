module

public import PaperLib.Probability.Martingale.BurkholderDavisGundy
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Shifted Stochastic Sewing: Core Martingale-Difference & Dyadic Estimates

This internal support module establishes the explicit universal constants
(`ProbabilityTheory.shiftedSewingExponent`, `ProbabilityTheory.shiftedSewingConst₁`,
`ProbabilityTheory.shiftedSewingConst₂`, `ProbabilityTheory.shiftedSewingPartitionConst`) and the
strided Burkholder–Davis–Gundy martingale-difference and dyadic-telescoping estimates used to
prove the shifted stochastic sewing lemma in
`PaperLib.Probability.StochasticProcess.ShiftedSewing.Basic`.

## Main declarations

* `ProbabilityTheory.shiftedSewingExponent`, `ProbabilityTheory.shiftedSewingExponent_def`,
  `ProbabilityTheory.shiftedSewingExponent_pos`.
* `ProbabilityTheory.shiftedSewingConst₁`, `ProbabilityTheory.shiftedSewingConst₁_def`,
  `ProbabilityTheory.shiftedSewingConst₁_pos`.
* `ProbabilityTheory.shiftedSewingConst₂`, `ProbabilityTheory.shiftedSewingConst₂_def`,
  `ProbabilityTheory.shiftedSewingConst₂_pos`.
* `ProbabilityTheory.shiftedSewingPartitionConst`,
  `ProbabilityTheory.shiftedSewingPartitionConst_def`,
  `ProbabilityTheory.shiftedSewingPartitionConst_pos`.
* Internal helper lemmas for dyadic lag telescoping, strided BDG bounds, and partition-class sums.
-/

public section

open Filter Set MeasureTheory
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### Explicit constants and elementary scalar inequalities -/

section ConstantsAndScalarHelpers

/-- Internal slack parameter $\eta > 0$ used in the shifted sewing constants and bounds. -/
noncomputable def sewingSlack (α β₂ : ℝ) : ℝ :=
  min (min (β₂ - 1) (β₂ - α - 1 / 2) / 2) (1 / 4)

/-- Definitional formula for `sewingSlack`. -/
theorem sewingSlack_def (α β₂ : ℝ) :
    sewingSlack α β₂ = min (min (β₂ - 1) (β₂ - α - 1 / 2) / 2) (1 / 4) := (rfl)

@[simp]
theorem min_sewingSlack_quarter (α β₂ : ℝ) :
    min (sewingSlack α β₂) (4⁻¹ : ℝ) = sewingSlack α β₂ :=
  min_eq_left ((min_le_right _ _).trans (by norm_num))

/-- Internal unconditional BDG constant factor $C_{B,1}(p, M)$. -/
noncomputable def sewingCB1 (p M : ℝ) : ℝ :=
  let K := Nat.ceil (2 * M) + 1
  (K : ℝ) + 2 * MeasureTheory.discreteBdgConst p ^ (1 / p) * Real.sqrt ((K : ℝ) + 1)

/-- Internal conditional BDG constant factor $C_{B,2}(p, \alpha, M, \eta)$. -/
noncomputable def sewingCB2 (p α M η : ℝ) : ℝ :=
  let γ := max (1 / 2 - α) 0 + η; let K := Nat.ceil (2 * M) + 1
  (2 : ℝ) ^ α / η + 2 * MeasureTheory.discreteBdgConst p ^ (1 / p) *
    (K : ℝ) ^ (1 / 2 - α) * (2 : ℝ) ^ α * (2 / (K : ℝ)) ^ γ / ((2 : ℝ) ^ γ - 1)

/-- Explicit mesh-convergence exponent $\delta > 0$ depending only on $\alpha, \beta_1, \beta_2$. -/
noncomputable def shiftedSewingExponent (α β₁ β₂ : ℝ) : ℝ :=
  min (β₁ - 1 / 2) (min (min (β₂ - 1) (β₂ - α - 1 / 2) / 2) (1 / 4))

/-- Definitional formula for `shiftedSewingExponent`. -/
theorem shiftedSewingExponent_def (α β₁ β₂ : ℝ) :
    shiftedSewingExponent α β₁ β₂ =
      min (β₁ - 1 / 2) (min (min (β₂ - 1) (β₂ - α - 1 / 2) / 2) (1 / 4)) := (rfl)

@[simp]
theorem min_shiftedSewingExponent_quarter (α β₁ β₂ : ℝ) :
    min (shiftedSewingExponent α β₁ β₂) (4⁻¹ : ℝ) = shiftedSewingExponent α β₁ β₂ :=
  min_eq_left (((min_le_right _ _).trans (min_le_right _ _)).trans (by norm_num))

/-- The shifted sewing mesh exponent is strictly positive. -/
theorem shiftedSewingExponent_pos {α β₁ β₂ : ℝ} (hβ₁ : 1 < 2 * β₁)
    (hβα : 1 < 2 * (β₂ - α)) (hβ₂ : 1 < β₂) : 0 < shiftedSewingExponent α β₁ β₂ :=
  lt_min (by linarith) (lt_min (div_pos (lt_min (by linarith) (by linarith)) two_pos) (by norm_num))

/-- Explicit universal constant $C_1 > 0$ in the unconditional increment bound of the shifted
stochastic sewing lemma, depending only on $p, \alpha, \beta_1, \beta_2, M$. -/
noncomputable def shiftedSewingConst₁ (p α β₁ β₂ M : ℝ) : ℝ :=
  let η := min (min (β₂ - 1) (β₂ - α - 1 / 2) / 2) (1 / 4)
  let γ := max (1 / 2 - α) 0 + η; let K := Nat.ceil (2 * M) + 1
  let Cp := MeasureTheory.discreteBdgConst p ^ (1 / p)
  (((K : ℝ) + 2 * Cp * Real.sqrt ((K : ℝ) + 1)) / (1 - (2 : ℝ) ^ (-(β₁ - 1 / 2))) + 1) /
      (1 - (2 : ℝ) ^ (-β₁)) +
    ((2 : ℝ) ^ α / η + 2 * Cp * (K : ℝ) ^ (1 / 2 - α) * (2 : ℝ) ^ α *
      (2 / (K : ℝ)) ^ γ / ((2 : ℝ) ^ γ - 1)) / (1 - (2 : ℝ) ^ (-η)) /
      (1 - (2 : ℝ) ^ (-(β₂ - α))) + 2

/-- Definitional formula for `shiftedSewingConst₁`. -/
theorem shiftedSewingConst₁_def (p α β₁ β₂ M : ℝ) :
    shiftedSewingConst₁ p α β₁ β₂ M =
      let η := min (min (β₂ - 1) (β₂ - α - 1 / 2) / 2) (1 / 4)
      let γ := max (1 / 2 - α) 0 + η; let K := Nat.ceil (2 * M) + 1
      let Cp := MeasureTheory.discreteBdgConst p ^ (1 / p)
      (((K : ℝ) + 2 * Cp * Real.sqrt ((K : ℝ) + 1)) / (1 - (2 : ℝ) ^ (-(β₁ - 1 / 2))) + 1) /
          (1 - (2 : ℝ) ^ (-β₁)) +
        ((2 : ℝ) ^ α / η + 2 * Cp * (K : ℝ) ^ (1 / 2 - α) * (2 : ℝ) ^ α *
          (2 / (K : ℝ)) ^ γ / ((2 : ℝ) ^ γ - 1)) / (1 - (2 : ℝ) ^ (-η)) /
          (1 - (2 : ℝ) ^ (-(β₂ - α))) + 2 := (rfl)

/-- Explicit universal constant $C_2 > 0$ in the conditional expectation bound of the shifted
stochastic sewing lemma, depending only on $\beta_2$. -/
noncomputable def shiftedSewingConst₂ (β₂ : ℝ) : ℝ :=
  (1 / (1 - (2 : ℝ) ^ (-(β₂ - 1))) + 1) / (1 - (2 : ℝ) ^ (-β₂)) + 2

/-- Definitional formula for `shiftedSewingConst₂`. -/
theorem shiftedSewingConst₂_def (β₂ : ℝ) :
    shiftedSewingConst₂ β₂ =
      (1 / (1 - (2 : ℝ) ^ (-(β₂ - 1))) + 1) / (1 - (2 : ℝ) ^ (-β₂)) + 2 := (rfl)

/-- Explicit universal constant $C_3 > 0$ in the arbitrary-partition Riemann-sum convergence bound
of the shifted stochastic sewing lemma, depending only on $p, \alpha, \beta_1, \beta_2, M, T$. -/
noncomputable def shiftedSewingPartitionConst (p α β₁ β₂ M T : ℝ) : ℝ :=
  let η := min (min (β₂ - 1) (β₂ - α - 1 / 2) / 2) (1 / 4)
  let γ := max (1 / 2 - α) 0 + η; let δ := shiftedSewingExponent α β₁ β₂
  let K := Nat.ceil (2 * M) + 1; let Cp := MeasureTheory.discreteBdgConst p ^ (1 / p)
  (((K : ℝ) + 2 * Cp * Real.sqrt ((K : ℝ) + 1)) * shiftedSewingConst₁ p α β₁ β₂ M *
      Real.sqrt (2 * T) * (T ^ (β₁ - 1 / 2 - δ) + T ^ (β₂ - α - 1 / 2 - δ)) +
    ((2 : ℝ) ^ α / η + 2 * Cp * (K : ℝ) ^ (1 / 2 - α) * (2 : ℝ) ^ α *
      (2 / (K : ℝ)) ^ γ / ((2 : ℝ) ^ γ - 1)) * shiftedSewingConst₂ β₂ *
      (2 * T) ^ (1 / 2 + γ) * T ^ (β₂ - α - (1 / 2 + γ) - δ)) / (1 - (2 : ℝ) ^ (-δ))

/-- Definitional formula for `shiftedSewingPartitionConst`. -/
theorem shiftedSewingPartitionConst_def (p α β₁ β₂ M T : ℝ) :
    shiftedSewingPartitionConst p α β₁ β₂ M T =
      let η := min (min (β₂ - 1) (β₂ - α - 1 / 2) / 2) (1 / 4)
      let γ := max (1 / 2 - α) 0 + η; let δ := shiftedSewingExponent α β₁ β₂
      let K := Nat.ceil (2 * M) + 1; let Cp := MeasureTheory.discreteBdgConst p ^ (1 / p)
      (((K : ℝ) + 2 * Cp * Real.sqrt ((K : ℝ) + 1)) * shiftedSewingConst₁ p α β₁ β₂ M *
          Real.sqrt (2 * T) * (T ^ (β₁ - 1 / 2 - δ) + T ^ (β₂ - α - 1 / 2 - δ)) +
        ((2 : ℝ) ^ α / η + 2 * Cp * (K : ℝ) ^ (1 / 2 - α) * (2 : ℝ) ^ α *
          (2 / (K : ℝ)) ^ γ / ((2 : ℝ) ^ γ - 1)) * shiftedSewingConst₂ β₂ *
          (2 * T) ^ (1 / 2 + γ) * T ^ (β₂ - α - (1 / 2 + γ) - δ)) / (1 - (2 : ℝ) ^ (-δ)) := (rfl)

lemma sewing_aux_pos {p α β₂ M : ℝ} (hβα : 1 < 2 * (β₂ - α)) (hβ₂ : 1 < β₂) :
    0 < sewingSlack α β₂ ∧ sewingSlack α β₂ ≤ 1 / 4 ∧ 0 < sewingCB1 p M ∧
    0 < sewingCB2 p α M (sewingSlack α β₂) ∧
    sewingSlack α β₂ ≤ (β₂ - α) - (1 / 2 + (max (1 / 2 - α) 0 + sewingSlack α β₂)) := by
  have hη : 0 < sewingSlack α β₂ :=
    lt_min (div_pos (lt_min (by linarith) (by linarith)) two_pos) (by norm_num)
  have h2γ : 0 < (2 : ℝ) ^ (max (1 / 2 - α) 0 + sewingSlack α β₂) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow one_lt_two (by positivity))
  have hCp : 0 < MeasureTheory.discreteBdgConst p ^ (1 / p) :=
    Real.rpow_pos_of_pos (MeasureTheory.discreteBdgConst_pos p) _
  have hK : (0 : ℝ) < ((Nat.ceil (2 * M) + 1 : ℕ) : ℝ) := by positivity
  refine ⟨hη, min_le_right _ _, by dsimp only [sewingCB1]; positivity,
    by dsimp only [sewingCB2]; positivity, ?_⟩
  have h1 : sewingSlack α β₂ ≤ (β₂ - 1) / 2 :=
    (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have h2 : sewingSlack α β₂ ≤ (β₂ - α - 1 / 2) / 2 :=
    (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  rcases le_total (1 / 2 - α) 0 with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

lemma one_sub_two_neg_pos {d : ℝ} (hd : 0 < d) : 0 < 1 - (2 : ℝ) ^ (-d) :=
  sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))

lemma shiftedSewingConst₁_eq (p α β₁ β₂ M : ℝ) :
    shiftedSewingConst₁ p α β₁ β₂ M =
      (sewingCB1 p M / (1 - (2 : ℝ) ^ (-(β₁ - 1 / 2))) + 1) / (1 - (2 : ℝ) ^ (-β₁)) +
        sewingCB2 p α M (sewingSlack α β₂) / (1 - (2 : ℝ) ^ (-sewingSlack α β₂)) /
          (1 - (2 : ℝ) ^ (-(β₂ - α))) + 2 := by
  rw [shiftedSewingConst₁_def]; rfl

lemma shiftedSewingPartitionConst_eq (p α β₁ β₂ M T : ℝ) :
    shiftedSewingPartitionConst p α β₁ β₂ M T =
      (sewingCB1 p M * shiftedSewingConst₁ p α β₁ β₂ M * Real.sqrt (2 * T) *
          (T ^ (β₁ - 1 / 2 - shiftedSewingExponent α β₁ β₂) +
            T ^ (β₂ - α - 1 / 2 - shiftedSewingExponent α β₁ β₂)) +
        sewingCB2 p α M (sewingSlack α β₂) * shiftedSewingConst₂ β₂ *
          (2 * T) ^ (1 / 2 + (max (1 / 2 - α) 0 + sewingSlack α β₂)) *
          T ^ (β₂ - α - (1 / 2 + (max (1 / 2 - α) 0 + sewingSlack α β₂)) -
            shiftedSewingExponent α β₁ β₂)) /
        (1 - (2 : ℝ) ^ (-shiftedSewingExponent α β₁ β₂)) := by
  rw [shiftedSewingPartitionConst_def]; rfl

lemma shiftedSewingConst₁_ge_two {p α β₁ β₂ M : ℝ} (hβ₁ : 1 < 2 * β₁)
    (hβα : 1 < 2 * (β₂ - α)) (hβ₂ : 1 < β₂) : 2 ≤ shiftedSewingConst₁ p α β₁ β₂ M := by
  obtain ⟨hη, _, hCB1, hCB2, _⟩ := sewing_aux_pos (p := p) (M := M) hβα hβ₂
  have := one_sub_two_neg_pos (by linarith : 0 < β₁ - 1 / 2)
  have := one_sub_two_neg_pos (by linarith : 0 < β₁)
  have := one_sub_two_neg_pos hη; have := one_sub_two_neg_pos (by linarith : 0 < β₂ - α)
  rw [shiftedSewingConst₁_eq]; exact le_add_of_nonneg_left (by positivity)

/-- The unconditional shifted sewing constant `shiftedSewingConst₁` is strictly positive. -/
theorem shiftedSewingConst₁_pos {p α β₁ β₂ M : ℝ} (hβ₁ : 1 < 2 * β₁)
    (hβα : 1 < 2 * (β₂ - α)) (hβ₂ : 1 < β₂) : 0 < shiftedSewingConst₁ p α β₁ β₂ M :=
  two_pos.trans_le (shiftedSewingConst₁_ge_two hβ₁ hβα hβ₂)

lemma shiftedSewingConst₂_ge_two {β₂ : ℝ} (hβ₂ : 1 < β₂) : 2 ≤ shiftedSewingConst₂ β₂ := by
  have := one_sub_two_neg_pos (by linarith : 0 < β₂ - 1)
  have := one_sub_two_neg_pos (by linarith : 0 < β₂)
  rw [shiftedSewingConst₂_def]; exact le_add_of_nonneg_left (by positivity)

/-- The conditional shifted sewing constant `shiftedSewingConst₂` is strictly positive. -/
theorem shiftedSewingConst₂_pos {β₂ : ℝ} (hβ₂ : 1 < β₂) : 0 < shiftedSewingConst₂ β₂ :=
  two_pos.trans_le (shiftedSewingConst₂_ge_two hβ₂)

/-- The partition Riemann-sum constant `shiftedSewingPartitionConst` is strictly positive. -/
theorem shiftedSewingPartitionConst_pos {p α β₁ β₂ M T : ℝ} (hT : 0 < T)
    (hβ₁ : 1 < 2 * β₁) (hβα : 1 < 2 * (β₂ - α)) (hβ₂ : 1 < β₂) :
    0 < shiftedSewingPartitionConst p α β₁ β₂ M T := by
  obtain ⟨_, _, hCB1, hCB2, _⟩ := sewing_aux_pos (p := p) (M := M) hβα hβ₂
  have := one_sub_two_neg_pos (shiftedSewingExponent_pos hβ₁ hβα hβ₂)
  have := shiftedSewingConst₁_pos (p := p) (M := M) hβ₁ hβα hβ₂
  have := shiftedSewingConst₂_pos hβ₂
  rw [shiftedSewingPartitionConst_eq]; positivity

lemma sum_Ico_eq_sum_range_add {M : Type*} [AddCommMonoid M] (f : ℕ → M) {a b : ℕ}
    (hab : a ≤ b) : ∑ k ∈ Finset.Ico a b, f k = ∑ j ∈ Finset.range (b - a), f (j + a) := by
  refine Finset.sum_bij (fun k _ ↦ k - a) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
    (fun j hj ↦ ⟨j + a, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
      by omega⟩) (fun k hk ↦ by rw [Nat.sub_add_cancel (Finset.mem_Ico.mp hk).1])
  · rw [Finset.mem_range]; have := Finset.mem_Ico.mp hk; omega
  · have := Finset.mem_Ico.mp hk₁; have := Finset.mem_Ico.mp hk₂; omega

lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (g : ℕ → M) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), g j = ∑ j ∈ Finset.range m, (g (2 * j) + g (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, add_assoc]

lemma sum_fin_telesc {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.succ_castSucc]
    rw [ih (fun k ↦ f k.castSucc), Fin.castSucc_zero, Fin.succ_last]; ring

private lemma sum_range_eq_sum_range_div_mod {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    {S N : ℕ} (hS : 1 ≤ S) : ∑ k ∈ Finset.range N, f k =
      ∑ r ∈ Finset.range S, ∑ j ∈ Finset.range N, if j * S + r < N then f (j * S + r) else 0 := by
  rw [Finset.sum_comm]
  have hbij : ∑ k ∈ Finset.range N, f k =
      ∑ q ∈ (Finset.range N ×ˢ Finset.range S).filter (fun q ↦ q.1 * S + q.2 < N),
        f (q.1 * S + q.2) := by
    refine Finset.sum_bij (fun k _ ↦ (k / S, k % S)) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ ?_)
      (fun q hq ↦ ?_) (fun k _ ↦ by simp [mul_comm, Nat.div_add_mod])
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨(Nat.div_le_self k S).trans_lt (Finset.mem_range.mp hk), Nat.mod_lt k (by omega)⟩,
        by rw [mul_comm, Nat.div_add_mod]; exact Finset.mem_range.mp hk⟩
    · have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp only at h1 h2
      rw [← Nat.div_add_mod k₁ S, ← Nat.div_add_mod k₂ S, h1, h2]
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
      refine ⟨q.1 * S + q.2, Finset.mem_range.mpr hq.2, Prod.ext ?_ ?_⟩
      · dsimp only; rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hq.1.2, add_zero]
      · dsimp only; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hq.1.2]
  rw [hbij, Finset.sum_filter, Finset.sum_product]

private lemma sum_geom_two_rpow_le {γ : ℝ} (hγ : 0 < γ) (R : ℕ) :
    ∑ r ∈ Finset.range R, ((2 : ℝ) ^ r) ^ γ ≤ ((2 : ℝ) ^ R) ^ γ / ((2 : ℝ) ^ γ - 1) := by
  have hq : (1 : ℝ) < (2 : ℝ) ^ γ := Real.one_lt_rpow one_lt_two hγ
  have hrew : ∀ r : ℕ, ((2 : ℝ) ^ r) ^ γ = ((2 : ℝ) ^ γ) ^ r := fun r ↦ by
    rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul zero_le_two, mul_comm,
      Real.rpow_mul zero_le_two, Real.rpow_natCast]
  simp_rw [hrew, geom_sum_eq hq.ne']; rw [← hrew R]
  exact div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr hq.le)

lemma sum_geom_two_neg_rpow_le {d : ℝ} (hd : 0 < d) (R : ℕ) :
    ∑ r ∈ Finset.range R, ((2 : ℝ) ^ (-d)) ^ r ≤ 1 / (1 - (2 : ℝ) ^ (-d)) := by
  have hq : (2 : ℝ) ^ (-d) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  rw [geom_sum_eq hq.ne, show ((2 : ℝ) ^ (-d)) ^ R - 1 = -(1 - ((2 : ℝ) ^ (-d)) ^ R) by ring,
    show (2 : ℝ) ^ (-d) - 1 = -(1 - (2 : ℝ) ^ (-d)) by ring, neg_div_neg_eq]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ (-d)) R])
    (sub_pos.mpr hq).le

private lemma sum_Ico_neg_rpow_le {α η : ℝ} (hα : 0 ≤ α) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (N : ℕ) :
    ∑ k ∈ Finset.Ico 1 N, (k : ℝ) ^ (-α) ≤ (N : ℝ) ^ (1 - min α (1 - η)) / η := by
  set α' : ℝ := min α (1 - η); have hα'0 : 0 ≤ α' := le_min hα (by linarith)
  have h1α : η ≤ 1 - α' := by linarith [min_le_right α (1 - η)]
  have h1α_pos : 0 < 1 - α' := hη0.trans_le h1α
  rcases eq_or_ne N 0 with rfl | hN0; · simp [Real.zero_rpow h1α_pos.ne']
  have hstep : ∑ k ∈ Finset.Ico 1 N, (k : ℝ) ^ (-α) ≤
      ∑ k ∈ Finset.Ico 1 N, (((k : ℝ) ^ (1 - α') - ((k - 1 : ℕ) : ℝ) ^ (1 - α')) / (1 - α')) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have h1 := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1 : (1 : ℝ) ≤ (k : ℝ))
      (neg_le_neg (min_le_left α (1 - η)))
    have ham := Real.geom_mean_le_arith_mean2_weighted h1α_pos.le hα'0
      (div_nonneg (Nat.cast_nonneg (k - 1)) hk_pos.le) zero_le_one (sub_add_cancel 1 α')
    rw [Real.one_rpow, mul_one, Real.div_rpow (Nat.cast_nonneg _) hk_pos.le] at ham
    have hmul := mul_le_mul_of_nonneg_right ham (Real.rpow_nonneg hk_pos.le (1 - α'))
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hk_pos _).ne'] at hmul
    have hsub1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk1
      linarith
    have hmul' : ((k - 1 : ℕ) : ℝ) ^ (1 - α') ≤ (k : ℝ) ^ (1 - α') - (1 - α') * (k : ℝ) ^ (-α') :=
      hmul.trans_eq (by
        rw [hsub1, sub_div, div_self hk_pos.ne',
          show ((1 - α') * (1 - 1 / (k : ℝ)) + α' * 1) * (k : ℝ) ^ (1 - α') =
            (k : ℝ) ^ (1 - α') - (1 - α') * ((k : ℝ) ^ (-1 : ℝ) * (k : ℝ) ^ (1 - α')) by
            rw [Real.rpow_neg_one]; ring,
          ← Real.rpow_add hk_pos, show -1 + (1 - α') = -α' by ring])
    exact h1.trans ((le_div_iff₀ h1α_pos).mpr (by linarith))
  have htelesc : ∑ k ∈ Finset.Ico 1 N,
      (((k : ℝ) ^ (1 - α') - ((k - 1 : ℕ) : ℝ) ^ (1 - α')) / (1 - α')) =
      ((N - 1 : ℕ) : ℝ) ^ (1 - α') / (1 - α') := by
    rw [← Finset.sum_div, sum_Ico_eq_sum_range_add _ (Nat.pos_of_ne_zero hN0)]; congr 1
    simpa [Nat.cast_zero, Real.zero_rpow h1α_pos.ne'] using
      Finset.sum_range_sub (fun j : ℕ ↦ (j : ℝ) ^ (1 - α')) (N - 1)
  exact hstep.trans (htelesc.le.trans ((div_le_div_of_nonneg_right (Real.rpow_le_rpow
    (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le N 1) h1α_pos.le) h1α_pos.le).trans
    (div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg N) _) hη0 h1α)))

end ConstantsAndScalarHelpers

/-! ### Martingale-difference and strided $L^p$ BDG inequalities ($p \ge 2$) -/

section MartingaleDifferenceBDG

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma eLpNorm_finsetSum_le {ι : Type*} {s : Finset ι} {f : ι → Ω → ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) : eLpNorm (fun ω ↦ ∑ i ∈ s, f i ω) p P ≤ ∑ i ∈ s, eLpNorm (f i) p P := by
  rw [show (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i by ext ω; simp]; exact eLpNorm_sum_le hp

private lemma eLpNorm_toReal_rpow_eq_integral {f : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) P) :
    (eLpNorm f (ENNReal.ofReal p) P).toReal ^ p = ∫ ω, |f ω| ^ p ∂P := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have h1 : eLpNorm f (ENNReal.ofReal p) P = (∫⁻ ω, ‖f ω‖ₑ ^ p ∂P) ^ (1 / p) := by
    rw [eLpNorm_eq_eLpNorm' hp_ne0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp0.le]
  have hint : Integrable (fun ω ↦ |f ω| ^ p) P := by
    have := (integrable_norm_rpow_iff hf.aestronglyMeasurable hp_ne0 ENNReal.ofReal_ne_top).mpr hf
    rw [ENNReal.toReal_ofReal hp0.le] at this
    exact this.congr (.of_forall fun ω ↦ by simp [Real.norm_eq_abs])
  have hlint : ∫⁻ ω, ‖f ω‖ₑ ^ p ∂P = ENNReal.ofReal (∫ ω, |f ω| ^ p ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun ω ↦ by positivity)]
    exact lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  rw [h1, hlint, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity),
    ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), one_div_mul_cancel hp0.ne',
    Real.rpow_one]

lemma eLpNorm_le_of_tendsto_zero {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {p B : ℝ} {ε : ℕ → ℝ}
    (hp : 1 ≤ p) (hB : 0 ≤ B) (hε0 : ∀ n, 0 ≤ ε n)
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal p) P) (hg : MemLp g (ENNReal.ofReal p) P)
    (hε : Tendsto ε atTop (nhds 0))
    (htend : Tendsto (fun n ↦ (eLpNorm (fun ω ↦ f n ω - g ω) (ENNReal.ofReal p) P).toReal)
      atTop (nhds 0))
    (hbdd : ∀ᶠ n in atTop, eLpNorm (f n) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (B + ε n)) :
    eLpNorm g (ENNReal.ofReal p) P ≤ ENNReal.ofReal B := by
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  rw [← ENNReal.ofReal_toReal hg.eLpNorm_ne_top]
  refine ENNReal.ofReal_le_ofReal (le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa using (hε.add htend).const_add B) ?_)
  filter_upwards [hbdd] with n hn
  have htri : eLpNorm g (ENNReal.ofReal p) P ≤ eLpNorm (f n) (ENNReal.ofReal p) P +
      eLpNorm (fun ω ↦ f n ω - g ω) (ENNReal.ofReal p) P := by
    conv_lhs => rw [show g = fun ω ↦ f n ω - (f n ω - g ω) by ext ω; ring]
    exact eLpNorm_sub_le hp_ge1
  have h1 := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hf n).eLpNorm_ne_top,
    ((hf n).sub hg).eLpNorm_ne_top⟩) htri).trans_eq
    (ENNReal.toReal_add (hf n).eLpNorm_ne_top ((hf n).sub hg).eLpNorm_ne_top)
  have h2 : (eLpNorm (f n) (ENNReal.ofReal p) P).toReal ≤ B + ε n := by
    simpa [ENNReal.toReal_ofReal (add_nonneg hB (hε0 n))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
  change (eLpNorm g (ENNReal.ofReal p) P).toReal ≤ B + (ε n +
    (eLpNorm (fun ω ↦ f n ω - g ω) (ENNReal.ofReal p) P).toReal)
  change (eLpNorm g (ENNReal.ofReal p) P).toReal ≤ (eLpNorm (f n) (ENNReal.ofReal p) P).toReal +
    (eLpNorm (fun ω ↦ f n ω - g ω) (ENNReal.ofReal p) P).toReal at h1
  linarith

variable [IsProbabilityMeasure P]

private lemma condExp_sub_condExp_ae_zero {m₁ m₂ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ mΩ) {f : Ω → ℝ} : P[fun ω ↦ P[f | m₂] ω - P[f | m₁] ω | m₁] =ᵐ[P] 0 := by
  have hsub := condExp_sub (integrable_condExp (μ := P) (m := m₂) (f := f))
    (integrable_condExp (μ := P) (m := m₁) (f := f)) m₁
  have htw := condExp_condExp_of_le (μ := P) (f := f) hm₁₂ hm₂
  have hself : P[P[f | m₁] | m₁] = P[f | m₁] :=
    condExp_of_stronglyMeasurable (hm₁₂.trans hm₂) stronglyMeasurable_condExp integrable_condExp
  filter_upwards [hsub, htw] with ω h1 h2
  change P[P[f | m₂] - P[f | m₁] | m₁] ω = 0; rw [h1, Pi.sub_apply, h2, hself, sub_self]

private lemma eLpNorm_condExp_sub_condExp_le {m₁ m₂ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ mΩ) {f : Ω → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ P[f | m₂] ω - P[f | m₁] ω) p P ≤ 2 * eLpNorm (P[f | m₂]) p P := by
  have h2 : eLpNorm (P[f | m₁]) p P ≤ eLpNorm (P[f | m₂]) p P := by
    rw [← eLpNorm_congr_ae (condExp_condExp_of_le (μ := P) (f := f) hm₁₂ hm₂)]
    exact eLpNorm_condExp_le_eLpNorm _ hp
  calc _ ≤ eLpNorm (P[f | m₂]) p P + eLpNorm (P[f | m₁]) p P := eLpNorm_sub_le hp
    _ ≤ eLpNorm (P[f | m₂]) p P + eLpNorm (P[f | m₂]) p P := add_le_add_right h2 _
    _ = 2 * eLpNorm (P[f | m₂]) p P := (two_mul _).symm

lemma tendsto_eLpNorm_sub_condExp_of_tendsto_toLp {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {f : ℕ → Ω → ℝ} {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hsm : ∀ n, StronglyMeasurable[m] (f n)) (hf : ∀ n, MemLp (f n) (ENNReal.ofReal p) P)
    {L : Lp ℝ (ENNReal.ofReal p) P} (hL : Tendsto (fun n ↦ (hf n).toLp (f n)) atTop (nhds L)) :
    Tendsto (fun n ↦ (eLpNorm (fun ω ↦ f n ω - P[L | m] ω) (ENNReal.ofReal p) P).toReal)
      atTop (nhds 0) := by
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_)
    (tendsto_iff_dist_tendsto_zero.mp hL)
  have hae : (fun ω ↦ f n ω - P[L | m] ω) =ᵐ[P] P[fun ω ↦ f n ω - (L : Ω → ℝ) ω | m] := by
    have h1 := condExp_sub ((hf n).integrable hp_ge1) ((Lp.memLp L).integrable hp_ge1) m
    have h2 := condExp_of_stronglyMeasurable hm (hsm n) ((hf n).integrable hp_ge1)
    filter_upwards [h1] with ω hω
    change f n ω - P[L | m] ω = P[f n - (L : Ω → ℝ) | m] ω; rw [hω, Pi.sub_apply, h2]
  have hle : eLpNorm (fun ω ↦ f n ω - P[L | m] ω) (ENNReal.ofReal p) P ≤
      eLpNorm (⇑((hf n).toLp (f n)) - ⇑L) (ENNReal.ofReal p) P := by
    rw [eLpNorm_congr_ae hae]
    refine (eLpNorm_condExp_le_eLpNorm _ hp_ge1).trans (le_of_eq (eLpNorm_congr_ae ?_))
    filter_upwards [(hf n).coeFn_toLp] with ω hω; simp [hω]
  rw [Lp.dist_def]; exact ENNReal.toReal_mono ((Lp.memLp _).sub (Lp.memLp L)).eLpNorm_ne_top hle

private lemma eLpNorm_sum_martingaleDiff_le {𝒢 : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ} {p : ℝ}
    (hp : 2 ≤ p) (N : ℕ) (hsm : ∀ k < N, StronglyMeasurable[𝒢 (k + 1)] (D k))
    (hLp : ∀ k < N, MemLp (D k) (ENNReal.ofReal p) P) (hce : ∀ k < N, P[D k | 𝒢 k] =ᵐ[P] 0) :
    eLpNorm (fun ω ↦ ∑ k ∈ Finset.range N, D k ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (MeasureTheory.discreteBdgConst p ^ (1 / p) *
        (∑ k ∈ Finset.range N, (eLpNorm (D k) (ENNReal.ofReal p) P).toReal ^ 2) ^ (1 / 2 : ℝ)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hp2_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / 2) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  have hsq_eq : ∀ k < N, eLpNorm (fun ω ↦ D k ω ^ 2) (ENNReal.ofReal (p / 2)) P =
      eLpNorm (D k) (ENNReal.ofReal p) P ^ (2 : ℝ) := fun k hk ↦ by
    rw [show (fun ω ↦ D k ω ^ 2) = fun ω ↦ ‖D k ω‖ ^ (2 : ℝ) by
        ext ω; rw [Real.norm_eq_abs, Real.rpow_two, sq_abs],
      eLpNorm_norm_rpow (D k) (hLp k hk).aestronglyMeasurable two_pos,
      ← ENNReal.ofReal_mul (by linarith : 0 ≤ p / 2), show p / 2 * 2 = p by ring]
  have hsq_Lp : ∀ k < N, MemLp (fun ω ↦ D k ω ^ 2) (ENNReal.ofReal (p / 2)) P := fun k hk ↦ by
    rw [memLp_iff, hsq_eq k hk]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hLp k hk).eLpNorm_ne_top
  let D' : ℕ → Ω → ℝ := fun k ↦ if k < N then D k else 0
  have hD'_Lp : ∀ k, MemLp (D' k) (ENNReal.ofReal p) P := fun k ↦
    if hk : k < N then by simpa [D', hk] using hLp k hk else by simp [D', hk]
  let M : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, D' k ω
  have hM_mg : Martingale M 𝒢 P := martingale_of_condExp_sub_eq_zero_nat
    (fun n ↦ by
      let _ : MeasurableSpace Ω := 𝒢 n
      rw [show M n = ∑ k ∈ Finset.range n, D' k by ext ω; simp [M]]
      refine Finset.stronglyMeasurable_sum _ fun k hk ↦ ?_
      have hsm' : StronglyMeasurable[𝒢 (k + 1)] (D' k) :=
        if h : k < N then by simpa [D', h] using hsm k h
        else by simpa [D', h] using (stronglyMeasurable_const : StronglyMeasurable[𝒢 (k + 1)] 0)
      exact hsm'.mono (𝒢.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))))
    (fun n ↦ integrable_finsetSum _ fun k _ ↦ (hD'_Lp k).integrable hp_ge1) fun n ↦ by
      rw [show M (n + 1) - M n = D' n by ext ω; simp [M, Finset.sum_range_succ]]
      by_cases h : n < N; · simpa [D', h] using hce n h
      · simp [D', h, condExp_zero]
  have hMN_eq : M N = fun ω ↦ ∑ k ∈ Finset.range N, D k ω := by
    ext ω; exact Finset.sum_congr rfl fun k hk ↦ by simp [D', Finset.mem_range.mp hk]
  have hqv_eq : quadraticVariation M N = fun ω ↦ ∑ k ∈ Finset.range N, D k ω ^ 2 := by
    ext ω; simp only [quadraticVariation_def]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [show M (k + 1) ω - M k ω = D k ω by
      simp [M, Finset.sum_range_succ, D', Finset.mem_range.mp hk], Real.norm_eq_abs, sq_abs]
  have hqv_Lp : MemLp (quadraticVariation M N) (ENNReal.ofReal (p / 2)) P := by
    rw [hqv_eq]; exact memLp_finsetSum _ fun k hk ↦ hsq_Lp k (Finset.mem_range.mp hk)
  have hqv_int : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) P := by
    have h1 := (integrable_norm_rpow_iff hqv_Lp.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr (by linarith)) ENNReal.ofReal_ne_top).mpr hqv_Lp
    rw [ENNReal.toReal_ofReal (by linarith)] at h1
    exact h1.congr (.of_forall fun ω ↦ by
      simp [Real.norm_of_nonneg (quadraticVariation_nonneg M N ω)])
  have hbdg := hM_mg.integral_abs_rpow_le_quadraticVariation
    (.of_forall fun ω ↦ by simp [M]) hp1 N hqv_int
  have hMN_Lp : MemLp (M N) (ENNReal.ofReal p) P := by
    rw [hMN_eq]; exact memLp_finsetSum _ fun k hk ↦ hLp k (Finset.mem_range.mp hk)
  have hqv_mink : (eLpNorm (quadraticVariation M N) (ENNReal.ofReal (p / 2)) P).toReal ≤
      ∑ k ∈ Finset.range N, (eLpNorm (D k) (ENNReal.ofReal p) P).toReal ^ 2 := by
    have hfin := ENNReal.sum_ne_top.mpr fun k hk ↦
      (hsq_Lp k (Finset.mem_range.mp hk)).eLpNorm_ne_top
    calc _ ≤ (∑ k ∈ Finset.range N,
          eLpNorm (fun ω ↦ D k ω ^ 2) (ENNReal.ofReal (p / 2)) P).toReal :=
          ENNReal.toReal_mono hfin (by rw [hqv_eq]; exact eLpNorm_finsetSum_le hp2_ge1)
      _ = ∑ k ∈ Finset.range N, (eLpNorm (D k) (ENNReal.ofReal p) P).toReal ^ 2 := by
          rw [ENNReal.toReal_sum fun k hk ↦ (hsq_Lp k (Finset.mem_range.mp hk)).eLpNorm_ne_top]
          exact Finset.sum_congr rfl fun k hk ↦ by
            rw [hsq_eq k (Finset.mem_range.mp hk), ENNReal.rpow_two, ENNReal.toReal_pow]
  have h1 : (eLpNorm (M N) (ENNReal.ofReal p) P).toReal ^ p ≤ MeasureTheory.discreteBdgConst p *
      (∑ k ∈ Finset.range N, (eLpNorm (D k) (ENNReal.ofReal p) P).toReal ^ 2) ^ (p / 2) := by
    rw [eLpNorm_toReal_rpow_eq_integral hp1 hMN_Lp]
    refine hbdg.trans (mul_le_mul_of_nonneg_left ?_ (MeasureTheory.discreteBdgConst_pos p).le)
    rw [← (eLpNorm_toReal_rpow_eq_integral (by linarith) hqv_Lp).trans (integral_congr_ae
      (.of_forall fun ω ↦ by dsimp only; rw [abs_of_nonneg (quadraticVariation_nonneg M N ω)]))]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg hqv_mink (by linarith)
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, (eLpNorm (D k) (ENNReal.ofReal p) P).toReal ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg p) h1 (by positivity :
    0 ≤ 1 / p)
  rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow (MeasureTheory.discreteBdgConst_pos p).le (Real.rpow_nonneg hsum_nn _),
    ← Real.rpow_mul hsum_nn, show p / 2 * (1 / p) = 1 / 2 by field_simp [hp0.ne']] at h2
  rw [← hMN_eq, ← ENNReal.ofReal_toReal hMN_Lp.eLpNorm_ne_top]; exact ENNReal.ofReal_le_ofReal h2

private lemma eLpNorm_sum_le_of_strided_uniform {ℱ : Filtration ℝ mΩ} {Z : ℕ → Ω → ℝ}
    {u v : ℕ → ℝ} {p B : ℝ} (hp : 2 ≤ p) (hB : 0 ≤ B) {S N : ℕ} (hS : 1 ≤ S)
    (hu_mono : Monotone u) (hvu : ∀ k < N, v k ≤ u (k + S))
    (hsm : ∀ k < N, StronglyMeasurable[ℱ (v k)] (Z k))
    (hLp : ∀ k < N, MemLp (Z k) (ENNReal.ofReal p) P)
    (hce : ∀ k < N, P[Z k | ℱ (u k)] =ᵐ[P] 0)
    (hbdd : ∀ k < N, eLpNorm (Z k) (ENNReal.ofReal p) P ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω ↦ ∑ k ∈ Finset.range N, Z k ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (MeasureTheory.discreteBdgConst p ^ (1 / p) * Real.sqrt (S : ℝ) *
        (N : ℝ) ^ (1 / 2 : ℝ) * B) := by
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  let D : ℕ → ℕ → Ω → ℝ := fun r j ↦ if j * S + r < N then Z (j * S + r) else 0
  have hres : ∀ r ∈ Finset.range S,
      eLpNorm (fun ω ↦ ∑ j ∈ Finset.range N, D r j ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (MeasureTheory.discreteBdgConst p ^ (1 / p) *
          (∑ j ∈ Finset.range N, (eLpNorm (D r j) (ENNReal.ofReal p) P).toReal ^ 2) ^
            (1 / 2 : ℝ)) := fun r _ ↦ by
    let 𝒢r : Filtration ℕ mΩ :=
      { seq := fun j ↦ ℱ (u (j * S + r)), mono' := fun i j hij ↦ ℱ.mono (hu_mono (by gcongr)),
        le' := fun j ↦ ℱ.le _ }
    refine eLpNorm_sum_martingaleDiff_le (𝒢 := 𝒢r) hp N ?_ ?_ ?_
    · intro j _; dsimp only [D]; split_ifs with h
      · exact (hsm _ h).mono (ℱ.mono (by
          simpa only [add_mul, one_mul, add_right_comm] using hvu (j * S + r) h))
      · exact stronglyMeasurable_const
    · intro j _; by_cases h : j * S + r < N; · simpa [D, h] using hLp _ h
      · simp [D, h]
    · intro j _; by_cases h : j * S + r < N; · simpa [D, h] using hce _ h
      · simp [D, h, condExp_zero]
  have hsum_sq : ∑ r ∈ Finset.range S, ∑ j ∈ Finset.range N,
      (eLpNorm (D r j) (ENNReal.ofReal p) P).toReal ^ 2 =
      ∑ k ∈ Finset.range N, (eLpNorm (Z k) (ENNReal.ofReal p) P).toReal ^ 2 := by
    rw [sum_range_eq_sum_range_div_mod
      (fun k ↦ (eLpNorm (Z k) (ENNReal.ofReal p) P).toReal ^ 2) hS]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [D]; split_ifs <;> simp
  rw [show (fun ω ↦ ∑ k ∈ Finset.range N, Z k ω) =
      fun ω ↦ ∑ r ∈ Finset.range S, ∑ j ∈ Finset.range N, D r j ω by
    ext ω; rw [sum_range_eq_sum_range_div_mod (fun k ↦ Z k ω) hS]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [D]; split_ifs <;> rfl]
  refine ((eLpNorm_finsetSum_le hp_ge1).trans (Finset.sum_le_sum hres)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ mul_nonneg
    (Real.rpow_pos_of_pos (MeasureTheory.discreteBdgConst_pos p) _).le
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)]
  refine ENNReal.ofReal_le_ofReal ?_; rw [← Finset.mul_sum, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_
    (Real.rpow_pos_of_pos (MeasureTheory.discreteBdgConst_pos p) _).le
  have hcs := Real.sum_sqrt_mul_sqrt_le (Finset.range S) (f := fun _ ↦ (1 : ℝ))
    (g := fun r ↦ ∑ j ∈ Finset.range N, (eLpNorm (D r j) (ENNReal.ofReal p) P).toReal ^ 2)
    (fun _ ↦ zero_le_one) fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  simp only [Real.sqrt_one, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, hsum_sq] at hcs
  simp_rw [← Real.sqrt_eq_rpow]
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have hsum : ∑ k ∈ Finset.range N, (eLpNorm (Z k) (ENNReal.ofReal p) P).toReal ^ 2 ≤
      (N : ℝ) * B ^ 2 :=
    (Finset.sum_le_sum fun k hk ↦ pow_le_pow_left₀ ENNReal.toReal_nonneg (by
      simpa [ENNReal.toReal_ofReal hB] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbdd k (Finset.mem_range.mp hk))) 2).trans
      (by simp)
  rw [Real.sqrt_eq_rpow]
  exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum (by positivity)).trans
    (le_of_eq (by rw [Real.mul_rpow (Nat.cast_nonneg N) (sq_nonneg B), ← Real.rpow_natCast B 2,
      ← Real.rpow_mul hB, Real.sqrt_eq_rpow]; norm_num))

end MartingaleDifferenceBDG

/-! ### Core shifted-sum estimate via dyadic lag telescoping -/

section ShiftedSumCore

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma interval_gap_ge {a b : ℕ → ℝ} {h : ℝ} {N : ℕ}
    (hab : ∀ k < N, (1 / 2 : ℝ) * h ≤ b k - a k) (hba : ∀ k, k + 1 < N → b k ≤ a (k + 1))
    {i j : ℕ} (hij : i ≤ j) (hjN : j < N) : ((j - i : ℕ) : ℝ) * ((1 / 2 : ℝ) * h) ≤ a j - a i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ k hik ih =>
    have hkN : k < N := Nat.lt_of_succ_lt hjN
    rw [show ((k + 1 - i : ℕ) : ℝ) = ((k - i : ℕ) : ℝ) + 1 by
      rw [show k + 1 - i = (k - i) + 1 by omega, Nat.cast_add, Nat.cast_one], add_mul, one_mul]
    linarith [ih hkN, hab k hkN, hba k hjN]

private lemma eLpNorm_shifted_piece2_le {ℱ : Filtration ℝ mΩ} {p h B₁ : ℝ}
    {a b : ℕ → ℝ} {Z : ℕ → Ω → ℝ} {K N : ℕ} (hp : 2 ≤ p) (hh : 0 < h) (hB₁ : 0 ≤ B₁) (hKN : K < N)
    (hab_lo : ∀ k < N, (1 / 2 : ℝ) * h ≤ b k - a k) (hba : ∀ k, k + 1 < N → b k ≤ a (k + 1))
    (ha_mono : ∀ {i j}, i ≤ j → j < N → a i ≤ a j)
    (hsm : ∀ k < N, StronglyMeasurable[ℱ (b k)] (Z k))
    (hLp : ∀ k < N, MemLp (Z k) (ENNReal.ofReal p) P)
    (hZ₁ : ∀ k < N, eLpNorm (Z k) (ENNReal.ofReal p) P ≤ ENNReal.ofReal B₁) :
    eLpNorm (fun ω ↦ ∑ k ∈ Finset.Ico K N, (Z k ω - P[Z k | ℱ (a (k - K))] ω))
      (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (2 * MeasureTheory.discreteBdgConst p ^ (1 / p) *
        Real.sqrt ((K : ℝ) + 1) * (N : ℝ) ^ (1 / 2 : ℝ) * B₁) := by
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [show (fun ω ↦ ∑ k ∈ Finset.Ico K N, (Z k ω - P[Z k | ℱ (a (k - K))] ω)) =
      fun ω ↦ ∑ j ∈ Finset.range (N - K), (Z (j + K) ω - P[Z (j + K) | ℱ (a j)] ω) by
    ext ω; rw [sum_Ico_eq_sum_range_add _ hKN.le]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_sub_cancel]]
  let u : ℕ → ℝ := fun j ↦ if j < N then a j else b (N - 1)
  have hu_mono : Monotone u := monotone_nat_of_le_succ fun j ↦ by
    dsimp only [u]; split_ifs with h1 h2 h2
    · exact ha_mono (Nat.le_succ j) h2
    · rw [show j = N - 1 by omega]; linarith [hab_lo (N - 1) (by omega)]
    · omega
    · exact le_rfl
  have hstr := eLpNorm_sum_le_of_strided_uniform (ℱ := ℱ) (u := u) (v := fun j ↦ b (j + K))
    (Z := fun j ω ↦ Z (j + K) ω - P[Z (j + K) | ℱ (a j)] ω) (B := 2 * B₁)
    hp (by positivity) (S := K + 1) (N := N - K) (by omega) hu_mono
    (fun j hj ↦ by dsimp only [u]; split_ifs with h1; · exact hba (j + K) (by omega)
                   · rw [show j + K = N - 1 by omega])
    (fun j hj ↦ (hsm (j + K) (by omega)).sub (stronglyMeasurable_condExp.mono (ℱ.mono
      ((ha_mono (i := j) (j := j + K) (by omega) (by omega)).trans
        (by linarith [hab_lo (j + K) (by omega)])))))
    (fun j hj ↦ (hLp (j + K) (by omega)).sub ((hLp (j + K) (by omega)).condExp hp_ge1))
    (fun j hj ↦ by
      rw [show u j = a j by dsimp only [u]; rw [ite_eq_left_iff]; intro h; omega]
      have hsub := condExp_sub ((hLp (j + K) (by omega)).integrable hp_ge1)
        (integrable_condExp (μ := P) (m := ℱ (a j)) (f := Z (j + K))) (ℱ (a j))
      have hself : P[P[Z (j + K) | ℱ (a j)] | ℱ (a j)] = P[Z (j + K) | ℱ (a j)] :=
        condExp_of_stronglyMeasurable (ℱ.le _) stronglyMeasurable_condExp integrable_condExp
      filter_upwards [hsub] with ω h1
      change P[Z (j + K) - P[Z (j + K) | ℱ (a j)] | ℱ (a j)] ω = 0
      rw [h1, Pi.sub_apply, hself, sub_self])
    (fun j hj ↦ by
      calc _ ≤ eLpNorm (Z (j + K)) (ENNReal.ofReal p) P +
              eLpNorm (P[Z (j + K) | ℱ (a j)]) (ENNReal.ofReal p) P := eLpNorm_sub_le hp_ge1
        _ ≤ eLpNorm (Z (j + K)) (ENNReal.ofReal p) P + eLpNorm (Z (j + K)) (ENNReal.ofReal p) P :=
            add_le_add_right (eLpNorm_condExp_le_eLpNorm _ hp_ge1) _
        _ ≤ ENNReal.ofReal B₁ + ENNReal.ofReal B₁ :=
            add_le_add (hZ₁ (j + K) (by omega)) (hZ₁ (j + K) (by omega))
        _ = ENNReal.ofReal (2 * B₁) := by rw [← ENNReal.ofReal_add hB₁ hB₁, two_mul])
  refine hstr.trans (ENNReal.ofReal_le_ofReal ?_)
  have hNK : ((N - K : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le N K) (by positivity)
  have hCp : 0 < MeasureTheory.discreteBdgConst p ^ (1 / p) :=
    Real.rpow_pos_of_pos (MeasureTheory.discreteBdgConst_pos p) _
  rw [Nat.cast_add, Nat.cast_one]
  calc _ = 2 * MeasureTheory.discreteBdgConst p ^ (1 / p) * Real.sqrt ((K : ℝ) + 1) *
          ((N - K : ℕ) : ℝ) ^ (1 / 2 : ℝ) * B₁ := by ring
    _ ≤ _ := by gcongr

private lemma eLpNorm_shifted_piece4_le {ℱ : Filtration ℝ mΩ} {p α η h B₂ : ℝ}
    {a : ℕ → ℝ} {Z : ℕ → Ω → ℝ} {K N : ℕ} (hp : 2 ≤ p) (hη0 : 0 < η) (hh : 0 < h)
    (hB₂ : 0 ≤ B₂) (hK1 : 1 ≤ K) (hKN : K < N)
    (ha_mono : ∀ {i j}, i ≤ j → j < N → a i ≤ a j)
    (hLp : ∀ k < N, MemLp (Z k) (ENNReal.ofReal p) P)
    (hce_gap : ∀ {i j}, i + K ≤ j → j < N →
      eLpNorm (P[Z j | ℱ (a i)]) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (B₂ * (2 : ℝ) ^ α * ((j - i : ℕ) : ℝ) ^ (-α) * h ^ (-α))) :
    let γ := max (1 / 2 - α) 0 + η; let Cp := MeasureTheory.discreteBdgConst p ^ (1 / p)
    eLpNorm (fun ω ↦ ∑ k ∈ Finset.Ico K N, (P[Z k | ℱ (a (k - K))] ω - P[Z k | ℱ (a 0)] ω))
      (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (2 * Cp * (K : ℝ) ^ (1 / 2 - α) * (2 : ℝ) ^ α * (2 / (K : ℝ)) ^ γ /
        ((2 : ℝ) ^ γ - 1) * (N : ℝ) ^ (1 / 2 + γ) * h ^ (-α) * B₂) := by
  intro γ Cp
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have h2γ_pos : 0 < (2 : ℝ) ^ γ - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hγ_pos)
  have hCp_pos : 0 < Cp := Real.rpow_pos_of_pos (MeasureTheory.discreteBdgConst_pos p) _
  have hexR : ∃ R : ℕ, N ≤ 2 ^ R * K := ⟨N, Nat.lt_two_pow_self.le.trans
    (by simpa using Nat.mul_le_mul_left (2 ^ N) hK1)⟩
  classical
  let R := Nat.find hexR; have hR_spec : N ≤ 2 ^ R * K := Nat.find_spec hexR
  have hR_pos : 0 < R := by
    by_contra h0; have hR0 : R = 0 := by omega
    rw [hR0, pow_zero, one_mul] at hR_spec; omega
  have hR_prev : 2 ^ (R - 1) * K < N :=
    not_le.mp (Nat.find_min hexR (Nat.sub_lt hR_pos Nat.one_pos))
  have h2R_le : (2 : ℝ) ^ R ≤ 2 * (N : ℝ) / (K : ℝ) := (le_div_iff₀ hKpos).mpr (by
    exact_mod_cast (by
      rw [show 2 ^ R = 2 * 2 ^ (R - 1) by rw [← pow_succ', Nat.sub_add_cancel hR_pos], mul_assoc]
      omega : 2 ^ R * K ≤ 2 * N))
  let φ : ℕ → ℕ → ℝ := fun r k ↦ a (k - 2 ^ r * K)
  have hlevel : ∀ r ∈ Finset.range R,
      eLpNorm (fun ω ↦ ∑ k ∈ Finset.Ico K N,
          (P[Z k | ℱ (φ r k)] ω - P[Z k | ℱ (φ (r + 1) k)] ω)) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (2 * Cp * (K : ℝ) ^ (1 / 2 - α) * (2 : ℝ) ^ α *
          (N : ℝ) ^ (1 / 2 : ℝ) * h ^ (-α) * B₂ * ((2 : ℝ) ^ r) ^ γ) := fun r hr ↦ by
    set L := 2 ^ r * K; have hKL : K ≤ L := Nat.le_mul_of_pos_left K (by positivity)
    have hLN : L < N := (Nat.mul_le_mul_right K (Nat.pow_le_pow_right two_pos
      (by have := Finset.mem_range.mp hr; omega))).trans_lt hR_prev
    rw [show (fun ω ↦ ∑ k ∈ Finset.Ico K N, (P[Z k | ℱ (φ r k)] ω - P[Z k | ℱ (φ (r + 1) k)] ω)) =
        fun ω ↦ ∑ j ∈ Finset.range (N - L),
          (P[Z (j + L) | ℱ (a j)] ω - P[Z (j + L) | ℱ (a (j - L))] ω) by
      ext ω; rw [← Finset.sum_Ico_consecutive _ hKL hLN.le, Finset.sum_eq_zero (fun k hk ↦ by
        have hkL : k < L := (Finset.mem_Ico.mp hk).2
        have h1 : k - 2 ^ r * K = 0 := Nat.sub_eq_zero_of_le hkL.le
        have h2 : k - 2 ^ (r + 1) * K = 0 := Nat.sub_eq_zero_of_le
          (hkL.le.trans (Nat.mul_le_mul_right K (Nat.pow_le_pow_right two_pos (Nat.le_succ r))))
        simp [φ, h1, h2]), zero_add, sum_Ico_eq_sum_range_add _ hLN.le]
      exact Finset.sum_congr rfl fun j _ ↦ by
        have h2 : j + L - 2 ^ (r + 1) * K = j - L := by
          rw [show 2 ^ (r + 1) * K = L + L by dsimp only [L]; rw [pow_succ]; ring, Nat.sub_add_eq,
            Nat.add_sub_cancel]
        simp [φ, L, h2]]
    let ur : ℕ → ℝ := fun j ↦ a (min (j - L) (N - 1))
    have hstr := eLpNorm_sum_le_of_strided_uniform (ℱ := ℱ) (u := ur) (v := a)
      (Z := fun j ω ↦ P[Z (j + L) | ℱ (a j)] ω - P[Z (j + L) | ℱ (a (j - L))] ω)
      (B := 2 * (B₂ * (2 : ℝ) ^ α * (L : ℝ) ^ (-α) * h ^ (-α))) hp (by positivity)
      (S := L) (N := N - L) (hK1.trans hKL)
      (fun i j hij ↦ ha_mono (min_le_min_right _ (Nat.sub_le_sub_right hij L))
        ((min_le_right _ _).trans_lt (by omega)))
      (fun j hj ↦ by dsimp only [ur]; rw [Nat.add_sub_cancel, min_eq_left (by omega)])
      (fun j hj ↦ stronglyMeasurable_condExp.sub (stronglyMeasurable_condExp.mono
        (ℱ.mono (ha_mono (Nat.sub_le j L) (by omega)))))
      (fun j hj ↦ ((hLp (j + L) (by omega)).condExp hp_ge1).sub
        ((hLp (j + L) (by omega)).condExp hp_ge1))
      (fun j hj ↦ by
        rw [show ur j = a (j - L) by dsimp only [ur]; rw [min_eq_left (by omega)]]
        exact condExp_sub_condExp_ae_zero (ℱ.mono (ha_mono (Nat.sub_le j L) (by omega))) (ℱ.le _))
      (fun j hj ↦ by
        have h2 := hce_gap (i := j) (j := j + L) (by omega) (by omega)
        rw [Nat.add_sub_cancel_left] at h2
        calc _ ≤ 2 * eLpNorm (P[Z (j + L) | ℱ (a j)]) (ENNReal.ofReal p) P :=
              eLpNorm_condExp_sub_condExp_le (ℱ.mono (ha_mono (Nat.sub_le j L) (by omega)))
                (ℱ.le _) hp_ge1
          _ ≤ 2 * ENNReal.ofReal (B₂ * (2 : ℝ) ^ α * (L : ℝ) ^ (-α) * h ^ (-α)) := by gcongr
          _ = _ := by rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat])
    refine hstr.trans (ENNReal.ofReal_le_ofReal ?_)
    have hNL : ((N - L : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le N L) (by positivity)
    have hLsqrt : Real.sqrt (L : ℝ) * (L : ℝ) ^ (-α) =
        (K : ℝ) ^ (1 / 2 - α) * ((2 : ℝ) ^ r) ^ (1 / 2 - α) := by
      rw [Real.sqrt_eq_rpow, show (L : ℝ) = (2 : ℝ) ^ r * (K : ℝ) by dsimp only [L]; push_cast; rfl,
        Real.mul_rpow (by positivity) hKpos.le, Real.mul_rpow (by positivity) hKpos.le]
      have h2r : ((2 : ℝ) ^ r) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ r) ^ (-α) =
          ((2 : ℝ) ^ r) ^ (1 / 2 - α) := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < (2 : ℝ) ^ r), sub_eq_add_neg]
      have hKr : (K : ℝ) ^ (1 / 2 : ℝ) * (K : ℝ) ^ (-α) = (K : ℝ) ^ (1 / 2 - α) := by
        rw [← Real.rpow_add hKpos, sub_eq_add_neg]
      linear_combination (((2 : ℝ) ^ r) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ r) ^ (-α)) * hKr +
        ((K : ℝ) ^ (1 / 2 - α)) * h2r
    have h2r_le : ((2 : ℝ) ^ r) ^ (1 / 2 - α) ≤ ((2 : ℝ) ^ r) ^ γ :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_two_pow)
        (by dsimp only [γ]; linarith [le_max_left (1 / 2 - α) (0 : ℝ)])
    calc _ = 2 * Cp * (Real.sqrt (L : ℝ) * (L : ℝ) ^ (-α)) * (2 : ℝ) ^ α *
              ((N - L : ℕ) : ℝ) ^ (1 / 2 : ℝ) * h ^ (-α) * B₂ := by ring
      _ = 2 * Cp * (K : ℝ) ^ (1 / 2 - α) * (2 : ℝ) ^ α * ((N - L : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
            h ^ (-α) * B₂ * ((2 : ℝ) ^ r) ^ (1 / 2 - α) := by rw [hLsqrt]; ring
      _ ≤ _ := by gcongr
  rw [show (fun ω ↦ ∑ k ∈ Finset.Ico K N, (P[Z k | ℱ (a (k - K))] ω - P[Z k | ℱ (a 0)] ω)) =
      fun ω ↦ ∑ r ∈ Finset.range R, ∑ k ∈ Finset.Ico K N,
        (P[Z k | ℱ (φ r k)] ω - P[Z k | ℱ (φ (r + 1) k)] ω) by
    ext ω; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hR0 : φ R k = a 0 := by
      simp [φ, Nat.sub_eq_zero_of_le ((Finset.mem_Ico.mp hk).2.le.trans hR_spec)]
    simpa [φ, hR0] using (Finset.sum_range_sub' (fun r ↦ P[Z k | ℱ (φ r k)] ω) R).symm]
  refine ((eLpNorm_finsetSum_le hp_ge1).trans (Finset.sum_le_sum hlevel)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ by positivity]
  refine ENNReal.ofReal_le_ofReal ?_; rw [← Finset.mul_sum]
  have hgeom : ∑ r ∈ Finset.range R, ((2 : ℝ) ^ r) ^ γ ≤
      (2 / (K : ℝ)) ^ γ / ((2 : ℝ) ^ γ - 1) * (N : ℝ) ^ γ :=
    (sum_geom_two_rpow_le hγ_pos R).trans ((div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) h2R_le hγ_pos.le) h2γ_pos.le).trans (le_of_eq (by
        rw [show 2 * (N : ℝ) / (K : ℝ) = (2 / (K : ℝ)) * (N : ℝ) by ring,
          Real.mul_rpow (by positivity) (Nat.cast_nonneg N)]; ring)))
  have hNadd : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ γ = (N : ℝ) ^ (1 / 2 + γ) :=
    (Real.rpow_add (by exact_mod_cast (by omega : 0 < N)) _ _).symm
  calc _ ≤ 2 * Cp * (K : ℝ) ^ (1 / 2 - α) * (2 : ℝ) ^ α * (N : ℝ) ^ (1 / 2 : ℝ) * h ^ (-α) * B₂ *
          ((2 / (K : ℝ)) ^ γ / ((2 : ℝ) ^ γ - 1) * (N : ℝ) ^ γ) := by gcongr
    _ = 2 * Cp * (K : ℝ) ^ (1 / 2 - α) * (2 : ℝ) ^ α * (2 / (K : ℝ)) ^ γ / ((2 : ℝ) ^ γ - 1) *
          ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ γ) * h ^ (-α) * B₂ := by ring
    _ = _ := by rw [hNadd]

lemma eLpNorm_sum_le_of_shifted_bounds {ℱ : Filtration ℝ mΩ}
    {p α M η h B₁ B₂ : ℝ} {a b : ℕ → ℝ} {Z : ℕ → Ω → ℝ} {N : ℕ}
    (hp : 2 ≤ p) (hα : 0 ≤ α) (hM : 0 < M) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hh : 0 < h) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (ha0 : 0 < N → 0 ≤ a 0)
    (hab_lo : ∀ k < N, (1 / 2 : ℝ) * h ≤ b k - a k) (hab_hi : ∀ k < N, b k - a k ≤ h)
    (hba : ∀ k, k + 1 < N → b k ≤ a (k + 1))
    (hsm : ∀ k < N, StronglyMeasurable[ℱ (b k)] (Z k))
    (hLp : ∀ k < N, MemLp (Z k) (ENNReal.ofReal p) P)
    (hZ₁ : ∀ k < N, eLpNorm (Z k) (ENNReal.ofReal p) P ≤ ENNReal.ofReal B₁)
    (hZ₂ : ∀ k < N, ∀ v, 0 ≤ v → v < a k → M * (b k - a k) ≤ a k - v →
      eLpNorm (P[Z k | ℱ v]) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (B₂ * (a k - v) ^ (-α))) :
    eLpNorm (fun ω ↦ ∑ k ∈ Finset.range N, Z k ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (sewingCB1 p M * (N : ℝ) ^ (1 / 2 : ℝ) * B₁ +
        sewingCB2 p α M η * (N : ℝ) ^ (1 / 2 + (max (1 / 2 - α) 0 + η)) * h ^ (-α) * B₂) := by
  rcases eq_or_ne N 0 with rfl | hN0; · simp
  set K := Nat.ceil (2 * M) + 1; set γ := max (1 / 2 - α) 0 + η
  set Cp := MeasureTheory.discreteBdgConst p ^ (1 / p)
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have h2M : 2 * M ≤ (K : ℝ) := (Nat.le_ceil _).trans (by
    dsimp only [K]; rw [Nat.cast_add, Nat.cast_one]; linarith)
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have h2γ_pos : 0 < (2 : ℝ) ^ γ - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hγ_pos)
  have hCp_pos : 0 < Cp := Real.rpow_pos_of_pos (MeasureTheory.discreteBdgConst_pos p) _
  have ha_mono : ∀ {i j}, i ≤ j → j < N → a i ≤ a j := fun {i j} hij hjN ↦ by
    linarith [interval_gap_ge hab_lo hba hij hjN,
      show (0 : ℝ) ≤ ((j - i : ℕ) : ℝ) * ((1 / 2 : ℝ) * h) by positivity]
  have hce_gap : ∀ {i j}, i + K ≤ j → j < N →
      eLpNorm (P[Z j | ℱ (a i)]) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (B₂ * (2 : ℝ) ^ α * ((j - i : ℕ) : ℝ) ^ (-α) * h ^ (-α)) := by
    intro i j hij hjN
    have hgap := interval_gap_ge hab_lo hba (by omega : i ≤ j) hjN
    have hji : (K : ℝ) ≤ ((j - i : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ j - i)
    have hpos : 0 < ((j - i : ℕ) : ℝ) * ((1 / 2 : ℝ) * h) :=
      mul_pos (hKpos.trans_le hji) (by positivity)
    have hshift : M * (b j - a j) ≤ a j - a i := calc
      M * (b j - a j) ≤ M * h := mul_le_mul_of_nonneg_left (hab_hi j hjN) hM.le
      _ = (2 * M) * ((1 / 2 : ℝ) * h) := by ring
      _ ≤ (K : ℝ) * ((1 / 2 : ℝ) * h) := by gcongr
      _ ≤ ((j - i : ℕ) : ℝ) * ((1 / 2 : ℝ) * h) := by gcongr
      _ ≤ a j - a i := hgap
    refine (hZ₂ j hjN (a i) ((ha0 hNpos).trans (ha_mono (Nat.zero_le i) (by omega)))
      (by linarith) hshift).trans (ENNReal.ofReal_le_ofReal ?_)
    have h2eq : ((1 / 2 : ℝ)) ^ (-α) = (2 : ℝ) ^ α := by
      rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
    calc _ ≤ B₂ * (((j - i : ℕ) : ℝ) * ((1 / 2 : ℝ) * h)) ^ (-α) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hpos hgap (neg_nonpos.mpr hα)) hB₂
      _ = _ := by
          rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
            Real.mul_rpow (by norm_num) hh.le, h2eq]; ring
  have hpiece1 : eLpNorm (fun ω ↦ ∑ k ∈ Finset.range (min N K), Z k ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal ((K : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) * B₁) := by
    refine ((eLpNorm_finsetSum_le hp_ge1).trans (Finset.sum_le_sum fun k hk ↦
      hZ₁ k ((Finset.mem_range.mp hk).trans_le (min_le_left N K)))).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmin : ((min N K : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast min_le_right N K
    have hN12 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hN1 (by positivity)
    calc ((min N K : ℕ) : ℝ) * B₁ ≤ (K : ℝ) * 1 * B₁ := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right hmin hB₁
      _ ≤ _ := by gcongr
  by_cases hNK : N ≤ K
  · rw [min_eq_left hNK] at hpiece1
    refine hpiece1.trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ 2 * Cp * Real.sqrt ((K : ℝ) + 1) * (N : ℝ) ^ (1 / 2 : ℝ) * B₁ +
        sewingCB2 p α M η * (N : ℝ) ^ (1 / 2 + γ) * h ^ (-α) * B₂ := by
      dsimp only [sewingCB2]; positivity
    dsimp only [sewingCB1]; linarith
  have hKN : K < N := not_le.mp hNK
  rw [min_eq_right hKN.le] at hpiece1
  have hpiece2 := eLpNorm_shifted_piece2_le hp hh hB₁ hKN hab_lo hba ha_mono hsm hLp hZ₁
  have hpiece3 : eLpNorm (fun ω ↦ ∑ k ∈ Finset.Ico K N, P[Z k | ℱ (a 0)] ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (((2 : ℝ) ^ α / η) * (N : ℝ) ^ (1 / 2 + γ) * h ^ (-α) * B₂) := by
    have hterm : ∀ k ∈ Finset.Ico K N, eLpNorm (P[Z k | ℱ (a 0)]) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (B₂ * (2 : ℝ) ^ α * h ^ (-α) * (k : ℝ) ^ (-α)) := fun k hk ↦ by
      have hk1 := Finset.mem_Ico.mp hk
      refine (hce_gap (i := 0) (j := k) (by omega) hk1.2).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Nat.sub_zero]; exact le_of_eq (by ring)
    refine ((eLpNorm_finsetSum_le hp_ge1).trans (Finset.sum_le_sum hterm)).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
    refine ENNReal.ofReal_le_ofReal ?_; rw [← Finset.mul_sum]
    have hsum_k := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hK1)
      fun _ _ _ ↦ by positivity).trans (sum_Ico_neg_rpow_le hα hη0 hη1 N)
    have hNpow : (N : ℝ) ^ (1 - min α (1 - η)) ≤ (N : ℝ) ^ (1 / 2 + γ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by
        dsimp only [γ]; rcases le_total α (1 - η) with h1 | h1
        · rw [min_eq_left h1]; linarith [le_max_left (1 / 2 - α) (0 : ℝ)]
        · rw [min_eq_right h1]; linarith [le_max_right (1 / 2 - α) (0 : ℝ)])
    calc _ ≤ B₂ * (2 : ℝ) ^ α * h ^ (-α) * ((N : ℝ) ^ (1 / 2 + γ) / η) := by
          gcongr; exact hsum_k.trans (div_le_div_of_nonneg_right hNpow hη0.le)
      _ = _ := by ring
  have hpiece4 := eLpNorm_shifted_piece4_le hp hη0 hh hB₂ hK1 hKN ha_mono hLp hce_gap
  rw [show (fun ω ↦ ∑ k ∈ Finset.range N, Z k ω) =
      (fun ω ↦ ∑ k ∈ Finset.range K, Z k ω) +
      ((fun ω ↦ ∑ k ∈ Finset.Ico K N, (Z k ω - P[Z k | ℱ (a (k - K))] ω)) +
      ((fun ω ↦ ∑ k ∈ Finset.Ico K N, P[Z k | ℱ (a 0)] ω) +
       fun ω ↦ ∑ k ∈ Finset.Ico K N, (P[Z k | ℱ (a (k - K))] ω - P[Z k | ℱ (a 0)] ω))) by
    ext ω; rw [← Finset.sum_range_add_sum_Ico _ hKN.le]
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring]
  refine ((eLpNorm_add_le hp_ge1).trans (add_le_add hpiece1 ((eLpNorm_add_le hp_ge1).trans
    (add_le_add hpiece2 ((eLpNorm_add_le hp_ge1).trans (add_le_add hpiece3 hpiece4)))))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); dsimp only [sewingCB1, sewingCB2]; ring

lemma eLpNorm_sum_midpoint_coboundary_le {ℱ : Filtration ℝ mΩ} {A : ℝ → ℝ → Ω → ℝ}
    {T p α β₁ β₂ M Γ₁ Γ₂ s step : ℝ} {N : ℕ}
    (hp : 2 ≤ p) (hα : 0 ≤ α) (hM : 0 < M) (hΓ₁ : 0 ≤ Γ₁) (hΓ₂ : 0 ≤ Γ₂)
    (hβα : 1 < 2 * (β₂ - α)) (hβ₂ : 1 < β₂) (hstep : 0 < step)
    (hs : 0 ≤ s) (hT_le : s + (N : ℝ) * step ≤ T)
    (hA_sm : ∀ ⦃u v⦄, 0 ≤ u → u < v → v ≤ T → StronglyMeasurable[ℱ v] (A u v))
    (hA_Lp : ∀ ⦃u v⦄, 0 ≤ u → u < v → v ≤ T → MemLp (A u v) (ENNReal.ofReal p) P)
    (hδ₁ : ∀ ⦃u m v⦄, 0 ≤ u → u < m → m < v → v ≤ T →
      eLpNorm (fun ω ↦ A u v ω - A u m ω - A m v ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Γ₁ * (v - u) ^ β₁))
    (hδ₂ : ∀ ⦃w u m v⦄, 0 ≤ w → w < u → u < m → m < v → v ≤ T → M * (v - u) ≤ u - w →
      eLpNorm (P[fun ω ↦ A u v ω - A u m ω - A m v ω | ℱ w]) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Γ₂ * (u - w) ^ (-α) * (v - u) ^ β₂)) :
    let d : ℕ → ℝ := fun r ↦ s + (r : ℝ) * step
    let m : ℕ → ℝ := fun r ↦ s + ((r : ℝ) + 1 / 2) * step
    eLpNorm (fun ω ↦ ∑ r ∈ Finset.range N, (A (d r) (d (r + 1)) ω - A (d r) (m r) ω -
        A (m r) (d (r + 1)) ω)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (sewingCB1 p M * (N : ℝ) ^ (1 / 2 : ℝ) * (Γ₁ * step ^ β₁) +
        sewingCB2 p α M (sewingSlack α β₂) *
          (N : ℝ) ^ (1 / 2 + (max (1 / 2 - α) 0 + sewingSlack α β₂)) * step ^ (-α) *
          (Γ₂ * step ^ β₂)) := by
  intro d m
  obtain ⟨hη0, hη1, _, _, _⟩ := sewing_aux_pos (p := p) (M := M) hβα hβ₂
  have hd_sub : ∀ r, d (r + 1) - d r = step := fun r ↦ by dsimp only [d]; push_cast; ring
  have hord : ∀ r < N, 0 ≤ d r ∧ d r < m r ∧ m r < d (r + 1) ∧ d (r + 1) ≤ T := fun r hr ↦ by
    have hr1 : ((r + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hr
    dsimp only [d, m]
    have hle : ((r + 1 : ℕ) : ℝ) * step ≤ (N : ℝ) * step :=
      mul_le_mul_of_nonneg_right hr1 hstep.le
    rw [Nat.cast_add, Nat.cast_one] at hle ⊢
    exact ⟨by positivity, by linarith, by linarith, by linarith⟩
  exact eLpNorm_sum_le_of_shifted_bounds hp hα hM hη0 hη1 hstep (by positivity) (by positivity)
    (fun _ ↦ by simpa [d] using hs) (fun r _ ↦ by rw [hd_sub r]; linarith)
    (fun r _ ↦ (hd_sub r).le) (fun _ _ ↦ le_rfl)
    (fun r hr ↦ by
      obtain ⟨h0, h1, h2, h3⟩ := hord r hr
      exact ((hA_sm h0 (h1.trans h2) h3).sub ((hA_sm h0 h1 (h2.le.trans h3)).mono
        (ℱ.mono h2.le))).sub (hA_sm (h0.trans h1.le) h2 h3))
    (fun r hr ↦ by
      obtain ⟨h0, h1, h2, h3⟩ := hord r hr
      exact ((hA_Lp h0 (h1.trans h2) h3).sub (hA_Lp h0 h1 (h2.le.trans h3))).sub
        (hA_Lp (h0.trans h1.le) h2 h3))
    (fun r hr ↦ by
      obtain ⟨h0, h1, h2, h3⟩ := hord r hr
      simpa [hd_sub r] using hδ₁ h0 h1 h2 h3)
    (fun r hr w hw hwd hsh ↦ by
      obtain ⟨_, h1, h2, h3⟩ := hord r hr
      simpa [hd_sub r, mul_assoc, mul_comm ((d r - w) ^ (-α))] using hδ₂ hw hwd h1 h2 h3 hsh)

end ShiftedSumCore

end ProbabilityTheory
