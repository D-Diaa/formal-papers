module

public import PaperLib.InformationTheory.FeedbackCoding.BurnashevZigangirov.FixedLength
public import PaperLib.InformationTheory.FeedbackCoding.SubmartingaleStopping
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Probability.Independence.Integration

/-!
# Variable-Length Burnashev--Zigangirov Noisy Interval Search

This module formalizes the variable-length Burnashev--Zigangirov (BZ) adaptive noisy interval
search algorithm over `Fin n` using the shared BZ posterior/median core from `FixedLength.lean`
and the bounded-step linear-drift submartingale hitting-time bounds from
`SubmartingaleStopping.lean`:

1. **BZ drift functionals**: `bzRho`, `bzVarSplitProb`, `bzLogOdds` with `bzLogOdds_step_bound`
   and `bzLogOdds_expectedDrift_ge`.
2. **Variable-length BZ code & bounds**: `vlbzDetNoisySearchCode`, `vlbzNoisySearchCode`,
   `vlbzNoisySearchCode_condExpectedQueries_le`, `vlbzNoisySearchCode_expectedQueries_le`,
   `vlbzNoisySearchCode_avgErrorProb_le`, and `vlbzNoisySearchTwo_witness`.

## Main declarations

* `InformationTheory.bzRho`, `InformationTheory.bzRho_def`, `InformationTheory.bzRho_zero`,
  `InformationTheory.bzRho_zero_left`, `InformationTheory.bzRho_strictMonoOn`,
  `InformationTheory.bzRho_monotoneOn`, `InformationTheory.bzRho_add_neg_le_zero`,
  `InformationTheory.bzRho_sub_neg_pos`, `InformationTheory.bzVarSplitProb`,
  `InformationTheory.bzVarSplitProb_def`, `InformationTheory.bzVarSplitProb_nonneg`,
  `InformationTheory.bzVarSplitProb_le_one`, `InformationTheory.bzVarSplitProb_balance`,
  `InformationTheory.bzVarSplitProb_center_le_zero`, `InformationTheory.bzLogOdds`,
  `InformationTheory.bzLogOdds_def`, `InformationTheory.bzLogOdds_step_bound`,
  `InformationTheory.bzLogOdds_expectedDrift_ge`.
* `InformationTheory.vlbzDetNoisySearchCode`, `InformationTheory.vlbzNoisySearchCode`,
  `InformationTheory.vlbzDetNoisySearchCode_one_stoppingTime`,
  `InformationTheory.vlbzNoisySearchCode_isFiniteCondExpectedQueries`,
  `InformationTheory.vlbzNoisySearchCode_isFiniteExpectedQueries`,
  `InformationTheory.vlbzNoisySearchCode_condExpectedQueries_le`,
  `InformationTheory.vlbzNoisySearchCode_expectedQueries_le`,
  `InformationTheory.vlbzNoisySearchCode_avgErrorProb_le`,
  `InformationTheory.vlbzNoisySearchTwo_witness`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace InformationTheory

section BZRhoAndSplit

/-- Expected log-odds drift kernel
`(1 - p) * log (1 + (1 - 2 * p) * x) + p * log (1 - (1 - 2 * p) * x)`. -/
@[expose] noncomputable def bzRho (p x : ℝ) : ℝ :=
  (1 - p) * Real.log (1 + (1 - 2 * p) * x) + p * Real.log (1 - (1 - 2 * p) * x)

/-- Definitional unfolding of `bzRho`. -/
lemma bzRho_def (p x : ℝ) :
    bzRho p x = (1 - p) * Real.log (1 + (1 - 2 * p) * x) + p * Real.log (1 - (1 - 2 * p) * x) := rfl

/-- Evaluation of `bzRho` at `x = 0`. -/
@[simp] theorem bzRho_zero (p : ℝ) : bzRho p 0 = 0 := by simp [bzRho]

/-- Evaluation of `bzRho` at `p = 0`. -/
@[simp] theorem bzRho_zero_left (x : ℝ) : bzRho 0 x = Real.log (1 + x) := by simp [bzRho]

private lemma one_add_mul_pos_of_mem_Icc {p x : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1 / 2)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 < 1 + (1 - 2 * p) * x :=
  by have hs : 0 < 1 - 2 * p := by linarith
     nlinarith [hx.1, hx.2]

private lemma one_sub_mul_pos_of_mem_Icc {p x : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1 / 2)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 < 1 - (1 - 2 * p) * x :=
  by have hs : 0 < 1 - 2 * p := by linarith
     nlinarith [hx.1, hx.2]

/-- Strict monotonicity of `bzRho p` on `[-1, 1]` for `0 < p < 1 / 2`. -/
theorem bzRho_strictMonoOn {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1 / 2) :
    StrictMonoOn (bzRho p) (Set.Icc (-1) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 1) ?_ ?_
  · exact (continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun x hx ↦
        (one_add_mul_pos_of_mem_Icc hp₀ hp₁ hx).ne')).add
      (continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun x hx ↦
        (one_sub_mul_pos_of_mem_Icc hp₀ hp₁ hx).ne'))
  · intro x hx; rw [interior_Icc] at hx
    have ha := one_add_mul_pos_of_mem_Icc hp₀ hp₁ ⟨hx.1.le, hx.2.le⟩
    have hb := one_sub_mul_pos_of_mem_Icc hp₀ hp₁ ⟨hx.1.le, hx.2.le⟩
    have h1 : HasDerivAt (fun t ↦ 1 + (1 - 2 * p) * t) (1 - 2 * p) x := by
      simpa using ((hasDerivAt_id x).const_mul (1 - 2 * p)).const_add 1
    have h2 : HasDerivAt (fun t ↦ 1 - (1 - 2 * p) * t) (-(1 - 2 * p)) x := by
      simpa using ((hasDerivAt_id x).const_mul (1 - 2 * p)).const_sub 1
    have hd : HasDerivAt (bzRho p) ((1 - p) * ((1 - 2 * p) / (1 + (1 - 2 * p) * x)) +
        p * ((-(1 - 2 * p)) / (1 - (1 - 2 * p) * x))) x :=
      ((h1.log ha.ne').const_mul (1 - p)).fun_add ((h2.log hb.ne').const_mul p)
    rw [hd.deriv, show (1 - p) * ((1 - 2 * p) / (1 + (1 - 2 * p) * x)) +
        p * ((-(1 - 2 * p)) / (1 - (1 - 2 * p) * x)) =
      (1 - 2 * p) ^ 2 * (1 - x) / ((1 + (1 - 2 * p) * x) * (1 - (1 - 2 * p) * x)) by
        rw [mul_div_assoc', mul_div_assoc', div_add_div _ _ ha.ne' hb.ne',
          div_eq_div_iff (mul_pos ha hb).ne' (mul_pos ha hb).ne']; ring]
    exact div_pos (mul_pos (sq_pos_of_pos (by linarith)) (sub_pos.mpr hx.2)) (mul_pos ha hb)

/-- Monotonicity of `bzRho p` on `[-1, 1]` for `0 < p < 1 / 2`. -/
theorem bzRho_monotoneOn {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1 / 2) :
    MonotoneOn (bzRho p) (Set.Icc (-1) 1) := (bzRho_strictMonoOn hp₀ hp₁).monotoneOn

/-- Antisymmetric upper bound `bzRho p x + bzRho p (-x) ≤ 0` for `x ∈ [-1, 1]`. -/
theorem bzRho_add_neg_le_zero {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1 / 2)
    {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) : bzRho p x + bzRho p (-x) ≤ 0 := by
  have ha := one_add_mul_pos_of_mem_Icc hp₀ hp₁ hx
  have hb := one_sub_mul_pos_of_mem_Icc hp₀ hp₁ hx
  have h1 : 1 + (1 - 2 * p) * (-x) = 1 - (1 - 2 * p) * x := by ring
  have h2 : 1 - (1 - 2 * p) * (-x) = 1 + (1 - 2 * p) * x := by ring
  rw [show bzRho p x + bzRho p (-x) = Real.log ((1 + (1 - 2 * p) * x) * (1 - (1 - 2 * p) * x)) by
    rw [bzRho_def, bzRho_def, h1, h2, Real.log_mul ha.ne' hb.ne']; ring]
  exact Real.log_nonpos (mul_pos ha hb).le (by nlinarith [sq_nonneg ((1 - 2 * p) * x),
    show (1 + (1 - 2 * p) * x) * (1 - (1 - 2 * p) * x) = 1 - ((1 - 2 * p) * x) ^ 2 by ring])

/-- Strict positivity `0 < bzRho p x - bzRho p (-x)` for `0 < x ≤ 1` and `0 < p < 1 / 2`. -/
theorem bzRho_sub_neg_pos {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1 / 2)
    {x : ℝ} (hx₀ : 0 < x) (hx₁ : x ≤ 1) : 0 < bzRho p x - bzRho p (-x) :=
  sub_pos.mpr (bzRho_strictMonoOn hp₀ hp₁ ⟨by linarith, by linarith⟩ ⟨by linarith, hx₁⟩
    (by linarith))

/-- Variable-length BZ randomized endpoint-splitting probability
`d₂ / (d₁ + d₂)` where `dᵢ = bzRho p (bzTauᵢ q) - bzRho p (-bzTauᵢ q)`. -/
@[expose] noncomputable def bzVarSplitProb {n : ℕ} [NeZero n] (p : ℝ) (q : Fin n → ℝ) : ℝ :=
  (bzRho p (bzTau₂ q) - bzRho p (-bzTau₂ q)) /
    ((bzRho p (bzTau₁ q) - bzRho p (-bzTau₁ q)) + (bzRho p (bzTau₂ q) - bzRho p (-bzTau₂ q)))

/-- Definitional unfolding of `bzVarSplitProb`. -/
lemma bzVarSplitProb_def {n : ℕ} [NeZero n] (p : ℝ) (q : Fin n → ℝ) :
    bzVarSplitProb p q = (bzRho p (bzTau₂ q) - bzRho p (-bzTau₂ q)) /
      ((bzRho p (bzTau₁ q) - bzRho p (-bzTau₁ q)) +
        (bzRho p (bzTau₂ q) - bzRho p (-bzTau₂ q))) := rfl

private lemma bzVarSplitProb_denom_terms {n : ℕ} [NeZero n] {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1 / 2)
    {q : Fin n → ℝ} (hq_nonneg : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : Fin n, q i = 1) :
    0 ≤ bzRho p (bzTau₁ q) - bzRho p (-bzTau₁ q) ∧
      0 < bzRho p (bzTau₂ q) - bzRho p (-bzTau₂ q) := by
  have hτ₁_nn := bzTau₁_nonneg q; have hτ₁_le := bzTau₁_le_one hq_nonneg
  exact ⟨sub_nonneg.mpr (bzRho_monotoneOn hp₀ hp₁ ⟨by linarith, by linarith⟩
      ⟨by linarith, hτ₁_le⟩ (by linarith)),
    bzRho_sub_neg_pos hp₀ hp₁ (bzTau₂_pos hq_sum) (bzTau₂_le_one hq_nonneg hq_sum)⟩

/-- Nonnegativity of `bzVarSplitProb p q`. -/
theorem bzVarSplitProb_nonneg {n : ℕ} [NeZero n] {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1 / 2)
    {q : Fin n → ℝ} (hq_nonneg : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : Fin n, q i = 1) :
    0 ≤ bzVarSplitProb p q := by
  obtain ⟨_, hd₂⟩ := bzVarSplitProb_denom_terms hp₀ hp₁ hq_nonneg hq_sum
  rw [bzVarSplitProb_def]; exact div_nonneg hd₂.le (by linarith)

/-- Upper bound `bzVarSplitProb p q ≤ 1`. -/
theorem bzVarSplitProb_le_one {n : ℕ} [NeZero n] {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1 / 2)
    {q : Fin n → ℝ} (hq_nonneg : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : Fin n, q i = 1) :
    bzVarSplitProb p q ≤ 1 := by
  obtain ⟨_, hd₂⟩ := bzVarSplitProb_denom_terms hp₀ hp₁ hq_nonneg hq_sum
  rw [bzVarSplitProb_def, div_le_one (by linarith)]; linarith

/-- Balancing identity for `bzVarSplitProb`:
`π₁ * ρ(τ₁) + (1 - π₁) * ρ(-τ₂) = π₁ * ρ(-τ₁) + (1 - π₁) * ρ(τ₂)`. -/
theorem bzVarSplitProb_balance {n : ℕ} [NeZero n] {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1 / 2)
    {q : Fin n → ℝ} (hq_nonneg : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : Fin n, q i = 1) :
    bzVarSplitProb p q * bzRho p (bzTau₁ q) + (1 - bzVarSplitProb p q) * bzRho p (-bzTau₂ q) =
      bzVarSplitProb p q * bzRho p (-bzTau₁ q) + (1 - bzVarSplitProb p q) * bzRho p (bzTau₂ q) := by
  obtain ⟨hd₁, hd₂⟩ := bzVarSplitProb_denom_terms hp₀ hp₁ hq_nonneg hq_sum
  rw [bzVarSplitProb_def]; field_simp [(by linarith : (bzRho p (bzTau₁ q) - bzRho p (-bzTau₁ q)) +
    (bzRho p (bzTau₂ q) - bzRho p (-bzTau₂ q)) ≠ 0)]; ring

private lemma lt_one_of_pos_of_sum_eq_one {n : ℕ} (hn : 2 ≤ n) {q : Fin n → ℝ}
    (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin n, q i = 1) (l : Fin n) : q l < 1 := by
  obtain ⟨k, hk⟩ : ∃ k : Fin n, k ≠ l := by
    by_cases hl : l.val = 0
    · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hl] at h⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ hl (by simpa [Fin.ext_iff] using h.symm)⟩
  linarith [hq_pos k, (Finset.sum_pair hk.symm).symm.trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ (hq_pos i).le)]

/-- Center-case bound for `l = bzMedian q`:
`π₁ * ρ(T) + (1 - π₁) * ρ(-T) ≤ 0` for `T = (τ₁ - q j₀) / (1 - q j₀)`. -/
theorem bzVarSplitProb_center_le_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1 / 2) {q : Fin n → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hq_sum : ∑ i : Fin n, q i = 1) :
    let T := (bzTau₁ q - q (bzMedian q)) / (1 - q (bzMedian q))
    bzVarSplitProb p q * bzRho p T + (1 - bzVarSplitProb p q) * bzRho p (-T) ≤ 0 := by
  intro T
  have hq_nn : ∀ i, 0 ≤ q i := fun i ↦ (hq_pos i).le
  have h1q : 0 < 1 - q (bzMedian q) := sub_pos.mpr (lt_one_of_pos_of_sum_eq_one hn hq_pos hq_sum _)
  have hτ_sum := bzTau₁_add_bzTau₂ q
  have h1 := bzTau₁_le_one hq_nn; have h2 := bzTau₂_le_one hq_nn hq_sum
  have hT_mem : T ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by rw [le_div_iff₀ h1q]; linarith, by rw [div_le_one h1q]; linarith⟩
  have hnegT_mem : -T ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hT_mem.2], by linarith [hT_mem.1]⟩
  have hmain := bzRho_add_neg_le_zero hp₀ hp₁ hT_mem
  rw [show bzVarSplitProb p q * bzRho p T + (1 - bzVarSplitProb p q) * bzRho p (-T) =
      (1 / 2 : ℝ) * (bzRho p T + bzRho p (-T)) +
        (bzVarSplitProb p q - 1 / 2) * (bzRho p T - bzRho p (-T)) by ring]
  have hε_prod : (bzVarSplitProb p q - 1 / 2) * (bzRho p T - bzRho p (-T)) ≤ 0 := by
    obtain ⟨hd₁, hd₂⟩ := bzVarSplitProb_denom_terms hp₀ hp₁ hq_nn hq_sum
    have hden_pos : 0 < (bzRho p (bzTau₁ q) - bzRho p (-bzTau₁ q)) +
        (bzRho p (bzTau₂ q) - bzRho p (-bzTau₂ q)) := by linarith
    have hπ_sub : bzVarSplitProb p q - 1 / 2 = ((bzRho p (bzTau₂ q) - bzRho p (-bzTau₂ q)) -
        (bzRho p (bzTau₁ q) - bzRho p (-bzTau₁ q))) / (2 * ((bzRho p (bzTau₁ q) -
          bzRho p (-bzTau₁ q)) + (bzRho p (bzTau₂ q) - bzRho p (-bzTau₂ q)))) := by
      rw [bzVarSplitProb_def]; field_simp [hden_pos.ne']; ring
    have hT_eq : T = (bzTau₁ q - bzTau₂ q) / (2 * (1 - q (bzMedian q))) := by
      dsimp [T]; field_simp [h1q.ne']; linarith
    have ht₁ : bzTau₁ q ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [bzTau₁_nonneg q], h1⟩
    have ht₂ : bzTau₂ q ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [(bzTau₂_pos hq_sum).le], h2⟩
    have hnt₁ : -bzTau₁ q ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith [bzTau₁_nonneg q]⟩
    have hnt₂ : -bzTau₂ q ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith, by linarith [(bzTau₂_pos hq_sum).le]⟩
    have hmono := bzRho_monotoneOn hp₀ hp₁
    rcases le_total (bzTau₁ q) (bzTau₂ q) with hle | hle
    · have _ := hmono ht₁ ht₂ hle; have _ := hmono hnt₂ hnt₁ (by linarith)
      have hT_le : T ≤ 0 := by
        rw [hT_eq]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos
        (by rw [hπ_sub]; exact div_nonneg (by linarith) (by linarith))
        (sub_nonpos.mpr (hmono hT_mem hnegT_mem (by linarith)))
    · have _ := hmono ht₂ ht₁ hle; have _ := hmono hnt₁ hnt₂ (by linarith)
      have hT_nn : 0 ≤ T := by rw [hT_eq]; exact div_nonneg (by linarith) (by linarith)
      exact mul_nonpos_of_nonpos_of_nonneg
        (by rw [hπ_sub]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        (sub_nonneg.mpr (hmono hnegT_mem hT_mem (by linarith)))
  linarith

/-- Posterior log-odds `Real.log (q i / (1 - q i))` at interval `i : Fin n`. -/
@[expose] noncomputable def bzLogOdds {n : ℕ} (q : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.log (q i / (1 - q i))

/-- Definitional unfolding of `bzLogOdds`. -/
lemma bzLogOdds_def {n : ℕ} (q : Fin n → ℝ) (i : Fin n) :
    bzLogOdds q i = Real.log (q i / (1 - q i)) := rfl

private lemma tau_shift_mem_Icc {n : ℕ} (hn : 2 ≤ n) {q : Fin n → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hq_sum : ∑ i : Fin n, q i = 1) (j : Fin (n + 1)) (l : Fin n) :
    (bzLeftTau q j + (if j.val ≤ l.val then 1 else -1) * q l) / (1 - q l) ∈ Set.Icc (-1 : ℝ) 1 := by
  have h1ql : 0 < 1 - q l := sub_pos.mpr (lt_one_of_pos_of_sum_eq_one hn hq_pos hq_sum l)
  have hL_nn : 0 ≤ ∑ i : Fin n with i.val < j.val, q i := Finset.sum_nonneg fun i _ ↦ (hq_pos i).le
  rw [Set.mem_Icc, le_div_iff₀ h1ql, div_le_one h1ql, bzLeftTau_def]
  by_cases hjl : j.val ≤ l.val
  · have hnot : l ∉ Finset.univ.filter (fun i : Fin n ↦ i.val < j.val) := by simp [not_lt.mpr hjl]
    have h1 := Finset.sum_insert (s := Finset.univ.filter (fun i : Fin n ↦ i.val < j.val))
      (f := q) hnot
    have h2 : ∑ i ∈ insert l (Finset.univ.filter (fun i : Fin n ↦ i.val < j.val)), q i ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun i _ _ ↦ (hq_pos i).le).trans_eq hq_sum
    simp only [hjl, ↓reduceIte, one_mul]; constructor <;> linarith
  · have hql_le : q l ≤ ∑ i : Fin n with i.val < j.val, q i := Finset.single_le_sum
      (fun i _ ↦ (hq_pos i).le) (Finset.mem_filter.mpr ⟨Finset.mem_univ l, Nat.lt_of_not_le hjl⟩)
    have hL_le : ∑ i : Fin n with i.val < j.val, q i ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i _ _ ↦ (hq_pos i).le).trans_eq hq_sum
    simp only [hjl, ↓reduceIte, neg_mul, one_mul]; constructor <;> linarith

private lemma bzLogOdds_step_eq {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1 / 2)
    {q : Fin n → ℝ} (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin n, q i = 1)
    (j : Fin (n + 1)) (y : Bool) (l : Fin n) :
    let fac_y := if y == decide (j.val ≤ l.val) then 2 * (1 - p) else 2 * p
    let s_y : ℝ := if y then -1 else 1
    let τ' := (bzLeftTau q j + (if j.val ≤ l.val then 1 else -1) * q l) / (1 - q l)
    bzLogOdds (bzPosteriorUpdate p q j y) l - bzLogOdds q l =
      Real.log fac_y - Real.log (1 + s_y * (1 - 2 * p) * τ') := by
  intro fac_y s_y τ'
  have h1ql : 0 < 1 - q l := sub_pos.mpr (lt_one_of_pos_of_sum_eq_one hn hq_pos hq_sum l)
  have hτ'_mem := tau_shift_mem_Icc hn hq_pos hq_sum j l
  have hfac_pos : 0 < fac_y := by dsimp [fac_y]; split_ifs <;> linarith
  have hnum_pos : 0 < 1 + s_y * (1 - 2 * p) * τ' := by
    cases y
    · simpa [s_y, τ'] using one_add_mul_pos_of_mem_Icc hp₀ hp₁ hτ'_mem
    · have h := one_sub_mul_pos_of_mem_Icc hp₀ hp₁ hτ'_mem; dsimp [s_y, τ']; linarith
  have hdenom_pos : 0 < 1 + s_y * (1 - 2 * p) * bzLeftTau q j :=
    bzPosteriorUpdate_denom_pos hp₀ hp₁.le (fun i ↦ (hq_pos i).le) hq_sum j y
  have hupd : bzPosteriorUpdate p q j y l =
      fac_y * q l / (1 + s_y * (1 - 2 * p) * bzLeftTau q j) := by rw [bzPosteriorUpdate_def]
  have h1upd : 1 - bzPosteriorUpdate p q j y l =
      (1 - q l) * (1 + s_y * (1 - 2 * p) * τ') / (1 + s_y * (1 - 2 * p) * bzLeftTau q j) := by
    rw [one_sub_bzPosteriorUpdate_eq hp₀ hp₁.le (fun i ↦ (hq_pos i).le) hq_sum j y l]
    congr 1; by_cases hjl : j.val ≤ l.val <;> cases y <;> simp [s_y, τ', hjl] <;>
      field_simp [h1ql.ne'] <;> ring
  have hr1 : bzPosteriorUpdate p q j y l / (1 - bzPosteriorUpdate p q j y l) =
      (fac_y / (1 + s_y * (1 - 2 * p) * τ')) * (q l / (1 - q l)) := by
    conv_lhs => rhs; rw [h1upd]
    conv_lhs => lhs; rw [hupd]
    field_simp [hdenom_pos.ne', h1ql.ne', hnum_pos.ne']
  rw [bzLogOdds_def, bzLogOdds_def, hr1,
    Real.log_mul (div_pos hfac_pos hnum_pos).ne' (div_pos (hq_pos l) h1ql).ne',
    Real.log_div hfac_pos.ne' hnum_pos.ne']
  ring

/-- Uniform step-size bound `|bzLogOdds q' l - bzLogOdds q l| ≤ Real.log ((1 - p) / p)` for any
`2 ≤ n`, `0 < p < 1 / 2`, positive distribution `q`, query `j`, and bit `y`. -/
theorem bzLogOdds_step_bound {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1 / 2)
    {q : Fin n → ℝ} (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin n, q i = 1)
    (j : Fin (n + 1)) (y : Bool) (l : Fin n) :
    |bzLogOdds (bzPosteriorUpdate p q j y) l - bzLogOdds q l| ≤ Real.log ((1 - p) / p) := by
  have hm := tau_shift_mem_Icc hn hq_pos hq_sum j l
  let num := if y == decide (j.val ≤ l.val) then 2 * (1 - p) else 2 * p
  let den := 1 + (if y then (-1 : ℝ) else 1) * (1 - 2 * p) *
    ((bzLeftTau q j + (if j.val ≤ l.val then 1 else -1) * q l) / (1 - q l))
  have hnum_b : 2 * p ≤ num ∧ num ≤ 2 * (1 - p) := by
    dsimp [num]; split_ifs <;> constructor <;> linarith
  have hden_b : 2 * p ≤ den ∧ den ≤ 2 * (1 - p) := by
    dsimp [den]; cases y <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul] <;>
      constructor <;> nlinarith [hm.1, hm.2]
  have hden_pos : 0 < den := by linarith
  have hnum_pos : 0 < num := by linarith
  rw [(bzLogOdds_step_eq hn hp₀ hp₁ hq_pos hq_sum j y l).trans
    (Real.log_div hnum_pos.ne' hden_pos.ne').symm]
  refine abs_le.mpr ⟨?_, Real.log_le_log (div_pos hnum_pos hden_pos)
    ((div_le_div₀ (by linarith) hnum_b.2 (by linarith) hden_b.1).trans_eq
      (by field_simp [hp₀.ne']))⟩
  rw [← Real.log_inv, inv_div]
  exact Real.log_le_log (div_pos hp₀ (by linarith))
    ((by field_simp [(by linarith : 1 - p ≠ 0)] : p / (1 - p) = (2 * p) / (2 * (1 - p))).trans_le
      (div_le_div₀ (by linarith) hnum_b.1 hden_pos hden_b.2))

private lemma bzLogOdds_condExp_eq {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1 / 2)
    {q : Fin n → ℝ} (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin n, q i = 1)
    (j : Fin (n + 1)) (l : Fin n) :
    let b := decide (j.val ≤ l.val)
    let τ' := (bzLeftTau q j + (if j.val ≤ l.val then 1 else -1) * q l) / (1 - q l)
    (1 - p) * (bzLogOdds (bzPosteriorUpdate p q j b) l - bzLogOdds q l) +
        p * (bzLogOdds (bzPosteriorUpdate p q j (!b)) l - bzLogOdds q l) =
      (Real.log 2 - Real.binEntropy p) - bzRho p (if j.val ≤ l.val then -τ' else τ') := by
  intro b τ'
  have hbin : (1 - p) * Real.log (2 * (1 - p)) + p * Real.log (2 * p) =
      Real.log 2 - Real.binEntropy p := by
    rw [Real.log_mul two_ne_zero (by linarith : (1 - p) ≠ 0), Real.log_mul two_ne_zero hp₀.ne',
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    dsimp only [Real.negMulLog]; ring
  have hstep : ∀ y : Bool, bzLogOdds (bzPosteriorUpdate p q j y) l - bzLogOdds q l =
      Real.log (if y == b then 2 * (1 - p) else 2 * p) -
        Real.log (1 + (if y then -1 else 1) * (1 - 2 * p) * τ') :=
    fun y ↦ bzLogOdds_step_eq hn hp₀ hp₁ hq_pos hq_sum j y l
  by_cases hjl : j.val ≤ l.val
  · have hb_t : b = true := decide_eq_true hjl
    have h1 := hstep true; have h2 := hstep false
    simp only [hb_t, beq_self_eq_true, ↓reduceIte, Bool.false_beq, Bool.false_eq_true, one_mul,
      neg_mul] at h1 h2
    simp only [hb_t, Bool.not_true, h1, h2, hjl, ↓reduceIte, bzRho_def, mul_neg, sub_neg_eq_add,
      Bool.false_eq_true]
    rw [← hbin]; ring
  · have hb_f : b = false := decide_eq_false hjl
    have h1 := hstep false; have h2 := hstep true
    simp only [hb_f, beq_self_eq_true, ↓reduceIte, Bool.true_beq, Bool.false_eq_true, one_mul,
      neg_mul] at h1 h2
    simp only [hb_f, Bool.not_false, h1, h2, hjl, ↓reduceIte, bzRho_def, ← sub_eq_add_neg]
    rw [← hbin]; ring

/-- Expected one-step log-odds drift lower bound:
`Real.log 2 - Real.binEntropy p ≤ E_{j*, y}[bzLogOdds q' l - bzLogOdds q l]`. -/
theorem bzLogOdds_expectedDrift_ge {n : ℕ} [NeZero n] (hn : 2 ≤ n) {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p < 1 / 2) {q : Fin n → ℝ} (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin n, q i = 1)
    (l : Fin n) :
    let j₀ := bzMedian q
    let π₁ := bzVarSplitProb p q
    let stepExp := fun j : Fin (n + 1) ↦
      let b := decide (j.val ≤ l.val)
      (1 - p) * (bzLogOdds (bzPosteriorUpdate p q j b) l - bzLogOdds q l) +
        p * (bzLogOdds (bzPosteriorUpdate p q j (!b)) l - bzLogOdds q l)
    Real.log 2 - Real.binEntropy p ≤
      π₁ * stepExp j₀.castSucc + (1 - π₁) * stepExp j₀.succ := by
  intro j₀ π₁ stepExp
  have hq_nn : ∀ i, 0 ≤ q i := fun i ↦ (hq_pos i).le
  have h1ql : 0 < 1 - q l := sub_pos.mpr (lt_one_of_pos_of_sum_eq_one hn hq_pos hq_sum l)
  have hπ₁_nn := bzVarSplitProb_nonneg hp₀ hp₁ hq_nn hq_sum
  have hπ₂_nn : 0 ≤ 1 - π₁ := sub_nonneg.mpr (bzVarSplitProb_le_one hp₀ hp₁ hq_nn hq_sum)
  have hleft1 : bzLeftTau q j₀.castSucc = -bzTau₁ q := by rw [bzTau₁_def, neg_neg]
  have hleft2 : bzLeftTau q j₀.succ = bzTau₂ q := rfl
  have ht₁ : bzTau₁ q ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [bzTau₁_nonneg q], bzTau₁_le_one hq_nn⟩
  have hnt₁ : -bzTau₁ q ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht₁.2], by linarith [bzTau₁_nonneg q]⟩
  have ht₂ : bzTau₂ q ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [(bzTau₂_pos hq_sum).le], bzTau₂_le_one hq_nn hq_sum⟩
  have hnt₂ : -bzTau₂ q ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [ht₂.2], by linarith [(bzTau₂_pos hq_sum).le]⟩
  have hbal := bzVarSplitProb_balance hp₀ hp₁ hq_nn hq_sum
  have hz1 := bzRho_add_neg_le_zero hp₀ hp₁ ht₁; have hz2 := bzRho_add_neg_le_zero hp₀ hp₁ ht₂
  have hbal_sum : (π₁ * bzRho p (-bzTau₁ q) + (1 - π₁) * bzRho p (bzTau₂ q)) +
      (π₁ * bzRho p (bzTau₁ q) + (1 - π₁) * bzRho p (-bzTau₂ q)) ≤ 0 := by
    rw [show (π₁ * bzRho p (-bzTau₁ q) + (1 - π₁) * bzRho p (bzTau₂ q)) +
        (π₁ * bzRho p (bzTau₁ q) + (1 - π₁) * bzRho p (-bzTau₂ q)) =
      π₁ * (bzRho p (bzTau₁ q) + bzRho p (-bzTau₁ q)) +
        (1 - π₁) * (bzRho p (bzTau₂ q) + bzRho p (-bzTau₂ q)) by ring]
    nlinarith
  have hbal1 : π₁ * bzRho p (-bzTau₁ q) + (1 - π₁) * bzRho p (bzTau₂ q) ≤ 0 := by
    dsimp [π₁] at *; linarith
  have hbal2 : π₁ * bzRho p (bzTau₁ q) + (1 - π₁) * bzRho p (-bzTau₂ q) ≤ 0 := by
    dsimp [π₁] at *; linarith
  have hmono := bzRho_monotoneOn hp₀ hp₁
  have hs1 : stepExp j₀.castSucc = (Real.log 2 - Real.binEntropy p) -
      bzRho p (if j₀.castSucc.val ≤ l.val then
        -((bzLeftTau q j₀.castSucc + (if j₀.castSucc.val ≤ l.val then 1 else -1) * q l) / (1 - q l))
      else (bzLeftTau q j₀.castSucc + (if j₀.castSucc.val ≤ l.val then 1 else -1) * q l) /
        (1 - q l)) := bzLogOdds_condExp_eq hn hp₀ hp₁ hq_pos hq_sum j₀.castSucc l
  have hs2 : stepExp j₀.succ = (Real.log 2 - Real.binEntropy p) -
      bzRho p (if j₀.succ.val ≤ l.val then
        -((bzLeftTau q j₀.succ + (if j₀.succ.val ≤ l.val then 1 else -1) * q l) / (1 - q l))
      else (bzLeftTau q j₀.succ + (if j₀.succ.val ≤ l.val then 1 else -1) * q l) /
        (1 - q l)) := bzLogOdds_condExp_eq hn hp₀ hp₁ hq_pos hq_sum j₀.succ l
  rw [hs1, hs2, show ∀ a b : ℝ, π₁ * ((Real.log 2 - Real.binEntropy p) - a) +
      (1 - π₁) * ((Real.log 2 - Real.binEntropy p) - b) =
    (Real.log 2 - Real.binEntropy p) - (π₁ * a + (1 - π₁) * b) from fun _ _ ↦ by ring]
  rcases lt_trichotomy l j₀ with hl | rfl | hl
  · have hj1 : ¬ j₀.castSucc.val ≤ l.val := by rw [Fin.val_castSucc]; exact not_le_of_gt hl
    have hj2 : ¬ j₀.succ.val ≤ l.val := by
      rw [Fin.val_succ]; exact not_le_of_gt (Nat.lt_succ_of_lt hl)
    have hx₁_mem := tau_shift_mem_Icc hn hq_pos hq_sum j₀.castSucc l
    have hx₂_mem := tau_shift_mem_Icc hn hq_pos hq_sum j₀.succ l
    simp only [hj1, hj2, hleft1, hleft2, ↓reduceIte] at hx₁_mem hx₂_mem ⊢
    have hr1 := hmono hx₁_mem hnt₁ (by rw [div_le_iff₀ h1ql]; nlinarith [hq_pos l, bzTau₁_nonneg q])
    have hr2 := hmono hx₂_mem ht₂ (by rw [div_le_iff₀ h1ql]; nlinarith [hq_pos l, ht₂.2])
    linarith [mul_le_mul_of_nonneg_left hr1 hπ₁_nn, mul_le_mul_of_nonneg_left hr2 hπ₂_nn]
  · have hj1 : j₀.castSucc.val ≤ j₀.val := by rw [Fin.val_castSucc]
    have hj2 : ¬ j₀.succ.val ≤ j₀.val := by rw [Fin.val_succ]; omega
    simp only [hj1, hj2, hleft1, hleft2, ↓reduceIte]
    have hτ_sum := bzTau₁_add_bzTau₂ q
    rw [show -((-bzTau₁ q + 1 * q j₀) / (1 - q j₀)) = (bzTau₁ q - q j₀) / (1 - q j₀) by ring,
      show (bzTau₂ q + -1 * q j₀) / (1 - q j₀) = -((bzTau₁ q - q j₀) / (1 - q j₀)) by
        rw [show bzTau₂ q + -1 * q j₀ = -(bzTau₁ q - q j₀) by linarith]; ring]
    linarith [bzVarSplitProb_center_le_zero hn hp₀ hp₁ hq_pos hq_sum]
  · have hj1 : j₀.castSucc.val ≤ l.val := by rw [Fin.val_castSucc]; exact hl.le
    have hj2 : j₀.succ.val ≤ l.val := by rw [Fin.val_succ]; exact Nat.succ_le_of_lt hl
    have hx₁_mem := tau_shift_mem_Icc hn hq_pos hq_sum j₀.castSucc l
    have hx₂_mem := tau_shift_mem_Icc hn hq_pos hq_sum j₀.succ l
    simp only [hj1, hj2, hleft1, hleft2, ↓reduceIte] at hx₁_mem hx₂_mem ⊢
    have hnx₁ : -((-bzTau₁ q + 1 * q l) / (1 - q l)) ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [hx₁_mem.2], by linarith [hx₁_mem.1]⟩
    have hnx₂ : -((bzTau₂ q + 1 * q l) / (1 - q l)) ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [hx₂_mem.2], by linarith [hx₂_mem.1]⟩
    have hr1 := hmono hnx₁ ht₁ (by rw [neg_le, le_div_iff₀ h1ql]; nlinarith [hq_pos l, ht₁.2])
    have hr2 := hmono hnx₂ hnt₂
      (by rw [neg_le, le_div_iff₀ h1ql]; nlinarith [hq_pos l, bzTau₂_pos hq_sum])
    linarith [mul_le_mul_of_nonneg_left hr1 hπ₁_nn, mul_le_mul_of_nonneg_left hr2 hπ₂_nn]

end BZRhoAndSplit

section VariableLengthBZ

/-- Deterministic variable-length Burnashev--Zigangirov noisy interval search code with target
error parameter `Pe` and random seed sequence `ω₀ : ℕ → unitInterval`. -/
@[expose] noncomputable def vlbzDetNoisySearchCode (n : ℕ) [NeZero n] (p Pe : ℝ)
    (ω₀ : ℕ → unitInterval) : DetNoisySearchCode n where
  step k h := by
    classical
    exact if n < 2 then Sum.inl ⟨0, NeZero.pos n⟩
    else
      let q := bzPosterior p k h
      if ∃ i : Fin n, -Real.log Pe ≤ bzLogOdds q i then Sum.inl (bzArgmax q)
      else Sum.inr (if (ω₀ k : ℝ) < bzVarSplitProb p q then (bzMedian q).castSucc else
        (bzMedian q).succ)

/-- Randomized variable-length Burnashev--Zigangirov noisy interval search code over `Fin n`
using i.i.d. uniform random seeds `unitSeedMeasure` on `ℕ → unitInterval`. -/
@[expose]
noncomputable def vlbzNoisySearchCode (n : ℕ) [NeZero n] (p Pe : ℝ) : NoisySearchCode n where
  Ω₀ := ℕ → unitInterval
  μ₀ := unitSeedMeasure
  search := vlbzDetNoisySearchCode n p Pe
  measurable_step k h := by
    classical
    by_cases hn : n < 2
    · rw [show (fun ω₀ : ℕ → unitInterval ↦ (vlbzDetNoisySearchCode n p Pe ω₀).step k h) =
          fun _ ↦ Sum.inl ⟨0, NeZero.pos n⟩ by funext ω₀; simp [vlbzDetNoisySearchCode, hn]]
      exact measurable_const
    · by_cases hstop : ∃ i : Fin n, -Real.log Pe ≤ bzLogOdds (bzPosterior p k h) i
      · rw [show (fun ω₀ : ℕ → unitInterval ↦ (vlbzDetNoisySearchCode n p Pe ω₀).step k h) =
            fun _ ↦ Sum.inl (bzArgmax (bzPosterior p k h)) by
          funext ω₀; simp [vlbzDetNoisySearchCode, hn, hstop]]
        exact measurable_const
      · rw [show (fun ω₀ : ℕ → unitInterval ↦ (vlbzDetNoisySearchCode n p Pe ω₀).step k h) =
            fun ω₀ ↦ if (ω₀ k : ℝ) < bzVarSplitProb p (bzPosterior p k h) then
              Sum.inr (bzMedian (bzPosterior p k h)).castSucc
            else Sum.inr (bzMedian (bzPosterior p k h)).succ by
          funext ω₀; simp only [vlbzDetNoisySearchCode, hn, hstop, ↓reduceIte]; split_ifs <;> rfl]
        exact Measurable.ite
          (measurableSet_lt (measurable_subtype_coe.comp (measurable_pi_apply k)) measurable_const)
          measurable_const measurable_const

private lemma vlbz_decisionAt_zero {n : ℕ} (S : DetNoisySearchCode n) (l : Fin n)
    (z : ℕ → Bool) : S.decisionAt l z 0 = (S.step 0 ![]).elim some (fun _ ↦ none) := rfl

private lemma vlbz_decisionAt_succ {n : ℕ} (S : DetNoisySearchCode n) (l : Fin n)
    (z : ℕ → Bool) (k : ℕ) : S.decisionAt l z (k + 1) = match S.decisionAt l z k with
      | some d => some d
      | none => (S.step (k + 1) (S.history l z (k + 1))).elim some (fun _ ↦ none) := rfl

private lemma vlbz_estimate_eq {n : ℕ} [NeZero n] (S : DetNoisySearchCode n) (l : Fin n)
    (z : ℕ → Bool) : S.estimate l z = (S.decisionAt l z (S.stoppingTime l z).toNat).getD 0 := rfl

/-- When `n = 1`, `vlbzDetNoisySearchCode` stops immediately at step `0`. -/
@[simp] theorem vlbzDetNoisySearchCode_one_stoppingTime (p Pe : ℝ) (ω₀ : ℕ → unitInterval)
    (l : Fin 1) (z : ℕ → Bool) :
    (vlbzDetNoisySearchCode 1 p Pe ω₀).stoppingTime l z = ((0 : ℕ) : ℕ∞) := by
  rw [DetNoisySearchCode.stoppingTime_eq_iff]
  exact ⟨by rw [vlbz_decisionAt_zero]; simp [vlbzDetNoisySearchCode],
    fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩

private lemma vlbzDet_step_of_stop {n : ℕ} [NeZero n] (hn : 2 ≤ n) (p Pe : ℝ)
    (ω₀ : ℕ → unitInterval) {k : ℕ} {h : Fin k → Fin (n + 1) × Bool}
    (hstop : ∃ i : Fin n, -Real.log Pe ≤ bzLogOdds (bzPosterior p k h) i) :
    (vlbzDetNoisySearchCode n p Pe ω₀).step k h = Sum.inl (bzArgmax (bzPosterior p k h)) := by
  classical
  have hn_not : ¬ n < 2 := by omega
  simp [vlbzDetNoisySearchCode, hn_not, hstop]

private lemma vlbzDet_step_of_cont {n : ℕ} [NeZero n] (hn : 2 ≤ n) (p Pe : ℝ)
    (ω₀ : ℕ → unitInterval) {k : ℕ} {h : Fin k → Fin (n + 1) × Bool}
    (hcont : ¬ ∃ i : Fin n, -Real.log Pe ≤ bzLogOdds (bzPosterior p k h) i) :
    (vlbzDetNoisySearchCode n p Pe ω₀).step k h = Sum.inr
      (if (ω₀ k : ℝ) < bzVarSplitProb p (bzPosterior p k h) then
        (bzMedian (bzPosterior p k h)).castSucc else (bzMedian (bzPosterior p k h)).succ) := by
  classical
  have hn_not : ¬ n < 2 := by omega
  simp [vlbzDetNoisySearchCode, hn_not, hcont]

end VariableLengthBZ

section ExpectedQueries

private noncomputable def bzVarFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace ((ℕ → unitInterval) × (ℕ → Bool))) where
  seq k := ⨆ (j : ℕ) (_ : j < k),
    MeasurableSpace.comap (fun q : (ℕ → unitInterval) × (ℕ → Bool) ↦ (q.1 j, q.2 j))
      inferInstance
  mono' _ _ hmn :=
    iSup₂_le fun j hj ↦ le_iSup_of_le j (le_iSup_of_le (lt_of_lt_of_le hj hmn) le_rfl)
  le' _ := iSup₂_le fun j _ ↦
    (((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)).comap_le

private noncomputable def bzVarPrefixHistory {n : ℕ} [NeZero n] (p : ℝ) (l : Fin n) :
    (k : ℕ) → (Fin k → unitInterval) × (Fin k → Bool) → Fin k → Fin (n + 1) × Bool
  | 0, _ => ![]
  | k + 1, u_b =>
    let h := bzVarPrefixHistory p l k (Fin.init u_b.1, Fin.init u_b.2)
    let q := bzPosterior p k h; let j₀ := bzMedian q
    let jStar := if (u_b.1 (Fin.last k) : ℝ) < bzVarSplitProb p q then j₀.castSucc else j₀.succ
    Fin.snoc h (jStar, xor (decide (jStar.val ≤ l.val)) (u_b.2 (Fin.last k)))

private noncomputable def bzVarProdHistory {n : ℕ} [NeZero n] (p : ℝ) (l : Fin n) (k : ℕ)
    (q : (ℕ → unitInterval) × (ℕ → Bool)) : Fin k → Fin (n + 1) × Bool :=
  bzVarPrefixHistory p l k (fun i : Fin k ↦ q.1 i, fun i : Fin k ↦ q.2 i)

private lemma measurable_comp_finite_var {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [Finite α] [MeasurableSingletonClass α]
    {g : Ω → α} (hg : Measurable g) {F : α → Ω → β} (hF : ∀ a, Measurable (F a)) :
    Measurable fun ω ↦ F (g ω) ω := fun s hs ↦ by
  rw [show (fun ω ↦ F (g ω) ω) ⁻¹' s = ⋃ a : α, (g ⁻¹' {a}) ∩ (F a ⁻¹' s) by ext ω; simp]
  exact MeasurableSet.iUnion fun a ↦ (hg (measurableSet_singleton a)).inter (hF a hs)

private lemma measurable_bzVarPrefixHistory {n : ℕ} [NeZero n] (p : ℝ) (l : Fin n) (k : ℕ) :
    Measurable (bzVarPrefixHistory p l k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    let F : (Fin k → Fin (n + 1) × Bool) →
        (Fin (k + 1) → unitInterval) × (Fin (k + 1) → Bool) → Fin (k + 1) → Fin (n + 1) × Bool :=
      fun h u_b ↦
        let q := bzPosterior p k h; let j₀ := bzMedian q
        let jStar := if (u_b.1 (Fin.last k) : ℝ) < bzVarSplitProb p q then j₀.castSucc else j₀.succ
        Fin.snoc h (jStar, xor (decide (jStar.val ≤ l.val)) (u_b.2 (Fin.last k)))
    refine measurable_comp_finite_var (F := F) (ih.comp
      ((measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_fst).prodMk
        (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_snd)))
      fun h ↦ ?_
    let q := bzPosterior p k h; let j₀ := bzMedian q
    have hj : Measurable (fun u_b : (Fin (k + 1) → unitInterval) × (Fin (k + 1) → Bool) ↦
        if (u_b.1 (Fin.last k) : ℝ) < bzVarSplitProb p q then j₀.castSucc else j₀.succ) :=
      Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp
        ((measurable_pi_apply (Fin.last k)).comp measurable_fst)) measurable_const)
        measurable_const measurable_const
    exact (measurable_of_finite (fun jy : Fin (n + 1) × Bool ↦
      (Fin.snoc h jy : Fin (k + 1) → Fin (n + 1) × Bool))).comp
      (hj.prodMk ((measurable_of_finite (fun ab : Fin (n + 1) × Bool ↦
        xor (decide (ab.1.val ≤ l.val)) ab.2)).comp
        (hj.prodMk ((measurable_pi_apply (Fin.last k)).comp measurable_snd))))

private lemma bzVarFiltration_le_comap (k : ℕ) :
    bzVarFiltration k ≤ MeasurableSpace.comap
      (fun q : (ℕ → unitInterval) × (ℕ → Bool) ↦ (fun i : Fin k ↦ q.1 i, fun i : Fin k ↦ q.2 i))
      inferInstance := by
  refine iSup₂_le fun j hj ↦ ?_
  rw [show (fun q : (ℕ → unitInterval) × (ℕ → Bool) ↦ (q.1 j, q.2 j)) =
      (fun p : (Fin k → unitInterval) × (Fin k → Bool) ↦ (p.1 ⟨j, hj⟩, p.2 ⟨j, hj⟩)) ∘
        (fun q ↦ (fun i : Fin k ↦ q.1 i, fun i : Fin k ↦ q.2 i)) from rfl,
    ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (((measurable_pi_apply (⟨j, hj⟩ : Fin k)).comp measurable_fst).prodMk
      ((measurable_pi_apply (⟨j, hj⟩ : Fin k)).comp measurable_snd)).comap_le

private lemma measurable_bzVarFiltration_prefix (k : ℕ) :
    Measurable[bzVarFiltration k]
      (fun q : (ℕ → unitInterval) × (ℕ → Bool) ↦
        (fun i : Fin k ↦ q.1 i, fun i : Fin k ↦ q.2 i)) := by
  have hpair : ∀ (j : ℕ) (hj : j < k), Measurable[bzVarFiltration k]
      (fun q : (ℕ → unitInterval) × (ℕ → Bool) ↦ (q.1 j, q.2 j)) := fun j hj ↦
    @Measurable.of_comap_le _ _ (bzVarFiltration k) _ _ (le_iSup_of_le j (le_iSup_of_le hj le_rfl))
  exact ((@measurable_pi_iff ((ℕ → unitInterval) × (ℕ → Bool)) (Fin k) (fun _ ↦ unitInterval)
      (bzVarFiltration k) _ _).mpr fun i ↦ measurable_fst.comp (hpair i.1 i.2)).prodMk
    ((@measurable_pi_iff ((ℕ → unitInterval) × (ℕ → Bool)) (Fin k) (fun _ ↦ Bool)
      (bzVarFiltration k) _ _).mpr fun i ↦ measurable_snd.comp (hpair i.1 i.2))

private lemma indepFun_prod_pair_var {Ω₁ Ω₂ α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace β₁] [MeasurableSpace β₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {X₁ : Ω₁ → α₁} {Y₁ : Ω₁ → β₁} {X₂ : Ω₂ → α₂} {Y₂ : Ω₂ → β₂}
    (hX₁ : Measurable X₁) (hY₁ : Measurable Y₁) (hX₂ : Measurable X₂) (hY₂ : Measurable Y₂)
    (h1 : IndepFun X₁ Y₁ μ₁) (h2 : IndepFun X₂ Y₂ μ₂) :
    IndepFun (fun p : Ω₁ × Ω₂ ↦ (X₁ p.1, X₂ p.2))
      (fun p : Ω₁ × Ω₂ ↦ (Y₁ p.1, Y₂ p.2)) (μ₁.prod μ₂) := by
  refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun S T hS hT ↦ ?_
  have hm_S : MeasurableSet ((fun p : Ω₁ × Ω₂ ↦ (X₁ p.1, X₂ p.2)) ⁻¹' S) :=
    ((hX₁.comp measurable_fst).prodMk (hX₂.comp measurable_snd)) hS
  have hm_T : MeasurableSet ((fun p : Ω₁ × Ω₂ ↦ (Y₁ p.1, Y₂ p.2)) ⁻¹' T) :=
    ((hY₁.comp measurable_fst).prodMk (hY₂.comp measurable_snd)) hT
  rw [Measure.prod_apply (hm_S.inter hm_T), Measure.prod_apply hm_S, Measure.prod_apply hm_T]
  have h_inner : ∀ ω₁ : Ω₁,
      μ₂ (Prod.mk ω₁ ⁻¹' (((fun p : Ω₁ × Ω₂ ↦ (X₁ p.1, X₂ p.2)) ⁻¹' S) ∩
        ((fun p : Ω₁ × Ω₂ ↦ (Y₁ p.1, Y₂ p.2)) ⁻¹' T))) =
        (μ₂.map X₂) (Prod.mk (X₁ ω₁) ⁻¹' S) * (μ₂.map Y₂) (Prod.mk (Y₁ ω₁) ⁻¹' T) := fun ω₁ ↦ by
    rw [show Prod.mk ω₁ ⁻¹' (((fun p : Ω₁ × Ω₂ ↦ (X₁ p.1, X₂ p.2)) ⁻¹' S) ∩
        ((fun p : Ω₁ × Ω₂ ↦ (Y₁ p.1, Y₂ p.2)) ⁻¹' T)) =
        X₂ ⁻¹' (Prod.mk (X₁ ω₁) ⁻¹' S) ∩ Y₂ ⁻¹' (Prod.mk (Y₁ ω₁) ⁻¹' T) by ext ω₂; simp,
      indepFun_iff_measure_inter_preimage_eq_mul.mp h2 _ _
        (measurable_prodMk_left hS) (measurable_prodMk_left hT),
      ← Measure.map_apply hX₂ (measurable_prodMk_left hS),
      ← Measure.map_apply hY₂ (measurable_prodMk_left hT)]
  have h_S : ∀ ω₁ : Ω₁, μ₂ (Prod.mk ω₁ ⁻¹' ((fun p : Ω₁ × Ω₂ ↦ (X₁ p.1, X₂ p.2)) ⁻¹' S)) =
      (μ₂.map X₂) (Prod.mk (X₁ ω₁) ⁻¹' S) := fun ω₁ ↦ by
    change μ₂ (X₂ ⁻¹' (Prod.mk (X₁ ω₁) ⁻¹' S)) = _
    rw [← Measure.map_apply hX₂ (measurable_prodMk_left hS)]
  have h_T : ∀ ω₁ : Ω₁, μ₂ (Prod.mk ω₁ ⁻¹' ((fun p : Ω₁ × Ω₂ ↦ (Y₁ p.1, Y₂ p.2)) ⁻¹' T)) =
      (μ₂.map Y₂) (Prod.mk (Y₁ ω₁) ⁻¹' T) := fun ω₁ ↦ by
    change μ₂ (Y₂ ⁻¹' (Prod.mk (Y₁ ω₁) ⁻¹' T)) = _
    rw [← Measure.map_apply hY₂ (measurable_prodMk_left hT)]
  simp_rw [h_inner, h_S, h_T]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    ((measurable_measure_prodMk_left hS).comp hX₁) ((measurable_measure_prodMk_left hT).comp hY₁)
    (h1.comp (measurable_measure_prodMk_left hS) (measurable_measure_prodMk_left hT))

private noncomputable def bzVarStepLogOdds {n : ℕ} [NeZero n] (p : ℝ) (l : Fin n)
    (q : Fin n → ℝ) (u : unitInterval) (z : Bool) : ℝ :=
  let j₀ := bzMedian q
  let jStar := if (u : ℝ) < bzVarSplitProb p q then j₀.castSucc else j₀.succ
  bzLogOdds (bzPosteriorUpdate p q jStar (xor (decide (jStar.val ≤ l.val)) z)) l

private lemma measurable_bzVarStepLogOdds_pair {n : ℕ} [NeZero n] (p : ℝ) (l : Fin n)
    (q : Fin n → ℝ) :
    Measurable (fun xz : unitInterval × Bool ↦ bzVarStepLogOdds p l q xz.1 xz.2) := by
  let f1 : Bool → ℝ := fun z ↦ bzLogOdds (bzPosteriorUpdate p q (bzMedian q).castSucc
    (xor (decide ((bzMedian q).castSucc.val ≤ l.val)) z)) l
  let f2 : Bool → ℝ := fun z ↦ bzLogOdds (bzPosteriorUpdate p q (bzMedian q).succ
    (xor (decide ((bzMedian q).succ.val ≤ l.val)) z)) l
  rw [show (fun xz : unitInterval × Bool ↦ bzVarStepLogOdds p l q xz.1 xz.2) =
      fun xz ↦ if (xz.1 : ℝ) < bzVarSplitProb p q then f1 xz.2 else f2 xz.2 by
    funext xz; simp only [bzVarStepLogOdds, f1, f2]; split_ifs <;> rfl]
  exact Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp measurable_fst)
    measurable_const) ((measurable_of_finite f1).comp measurable_snd)
    ((measurable_of_finite f2).comp measurable_snd)

private lemma bzVarStepLogOdds_bounded {n : ℕ} [NeZero n] (p : ℝ) (l : Fin n) (q : Fin n → ℝ) :
    ∃ M : ℝ, ∀ u z, |bzVarStepLogOdds p l q u z| ≤ M := by
  let f : Bool × Bool → ℝ := fun ab ↦
    let jStar := if ab.1 then (bzMedian q).castSucc else (bzMedian q).succ
    |bzLogOdds (bzPosteriorUpdate p q jStar (xor (decide (jStar.val ≤ l.val)) ab.2)) l|
  refine ⟨Finset.univ.sup' Finset.univ_nonempty f, fun u z ↦ ?_⟩
  rw [show |bzVarStepLogOdds p l q u z| = f (decide ((u : ℝ) < bzVarSplitProb p q), z) by
    simp only [bzVarStepLogOdds, f]; by_cases hu : (u : ℝ) < bzVarSplitProb p q <;> simp [hu]]
  exact Finset.le_sup' f (Finset.mem_univ _)

private lemma bzVarStepLogOdds_integral_ge {n : ℕ} [NeZero n] (hn : 2 ≤ n) {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2) {q : Fin n → ℝ}
    (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin n, q i = 1) (l : Fin n) :
    bzLogOdds q l + (Real.log 2 - Real.binEntropy (p : ℝ)) ≤
      ∫ xz : unitInterval × Bool, bzVarStepLogOdds (p : ℝ) l q xz.1 xz.2
        ∂((volume : Measure unitInterval).prod
          (ProbabilityTheory.bernoulliMeasure true false p)) := by
  obtain ⟨M, hM⟩ := bzVarStepLogOdds_bounded (p : ℝ) l q
  rw [integral_prod _ (Integrable.of_mem_Icc (-M) M
    (measurable_bzVarStepLogOdds_pair _ l q).aemeasurable
    (Filter.Eventually.of_forall fun xz ↦ abs_le.mp (hM xz.1 xz.2)))]
  let f1 : Bool → ℝ := fun z ↦ bzLogOdds (bzPosteriorUpdate (p : ℝ) q (bzMedian q).castSucc
    (xor (decide ((bzMedian q).castSucc.val ≤ l.val)) z)) l
  let f2 : Bool → ℝ := fun z ↦ bzLogOdds (bzPosteriorUpdate (p : ℝ) q (bzMedian q).succ
    (xor (decide ((bzMedian q).succ.val ≤ l.val)) z)) l
  let c₁ := (1 - (p : ℝ)) * f1 false + (p : ℝ) * f1 true
  let c₂ := (1 - (p : ℝ)) * f2 false + (p : ℝ) * f2 true
  have heq_inner : ∀ u : unitInterval,
      (∫ z : Bool, bzVarStepLogOdds (p : ℝ) l q u z
        ∂ProbabilityTheory.bernoulliMeasure true false p) =
      if (u : ℝ) < bzVarSplitProb (p : ℝ) q then c₁ else c₂ := fun u ↦ by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [smul_eq_mul, bernoulliMeasure_bool_real_singleton_true,
      bernoulliMeasure_bool_real_singleton_false, bzVarStepLogOdds]
    by_cases hu : (u : ℝ) < bzVarSplitProb (p : ℝ) q
    · simp only [hu, ↓reduceIte]; dsimp [c₁, f1]; ring
    · simp only [hu, ↓reduceIte]; dsimp [c₂, f2]; ring
  simp_rw [heq_inner]
  let S : Set unitInterval := {u : unitInterval | (u : ℝ) < bzVarSplitProb (p : ℝ) q}
  have hS : MeasurableSet S := measurableSet_lt measurable_subtype_coe measurable_const
  simp_rw [show ∀ u : unitInterval, (if (u : ℝ) < bzVarSplitProb (p : ℝ) q then c₁ else c₂) =
      S.indicator (fun _ ↦ c₁) u + Sᶜ.indicator (fun _ ↦ c₂) u from fun u ↦ by
    by_cases hu : u ∈ S <;> [have hm : (u : ℝ) < bzVarSplitProb (p : ℝ) q := hu;
      have hm : ¬ (u : ℝ) < bzVarSplitProb (p : ℝ) q := hu] <;> simp [S, hm, hu]]
  rw [integral_add ((integrable_const c₁).indicator hS) ((integrable_const c₂).indicator hS.compl),
    integral_indicator_const c₁ hS, integral_indicator_const c₂ hS.compl, smul_eq_mul, smul_eq_mul,
    measureReal_compl hS, probReal_univ,
    unitInterval_volume_real_lt (bzVarSplitProb_nonneg hp₀ hp₁ (fun i ↦ (hq_pos i).le) hq_sum)
      (bzVarSplitProb_le_one hp₀ hp₁ (fun i ↦ (hq_pos i).le) hq_sum)]
  have hdrift := bzLogOdds_expectedDrift_ge hn hp₀ hp₁ hq_pos hq_sum l
  have hceq : ∀ (j : Fin (n + 1)) (f : Bool → ℝ),
      (∀ z, f z = bzLogOdds (bzPosteriorUpdate (p : ℝ) q j (xor (decide (j.val ≤ l.val)) z)) l) →
      (1 - (p : ℝ)) * f false + (p : ℝ) * f true = bzLogOdds q l + ((1 - (p : ℝ)) *
        (bzLogOdds (bzPosteriorUpdate (p : ℝ) q j (decide (j.val ≤ l.val))) l - bzLogOdds q l) +
        (p : ℝ) * (bzLogOdds (bzPosteriorUpdate (p : ℝ) q j (!(decide (j.val ≤ l.val)))) l -
          bzLogOdds q l)) := fun j f hf ↦ by simp only [hf, Bool.xor_false, Bool.xor_true]; ring
  dsimp [c₁, c₂]; rw [hceq _ f1 (fun _ ↦ rfl), hceq _ f2 (fun _ ↦ rfl)]; linarith

private lemma bzVar_setIntegral_drift_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2) (l : Fin n) (k : ℕ)
    {G : Set ((ℕ → unitInterval) × (ℕ → Bool))} (hG : MeasurableSet[bzVarFiltration k] G) :
    let μ := unitSeedMeasure.prod (bscNoiseMeasure p)
    let X : ℕ → (ℕ → unitInterval) × (ℕ → Bool) → ℝ :=
      fun k q ↦ bzLogOdds (bzPosterior (p : ℝ) k (bzVarProdHistory (p : ℝ) l k q)) l
    let C := Real.log 2 - Real.binEntropy (p : ℝ)
    ∫ q in G, (X k q + C) ∂μ ≤ ∫ q in G, X (k + 1) q ∂μ := by
  intro μ X C
  rcases bzVarFiltration_le_comap k G hG with ⟨S, hS, rfl⟩
  let pref : (ℕ → unitInterval) × (ℕ → Bool) → (Fin k → unitInterval) × (Fin k → Bool) :=
    fun q ↦ (fun i : Fin k ↦ q.1 i, fun i : Fin k ↦ q.2 i)
  let Ck : (ℕ → unitInterval) × (ℕ → Bool) → unitInterval × Bool := fun q ↦ (q.1 k, q.2 k)
  have hpref_meas : Measurable pref :=
    (measurable_bzVarFiltration_prefix k).mono (bzVarFiltration.le k) le_rfl
  have hC_meas : Measurable Ck := ((measurable_pi_apply k).comp measurable_fst).prodMk
    ((measurable_pi_apply k).comp measurable_snd)
  have h_ind : IndepFun pref Ck μ := indepFun_prod_pair_var
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) (measurable_pi_apply k)
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) (measurable_pi_apply k)
    ((isIIDSample_eval_unitSeedMeasure.indepFun_prefix_shift k).comp measurable_id
      (measurable_pi_apply 0))
    (((isIIDSample_eval_bscNoiseMeasure p).indepFun_prefix_shift k).comp measurable_id
      (measurable_pi_apply 0))
  have hprod_meas : μ.map (fun q ↦ (pref q, Ck q)) = (μ.map pref).prod
      ((volume : Measure unitInterval).prod
        (ProbabilityTheory.bernoulliMeasure true false p)) := by
    rw [h_ind.map_prod_eq_prod_map_map hpref_meas.aemeasurable hC_meas.aemeasurable]
    dsimp only [μ]
    rw [show Ck = Prod.map (fun u : ℕ → unitInterval ↦ u k) (fun z : ℕ → Bool ↦ z k) from rfl,
      ← Measure.map_prod_map _ _ (measurable_pi_apply k) (measurable_pi_apply k),
      unitSeedMeasure_map_eval, bscNoiseMeasure_map_eval]
  let g₁ : (Fin k → unitInterval) × (Fin k → Bool) → ℝ := fun u_b ↦ S.indicator (fun _ ↦ 1) u_b *
    (bzLogOdds (bzPosterior (p : ℝ) k (bzVarPrefixHistory (p : ℝ) l k u_b)) l + C)
  let g₂ : ((Fin k → unitInterval) × (Fin k → Bool)) × (unitInterval × Bool) → ℝ := fun p_xz ↦
    S.indicator (fun _ ↦ 1) p_xz.1 * bzVarStepLogOdds (p : ℝ) l
      (bzPosterior (p : ℝ) k (bzVarPrefixHistory (p : ℝ) l k p_xz.1)) p_xz.2.1 p_xz.2.2
  rw [← integral_indicator (hpref_meas hS), ← integral_indicator (hpref_meas hS)]
  have hm_g1 : Measurable g₁ := (measurable_const.indicator hS).mul ((measurable_of_finite fun h ↦
    bzLogOdds (bzPosterior (p : ℝ) k h) l + C).comp (measurable_bzVarPrefixHistory (p : ℝ) l k))
  have hm_g2 : Measurable g₂ := ((measurable_const.indicator hS).comp measurable_fst).mul
    (measurable_comp_finite_var ((measurable_bzVarPrefixHistory (p : ℝ) l k).comp measurable_fst)
      fun h ↦ (measurable_bzVarStepLogOdds_pair (p : ℝ) l
        (bzPosterior (p : ℝ) k h)).comp measurable_snd)
  have hlhs : (∫ q, (pref ⁻¹' S).indicator (fun q ↦ X k q + C) q ∂μ) =
      ∫ u_b, g₁ u_b ∂(μ.map pref) := by
    rw [show (pref ⁻¹' S).indicator (fun q ↦ X k q + C) = fun q ↦ g₁ (pref q) by
        funext q; by_cases hq : pref q ∈ S <;> simp [g₁, hq, X, bzVarProdHistory, pref],
      ← integral_map hpref_meas.aemeasurable hm_g1.aestronglyMeasurable]
  have hrhs : (∫ q, (pref ⁻¹' S).indicator (X (k + 1)) q ∂μ) =
      ∫ p_xz, g₂ p_xz ∂((μ.map pref).prod ((volume : Measure unitInterval).prod
        (ProbabilityTheory.bernoulliMeasure true false p))) := by
    rw [show (pref ⁻¹' S).indicator (X (k + 1)) = fun q ↦ g₂ (pref q, Ck q) by
        funext q; by_cases hq : pref q ∈ S <;> simp [g₂, hq, X, bzVarProdHistory,
          bzVarPrefixHistory, bzPosterior_succ, Fin.init_snoc, Fin.snoc_last, bzVarStepLogOdds,
          pref, Ck, show Fin.init (fun i : Fin (k + 1) ↦ q.1 i) = fun i : Fin k ↦ q.1 i from rfl,
          show Fin.init (fun i : Fin (k + 1) ↦ q.2 i) = fun i : Fin k ↦ q.2 i from rfl],
      ← integral_map (hpref_meas.prodMk hC_meas).aemeasurable
        (by rw [hprod_meas]; exact hm_g2.aestronglyMeasurable), hprod_meas]
  have hg1_int : Integrable g₁ (μ.map pref) := by
    let f : (Fin k → Fin (n + 1) × Bool) → ℝ := fun h ↦ |bzLogOdds (bzPosterior (p : ℝ) k h) l + C|
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty f
    refine Integrable.of_mem_Icc (-M) M hm_g1.aemeasurable
      (Filter.Eventually.of_forall fun u_b ↦ ?_)
    have hle := Finset.le_sup' f (Finset.mem_univ (bzVarPrefixHistory (p : ℝ) l k u_b))
    by_cases hu : u_b ∈ S <;> [simpa [g₁, hu] using abs_le.mp hle;
      (simp only [g₁, hu, not_false_eq_true, indicator_of_notMem, zero_mul, Set.mem_Icc];
       have hM0 : 0 ≤ M := le_trans (abs_nonneg _) hle; constructor <;> linarith)]
  have hg2_int : Integrable g₂ ((μ.map pref).prod ((volume : Measure unitInterval).prod
      (ProbabilityTheory.bernoulliMeasure true false p))) := by
    let Mh := fun h : Fin k → Fin (n + 1) × Bool ↦
      Classical.choose (bzVarStepLogOdds_bounded (p : ℝ) l (bzPosterior (p : ℝ) k h))
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty Mh
    refine Integrable.of_mem_Icc (-M) M hm_g2.aemeasurable
      (Filter.Eventually.of_forall fun p_xz ↦ ?_)
    have hspec := Classical.choose_spec (bzVarStepLogOdds_bounded (p : ℝ) l
      (bzPosterior (p : ℝ) k (bzVarPrefixHistory (p : ℝ) l k p_xz.1))) p_xz.2.1 p_xz.2.2
    have hle := Finset.le_sup' Mh (Finset.mem_univ (bzVarPrefixHistory (p : ℝ) l k p_xz.1))
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hspec.trans hle)
    by_cases hp1 : p_xz.1 ∈ S
    · simpa [g₂, hp1] using abs_le.mp (hspec.trans hle)
    · simp only [g₂, hp1, not_false_eq_true, indicator_of_notMem, zero_mul, Set.mem_Icc]
      exact ⟨by linarith, hM0⟩
  rw [hlhs, hrhs, integral_prod _ hg2_int]
  refine integral_mono hg1_int hg2_int.integral_prod_left fun u_b ↦ ?_
  by_cases hu : u_b ∈ S
  · simp only [g₁, g₂, hu, indicator_of_mem, one_mul]
    exact bzVarStepLogOdds_integral_ge hn hp₀ hp₁
      (bzPosterior_pos hp₀ hp₁ k _) (bzPosterior_sum_eq_one hp₀ hp₁ k _) l
  · simp [g₁, g₂, hu]

private lemma bzVar_submartingale {n : ℕ} [NeZero n] (hn : 2 ≤ n) {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2) (l : Fin n) :
    let μ := unitSeedMeasure.prod (bscNoiseMeasure p)
    let X : ℕ → (ℕ → unitInterval) × (ℕ → Bool) → ℝ :=
      fun k q ↦ bzLogOdds (bzPosterior (p : ℝ) k (bzVarProdHistory (p : ℝ) l k q)) l
    let C := Real.log 2 - Real.binEntropy (p : ℝ)
    Submartingale (fun k q ↦ X k q - C * (k : ℝ)) bzVarFiltration μ := by
  intro μ X C
  have hX_ad : ∀ k, StronglyMeasurable[bzVarFiltration k] (X k) := fun k ↦
    ((measurable_of_finite (fun h : Fin k → Fin (n + 1) × Bool ↦
      bzLogOdds (bzPosterior (p : ℝ) k h) l)).comp
      ((measurable_bzVarPrefixHistory (p : ℝ) l k).comp
        (measurable_bzVarFiltration_prefix k))).stronglyMeasurable
  have hX_int : ∀ k, Integrable (X k) μ := fun k ↦ by
    let f : (Fin k → Fin (n + 1) × Bool) → ℝ := fun h ↦ bzLogOdds (bzPosterior (p : ℝ) k h) l
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun h ↦ |f h|)
    exact Integrable.of_mem_Icc (-M) M
      ((hX_ad k).measurable.mono (bzVarFiltration.le k) le_rfl).aemeasurable
      (Filter.Eventually.of_forall fun q ↦ abs_le.mp (Finset.le_sup' (fun h ↦ |f h|)
        (Finset.mem_univ _)))
  refine submartingale_sub_const_mul_of_step_drift hX_ad hX_int fun k ↦ ?_
  have hX_sm : StronglyMeasurable[bzVarFiltration k] (fun q ↦ X k q + C) :=
    (hX_ad k).add stronglyMeasurable_const
  have hXc_int : Integrable (fun q ↦ X k q + C) μ := (hX_int k).add (integrable_const C)
  suffices 0 ≤ᵐ[μ.trim (bzVarFiltration.le k)] μ[X (k + 1) | bzVarFiltration k] -
      (fun q ↦ X k q + C) by
    apply ae_le_of_ae_le_trim; filter_upwards [this] with q hq; rwa [← sub_nonneg]
  refine ae_nonneg_of_forall_setIntegral_nonneg
    ((integrable_condExp.sub hXc_int).trim (bzVarFiltration.le k)
      (stronglyMeasurable_condExp.sub hX_sm)) fun G hG _ ↦ ?_
  rw [← setIntegral_trim (bzVarFiltration.le k) (stronglyMeasurable_condExp.sub hX_sm) hG,
    integral_sub' integrable_condExp.integrableOn hXc_int.integrableOn, sub_nonneg,
    setIntegral_condExp (bzVarFiltration.le k) (hX_int (k + 1)) hG]
  exact bzVar_setIntegral_drift_le hn hp₀ hp₁ l k hG

private lemma vlbzDet_decisionAt_eq_none_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n) (p Pe : ℝ)
    (ω₀ : ℕ → unitInterval) (l : Fin n) (z : ℕ → Bool) (r : ℕ)
    (hprev : ∀ t < r, (vlbzDetNoisySearchCode n p Pe ω₀).decisionAt l z t = none) :
    (vlbzDetNoisySearchCode n p Pe ω₀).decisionAt l z r = none ↔
      ¬ ∃ i : Fin n, -Real.log Pe ≤
        bzLogOdds (bzPosterior p r ((vlbzDetNoisySearchCode n p Pe ω₀).history l z r)) i := by
  have hhead : (vlbzDetNoisySearchCode n p Pe ω₀).decisionAt l z r =
      ((vlbzDetNoisySearchCode n p Pe ω₀).step r
        ((vlbzDetNoisySearchCode n p Pe ω₀).history l z r)).elim some (fun _ ↦ none) := by
    cases r with
    | zero => rfl
    | succ r' => rw [vlbz_decisionAt_succ, hprev r' (Nat.lt_succ_self r')]
  rw [hhead]
  by_cases hcond : ∃ i : Fin n, -Real.log Pe ≤
      bzLogOdds (bzPosterior p r ((vlbzDetNoisySearchCode n p Pe ω₀).history l z r)) i
  · rw [vlbzDet_step_of_stop hn p Pe ω₀ hcond]; simp [hcond]
  · rw [vlbzDet_step_of_cont hn p Pe ω₀ hcond]; simp [hcond]

private lemma vlbzDet_stoppingTime_le_hittingTimeGe {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (p Pe : ℝ) (l : Fin n) (q : (ℕ → unitInterval) × (ℕ → Bool)) :
    let X : ℕ → (ℕ → unitInterval) × (ℕ → Bool) → ℝ :=
      fun k q' ↦ bzLogOdds (bzPosterior p k (bzVarProdHistory p l k q')) l
    (vlbzDetNoisySearchCode n p Pe q.1).stoppingTime l q.2 ≤
      MeasureTheory.hittingTimeGe X (-Real.log Pe) q := by
  intro X
  have hhist_eq : ∀ k : ℕ,
      (∀ r < k, (vlbzDetNoisySearchCode n p Pe q.1).decisionAt l q.2 r = none) →
      (vlbzDetNoisySearchCode n p Pe q.1).history l q.2 k = bzVarProdHistory p l k q := by
    intro k hnone; induction k with
    | zero => rfl
    | succ k ih =>
      have hprev := ih fun r hr ↦ hnone r (Nat.lt_succ_of_lt hr)
      have hcond_not := (vlbzDet_decisionAt_eq_none_iff hn p Pe q.1 l q.2 k
        fun r hr ↦ hnone r (Nat.lt_succ_of_lt hr)).mp (hnone k (Nat.lt_succ_self k))
      rw [DetNoisySearchCode.history_succ, vlbzDet_step_of_cont hn p Pe q.1 hcond_not, hprev]
      rfl
  cases hτ : MeasureTheory.hittingTimeGe X (-Real.log Pe) q with
  | top => exact le_top
  | coe k =>
    have hX_ge : -Real.log Pe ≤ X k q := by
      obtain ⟨r, hr, hXr⟩ := MeasureTheory.hittingTimeGe_le_coe_iff.mp (le_of_eq hτ)
      rcases lt_or_eq_of_le hr with hlt | rfl
      · exact absurd hXr (not_le_of_gt (MeasureTheory.lt_of_lt_hittingTimeGe
          (by rw [hτ]; exact ENat.natCast_lt_natCast.mpr hlt)))
      · exact hXr
    by_cases hex : ∃ r < k, ((vlbzDetNoisySearchCode n p Pe q.1).decisionAt l q.2 r).isSome = true
    · obtain ⟨r, hr, hsome⟩ := hex
      exact ((DetNoisySearchCode.stoppingTime_le_iff_decisionAt _ l q.2 r).mpr hsome).trans
        (ENat.natCast_le_natCast.mpr hr.le)
    · push Not at hex
      have hnone : ∀ r < k, (vlbzDetNoisySearchCode n p Pe q.1).decisionAt l q.2 r = none :=
        fun r hr ↦ Option.not_isSome_iff_eq_none.mp (by simpa using hex r hr)
      have hcond : ∃ i : Fin n, -Real.log Pe ≤
          bzLogOdds (bzPosterior p k ((vlbzDetNoisySearchCode n p Pe q.1).history l q.2 k)) i := by
        rw [hhist_eq k hnone]; exact ⟨l, hX_ge⟩
      have hsome_k : ((vlbzDetNoisySearchCode n p Pe q.1).decisionAt l q.2 k).isSome = true := by
        by_contra hnot
        exact ((vlbzDet_decisionAt_eq_none_iff hn p Pe q.1 l q.2 k hnone).mp
          (Option.not_isSome_iff_eq_none.mp (by simpa using hnot))) hcond
      exact (DetNoisySearchCode.stoppingTime_le_iff_decisionAt _ l q.2 k).mpr hsome_k

private lemma bzVar_hittingTimeGe_bounds {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2) (Pe : ℝ) (l : Fin n) :
    (vlbzNoisySearchCode n (p : ℝ) Pe).IsFiniteCondExpectedQueries p l ∧
      (∀ᵐ q ∂(unitSeedMeasure.prod (bscNoiseMeasure p)),
        (vlbzDetNoisySearchCode n (p : ℝ) Pe q.1).stoppingTime l q.2 < ⊤) ∧
      (0 < Pe → Pe < 1 →
        (vlbzNoisySearchCode n (p : ℝ) Pe).condExpectedQueries p l ≤
          (Real.log 2 - Real.binEntropy (p : ℝ))⁻¹ *
            (-Real.log Pe + Real.log ((1 - (p : ℝ)) / (p : ℝ)) + Real.log ((n : ℝ) - 1))) := by
  let μ := unitSeedMeasure.prod (bscNoiseMeasure p)
  let X : ℕ → (ℕ → unitInterval) × (ℕ → Bool) → ℝ :=
    fun k q ↦ bzLogOdds (bzPosterior (p : ℝ) k (bzVarProdHistory (p : ℝ) l k q)) l
  let C := Real.log 2 - Real.binEntropy (p : ℝ)
  let A := Real.log ((1 - (p : ℝ)) / (p : ℝ)); let B := -Real.log Pe
  have hC : 0 < C := sub_pos.mpr (Real.binEntropy_lt_log_two.mpr (by linarith))
  have hSub := bzVar_submartingale hn hp₀ hp₁ l
  have hA : ∀ k, ∀ᵐ q ∂μ, |X (k + 1) q - X k q| ≤ A := fun k ↦
    Filter.Eventually.of_forall fun q ↦ by
      dsimp only [X, bzVarProdHistory, bzVarPrefixHistory]
      rw [bzPosterior_succ, Fin.init_snoc, Fin.snoc_last]
      exact bzLogOdds_step_bound hn hp₀ hp₁ (bzPosterior_pos hp₀ hp₁ k _)
        (bzPosterior_sum_eq_one hp₀ hp₁ k _) _ _ l
  have htop := hSub.lintegral_hittingTimeGe_ne_top (B := B) hC hA
  have hmono : ∫⁻ q : (vlbzNoisySearchCode n (p : ℝ) Pe).Ω₀ × (ℕ → Bool),
        ((vlbzNoisySearchCode n (p : ℝ) Pe).stoppingTime q.1 l q.2 : ℝ≥0∞) ∂μ ≤
      ∫⁻ q, ((MeasureTheory.hittingTimeGe X B q : ℕ∞) : ℝ≥0∞) ∂μ :=
    lintegral_mono fun q ↦ by
      change ((vlbzDetNoisySearchCode n (p : ℝ) Pe q.1).stoppingTime l q.2 : ℝ≥0∞) ≤ _
      exact_mod_cast vlbzDet_stoppingTime_le_hittingTimeGe hn (p : ℝ) Pe l q
  refine ⟨ne_top_of_le_ne_top htop hmono, ?_, fun hPe₀ hPe₁ ↦ ?_⟩
  · filter_upwards [hSub.ae_lt_top_hittingTimeGe (B := B) hC hA] with q hq
    exact (vlbzDet_stoppingTime_le_hittingTimeGe hn (p : ℝ) Pe l q).trans_lt hq
  · have hX0 : ∀ q, X 0 q = -Real.log ((n : ℝ) - 1) := fun q ↦ by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      have hn1 : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
      simp only [X, bzVarProdHistory, bzVarPrefixHistory, bzPosterior_zero, bzLogOdds_def,
        bzUniformPrior_apply]
      rw [show (n : ℝ)⁻¹ / (1 - (n : ℝ)⁻¹) = ((n : ℝ) - 1)⁻¹ by field_simp [hn0, hn1], Real.log_inv]
    have hX0_le : ∀ᵐ q ∂μ, X 0 q ≤ B + A := Filter.Eventually.of_forall fun q ↦ by
      rw [hX0 q]
      linarith [Real.log_nonneg (by have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith :
          (1 : ℝ) ≤ (n : ℝ) - 1), neg_nonneg.mpr (Real.log_nonpos hPe₀.le hPe₁.le),
        Real.log_nonneg (by rw [one_le_div hp₀]; linarith : (1 : ℝ) ≤ (1 - (p : ℝ)) / (p : ℝ))]
    rw [show B + A + Real.log ((n : ℝ) - 1) = ∫ q, (B + A - X 0 q) ∂μ by
      simp_rw [hX0, sub_neg_eq_add, integral_const, probReal_univ, one_smul]]
    exact (ENNReal.toReal_mono htop hmono).trans
      (hSub.toReal_lintegral_hittingTimeGe_le hC hX0_le hA)

/-- Finiteness of conditional expected queries for `vlbzNoisySearchCode` (`2 ≤ n`,
`0 < p < 1 / 2`). -/
theorem vlbzNoisySearchCode_isFiniteCondExpectedQueries {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2) (Pe : ℝ) (l : Fin n) :
    (vlbzNoisySearchCode n (p : ℝ) Pe).IsFiniteCondExpectedQueries p l :=
  (bzVar_hittingTimeGe_bounds hn hp₀ hp₁ Pe l).1

/-- Finiteness of average expected queries for `vlbzNoisySearchCode` (`2 ≤ n`,
`0 < p < 1 / 2`). -/
theorem vlbzNoisySearchCode_isFiniteExpectedQueries {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2) (Pe : ℝ) :
    (vlbzNoisySearchCode n (p : ℝ) Pe).IsFiniteExpectedQueries p :=
  (NoisySearchCode.isFiniteExpectedQueries_iff _ p).mpr
    (vlbzNoisySearchCode_isFiniteCondExpectedQueries hn hp₀ hp₁ Pe)

/-- Conditional expected query-count upper bound for `vlbzNoisySearchCode` (`2 ≤ n`,
`0 < p < 1 / 2`, `0 < Pe < 1`). -/
theorem vlbzNoisySearchCode_condExpectedQueries_le {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2)
    {Pe : ℝ} (hPe₀ : 0 < Pe) (hPe₁ : Pe < 1) (l : Fin n) :
    (vlbzNoisySearchCode n (p : ℝ) Pe).condExpectedQueries p l ≤
      (Real.logb 2 (n : ℝ) - Real.logb 2 Pe + Real.logb 2 ((1 - (p : ℝ)) / (p : ℝ))) /
        (1 - Real.binEntropy (p : ℝ) / Real.log 2) := by
  have hC : 0 < Real.log 2 - Real.binEntropy (p : ℝ) :=
    sub_pos.mpr (Real.binEntropy_lt_log_two.mpr (by linarith))
  have hlog_n : Real.log ((n : ℝ) - 1) ≤ Real.log (n : ℝ) := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    exact Real.log_le_log (by linarith) (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc (vlbzNoisySearchCode n (p : ℝ) Pe).condExpectedQueries p l
    _ ≤ (Real.log 2 - Real.binEntropy (p : ℝ))⁻¹ *
          (-Real.log Pe + Real.log ((1 - (p : ℝ)) / (p : ℝ)) + Real.log ((n : ℝ) - 1)) :=
        (bzVar_hittingTimeGe_bounds hn hp₀ hp₁ Pe l).2.2 hPe₀ hPe₁
    _ ≤ (Real.log 2 - Real.binEntropy (p : ℝ))⁻¹ *
          (-Real.log Pe + Real.log ((1 - (p : ℝ)) / (p : ℝ)) + Real.log (n : ℝ)) := by gcongr
    _ = (Real.logb 2 (n : ℝ) - Real.logb 2 Pe + Real.logb 2 ((1 - (p : ℝ)) / (p : ℝ))) /
          (1 - Real.binEntropy (p : ℝ) / Real.log 2) := by
        simp only [Real.logb]; field_simp [hlog2_pos.ne', hC.ne']; ring

/-- Average expected query-count upper bound for `vlbzNoisySearchCode` under uniform prior. -/
theorem vlbzNoisySearchCode_expectedQueries_le {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2)
    {Pe : ℝ} (hPe₀ : 0 < Pe) (hPe₁ : Pe < 1) :
    (vlbzNoisySearchCode n (p : ℝ) Pe).expectedQueries p ≤
      (Real.logb 2 (n : ℝ) - Real.logb 2 Pe + Real.logb 2 ((1 - (p : ℝ)) / (p : ℝ))) /
        (1 - Real.binEntropy (p : ℝ) / Real.log 2) := by
  rw [NoisySearchCode.expectedQueries_eq_sum_condExpectedQueries _ p
    (vlbzNoisySearchCode_isFiniteExpectedQueries hn hp₀ hp₁ Pe)]
  calc (n : ℝ)⁻¹ * ∑ l : Fin n, (vlbzNoisySearchCode n (p : ℝ) Pe).condExpectedQueries p l
    _ ≤ (n : ℝ)⁻¹ * ∑ _l : Fin n,
          (Real.logb 2 (n : ℝ) - Real.logb 2 Pe + Real.logb 2 ((1 - (p : ℝ)) / (p : ℝ))) /
            (1 - Real.binEntropy (p : ℝ) / Real.log 2) := by
        gcongr; exact vlbzNoisySearchCode_condExpectedQueries_le hn hp₀ hp₁ hPe₀ hPe₁ _
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr (NeZero.ne n)), one_mul]

end ExpectedQueries

section ErrorProb

private noncomputable def bzLikelihood {n : ℕ} (p : ℝ) (k : ℕ)
    (h : Fin k → Fin (n + 1) × Bool) (l : Fin n) : ℝ :=
  (n : ℝ)⁻¹ * ∏ r : Fin k, if (h r).2 == decide ((h r).1.val ≤ l.val) then 1 - p else p

private lemma bzLikelihood_pos {n : ℕ} [NeZero n] {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (k : ℕ) (h : Fin k → Fin (n + 1) × Bool) (l : Fin n) : 0 < bzLikelihood p k h l := by
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))) (Finset.prod_pos fun r _ ↦ ?_)
  split_ifs <;> linarith

private lemma bzPosterior_eq_likelihood {n : ℕ} [NeZero n] {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1 / 2) :
    ∀ (k : ℕ) (h : Fin k → Fin (n + 1) × Bool) (l : Fin n),
      bzPosterior p k h l = bzLikelihood p k h l / ∑ l' : Fin n, bzLikelihood p k h l' := by
  intro k; induction k with
  | zero =>
    intro h l
    simp only [bzPosterior_zero, bzUniformPrior_apply, bzLikelihood, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr (NeZero.ne n)), div_one]
  | succ k ih =>
    intro h l
    let q := bzPosterior p k (Fin.init h)
    let j := (h (Fin.last k)).1; let y := (h (Fin.last k)).2
    have hq_pos := bzPosterior_pos hp₀ hp₁ k (Fin.init h)
    have hq_sum := bzPosterior_sum_eq_one hp₀ hp₁ k (Fin.init h)
    have hS_pos : 0 < ∑ l' : Fin n, bzLikelihood p k (Fin.init h) l' :=
      Finset.sum_pos (fun l' _ ↦ bzLikelihood_pos hp₀ (by linarith) k (Fin.init h) l')
        Finset.univ_nonempty
    have hS'_pos : 0 < ∑ l' : Fin n, bzLikelihood p (k + 1) h l' :=
      Finset.sum_pos (fun l' _ ↦ bzLikelihood_pos hp₀ (by linarith) (k + 1) h l')
        Finset.univ_nonempty
    have hfac_lik : ∀ l' : Fin n,
        (if y == decide (j.val ≤ l'.val) then 2 * (1 - p) else 2 * p) * q l' =
          2 * bzLikelihood p (k + 1) h l' / ∑ r : Fin n, bzLikelihood p k (Fin.init h) r := by
      intro l'
      rw [show q l' = bzLikelihood p k (Fin.init h) l' / ∑ r, bzLikelihood p k (Fin.init h) r from
          ih (Fin.init h) l', show bzLikelihood p (k + 1) h l' = bzLikelihood p k (Fin.init h) l' *
          (if y == decide (j.val ≤ l'.val) then 1 - p else p) by
        simp only [bzLikelihood, Fin.prod_univ_castSucc, Fin.init]
        exact (mul_assoc ((n : ℝ)⁻¹) _ _).symm]
      split_ifs <;> ring
    have hdenom_pos := bzPosteriorUpdate_denom_pos hp₀ hp₁.le (fun i ↦ (hq_pos i).le) hq_sum j y
    have h1 := bzPosteriorUpdate_sum_eq_one hp₀ hp₁.le (fun i ↦ (hq_pos i).le) hq_sum j y
    simp_rw [bzPosteriorUpdate_def, ← Finset.sum_div] at h1
    rw [div_eq_one_iff_eq hdenom_pos.ne'] at h1
    rw [bzPosterior_succ, bzPosteriorUpdate_def, hfac_lik l, ← h1,
      Finset.sum_congr rfl fun l' _ ↦ hfac_lik l', ← Finset.sum_div, ← Finset.mul_sum]
    field_simp [hS_pos.ne', hS'_pos.ne']

private def isBZVarStoppingLeaf (n : ℕ) [NeZero n] (p Pe : ℝ) (k : ℕ)
    (h : Fin k → Fin (n + 1) × Bool) : Prop :=
  (∀ (r : ℕ) (hr : r < k), ¬ ∃ i : Fin n, -Real.log Pe ≤
      bzLogOdds (bzPosterior p r (fun t : Fin r ↦ h ⟨t.1, t.2.trans hr⟩)) i) ∧
    (∃ i : Fin n, -Real.log Pe ≤ bzLogOdds (bzPosterior p k h) i)

private def bzVarLeafEvent (n : ℕ) [NeZero n] (p Pe : ℝ) (l : Fin n) (k : ℕ)
    (h : Fin k → Fin (n + 1) × Bool) : Set ((ℕ → unitInterval) × (ℕ → Bool)) :=
  {q | (vlbzDetNoisySearchCode n p Pe q.1).stoppingTime l q.2 = (k : ℕ∞) ∧
    (vlbzDetNoisySearchCode n p Pe q.1).history l q.2 k = h}

private lemma measurableSet_bzVarLeafEvent {n : ℕ} [NeZero n] (p Pe : ℝ) (l : Fin n)
    (k : ℕ) (h : Fin k → Fin (n + 1) × Bool) :
    MeasurableSet (bzVarLeafEvent n p Pe l k h) := by
  have hm_hist : ∀ m : ℕ, Measurable (fun q : (ℕ → unitInterval) × (ℕ → Bool) ↦
      (vlbzDetNoisySearchCode n p Pe q.1).history l q.2 m) := fun m ↦ by
    induction m with
    | zero => exact measurable_const
    | succ m ih =>
      let jOf : (Fin n ⊕ Fin (n + 1)) → Fin (n + 1) := Sum.elim (fun _ ↦ 0) id
      let F : (Fin m → Fin (n + 1) × Bool) → (ℕ → unitInterval) × (ℕ → Bool) →
          Fin (m + 1) → Fin (n + 1) × Bool := fun hm' q ↦
        let j := jOf ((vlbzDetNoisySearchCode n p Pe q.1).step m hm')
        Fin.snoc hm' (j, xor (decide (j.val ≤ l.val)) (q.2 m))
      rw [show (fun q : (ℕ → unitInterval) × (ℕ → Bool) ↦
          (vlbzDetNoisySearchCode n p Pe q.1).history l q.2 (m + 1)) =
          fun q ↦ F ((vlbzDetNoisySearchCode n p Pe q.1).history l q.2 m) q by
        funext q; rw [DetNoisySearchCode.history_succ]; dsimp only [F, jOf]
        cases (vlbzDetNoisySearchCode n p Pe q.1).step m
          ((vlbzDetNoisySearchCode n p Pe q.1).history l q.2 m) <;> rfl]
      refine measurable_comp_finite_var ih fun hm' ↦ ?_
      have hj : Measurable (fun q : (ℕ → unitInterval) × (ℕ → Bool) ↦
          jOf ((vlbzDetNoisySearchCode n p Pe q.1).step m hm')) :=
        (measurable_const.sumElim measurable_id).comp
          (((vlbzNoisySearchCode n p Pe).measurable_step m hm').comp measurable_fst)
      exact (measurable_of_finite (fun jy : Fin (n + 1) × Bool ↦
        (Fin.snoc hm' jy : Fin (m + 1) → Fin (n + 1) × Bool))).comp
        (hj.prodMk ((measurable_of_finite fun ab : Fin (n + 1) × Bool ↦
          xor (decide (ab.1.val ≤ l.val)) ab.2).comp
          (hj.prodMk ((measurable_pi_apply m).comp measurable_snd))))
  exact ((vlbzNoisySearchCode n p Pe).measurable_stoppingTime_pair l
    (measurableSet_singleton _)).inter (hm_hist k (measurableSet_singleton h))

private lemma bzVarLeafEvent_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n) (p Pe : ℝ) (l : Fin n)
    (k : ℕ) (h : Fin k → Fin (n + 1) × Bool) (q : (ℕ → unitInterval) × (ℕ → Bool)) :
    q ∈ bzVarLeafEvent n p Pe l k h ↔
      isBZVarStoppingLeaf n p Pe k h ∧
        (∀ r : Fin k, (if (q.1 r.1 : ℝ) < bzVarSplitProb p
              (bzPosterior p r.1 (fun t : Fin r.1 ↦ h ⟨t.1, t.2.trans r.2⟩))
            then (bzMedian (bzPosterior p r.1 (fun t : Fin r.1 ↦ h ⟨t.1, t.2.trans r.2⟩))).castSucc
            else (bzMedian (bzPosterior p r.1 (fun t : Fin r.1 ↦ h ⟨t.1, t.2.trans r.2⟩))).succ) =
          (h r).1) ∧
        (∀ r : Fin k, q.2 r.1 = xor (decide ((h r).1.val ≤ l.val)) (h r).2) := by
  constructor
  · rintro ⟨hst, rfl⟩
    rw [DetNoisySearchCode.stoppingTime_eq_iff] at hst
    have hnone : ∀ r < k, (vlbzDetNoisySearchCode n p Pe q.1).decisionAt l q.2 r = none :=
      fun r hr ↦ Option.not_isSome_iff_eq_none.mp (by simpa using hst.2 r hr)
    have hpref : ∀ (r m : ℕ) (hrm : r ≤ m),
        (fun t : Fin r ↦ (vlbzDetNoisySearchCode n p Pe q.1).history l q.2 m
          ⟨t.1, t.2.trans_le hrm⟩) = (vlbzDetNoisySearchCode n p Pe q.1).history l q.2 r := by
      intro r m hrm; induction m with
      | zero => obtain rfl : r = 0 := Nat.le_zero.mp hrm; funext t; exact Fin.elim0 t
      | succ m ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hrm) with hlt | rfl
        · have hrm' := Nat.lt_succ_iff.mp hlt; funext t
          rw [show (⟨t.1, t.2.trans_le hrm⟩ : Fin (m + 1)) =
              Fin.castSucc ⟨t.1, t.2.trans_le hrm'⟩ from rfl,
            DetNoisySearchCode.history_succ, Fin.snoc_castSucc]
          exact congrFun (ih hrm') t
        · rfl
    have hstep_none : ∀ (r : ℕ) (hr : r < k), ¬ ∃ i : Fin n, -Real.log Pe ≤
        bzLogOdds (bzPosterior p r (fun t : Fin r ↦
          (vlbzDetNoisySearchCode n p Pe q.1).history l q.2 k ⟨t.1, t.2.trans hr⟩)) i := by
      intro r hr; rw [hpref r k hr.le]
      exact (vlbzDet_decisionAt_eq_none_iff hn p Pe q.1 l q.2 r
        (fun t ht ↦ hnone t (ht.trans hr))).mp (hnone r hr)
    have hstep_some : ∃ i : Fin n, -Real.log Pe ≤
        bzLogOdds (bzPosterior p k ((vlbzDetNoisySearchCode n p Pe q.1).history l q.2 k)) i := by
      by_contra hno
      have := hst.1
      rw [(vlbzDet_decisionAt_eq_none_iff hn p Pe q.1 l q.2 k hnone).mpr hno] at this
      exact Bool.false_ne_true this
    refine ⟨⟨hstep_none, hstep_some⟩, fun r ↦ ?_, fun r ↦ ?_⟩
    · have hr_hist := congrFun (hpref (r.1 + 1) k r.2) (Fin.last r.1)
      have h_last : (⟨(Fin.last r.1).1, Nat.lt_of_lt_of_le (Fin.last r.1).2 r.2⟩ : Fin k) = r := by
        ext; simp
      have hno_r := hstep_none r.1 r.2; rw [hpref r.1 k r.2.le] at hno_r
      rw [h_last, DetNoisySearchCode.history_succ, Fin.snoc_last,
        vlbzDet_step_of_cont hn p Pe q.1 hno_r] at hr_hist
      simpa [hpref r.1 k r.2.le] using (congrArg Prod.fst hr_hist).symm
    · have hr_hist := congrFun (hpref (r.1 + 1) k r.2) (Fin.last r.1)
      have h_last : (⟨(Fin.last r.1).1, Nat.lt_of_lt_of_le (Fin.last r.1).2 r.2⟩ : Fin k) = r := by
        ext; simp
      rw [h_last, DetNoisySearchCode.history_succ, Fin.snoc_last] at hr_hist
      have h1 := congrArg Prod.fst hr_hist; have h2 := congrArg Prod.snd hr_hist
      dsimp only at h1 h2; rw [← h1] at h2; rw [h2]; simp
  · rintro ⟨⟨hstep_none, hstep_some⟩, hω, hz⟩
    have hind : ∀ (r : ℕ) (hr : r ≤ k),
        (∀ t < r, (vlbzDetNoisySearchCode n p Pe q.1).decisionAt l q.2 t = none) ∧
        (vlbzDetNoisySearchCode n p Pe q.1).history l q.2 r =
          fun t : Fin r ↦ h ⟨t.1, t.2.trans_le hr⟩ := by
      intro r hr; induction r with
      | zero => exact ⟨fun _ ht ↦ (Nat.not_lt_zero _ ht).elim, funext fun t ↦ Fin.elim0 t⟩
      | succ r ih =>
        obtain ⟨ih_none, ih_hist⟩ := ih (Nat.le_of_succ_le hr)
        have hno_r : ¬ ∃ i : Fin n, -Real.log Pe ≤ bzLogOdds (bzPosterior p r
            ((vlbzDetNoisySearchCode n p Pe q.1).history l q.2 r)) i := by
          rw [ih_hist]; exact hstep_none r hr
        have hdec_r := (vlbzDet_decisionAt_eq_none_iff hn p Pe q.1 l q.2 r ih_none).mpr hno_r
        have hstep_r : (vlbzDetNoisySearchCode n p Pe q.1).step r
            ((vlbzDetNoisySearchCode n p Pe q.1).history l q.2 r) = Sum.inr (h ⟨r, hr⟩).1 := by
          rw [vlbzDet_step_of_cont hn p Pe q.1 hno_r, ih_hist]; congr 1; exact hω ⟨r, hr⟩
        refine ⟨fun t ht ↦ (Nat.lt_succ_iff_lt_or_eq.mp ht).elim (ih_none t)
          (fun heq ↦ heq ▸ hdec_r), funext fun t ↦ Fin.lastCases ?_ (fun t' ↦ ?_) t⟩
        · rw [DetNoisySearchCode.history_succ, Fin.snoc_last, hstep_r, hz ⟨r, hr⟩]; simp
        · rw [DetNoisySearchCode.history_succ, Fin.snoc_castSucc, ih_hist]; rfl
    obtain ⟨hnone_k, hhist_k⟩ := hind k le_rfl
    have hsome_k : ((vlbzDetNoisySearchCode n p Pe q.1).decisionAt l q.2 k).isSome = true := by
      by_contra hnot
      have hne := (vlbzDet_decisionAt_eq_none_iff hn p Pe q.1 l q.2 k hnone_k).mp
        (Option.not_isSome_iff_eq_none.mp (by simpa using hnot))
      rw [hhist_k] at hne; exact hne hstep_some
    exact ⟨(DetNoisySearchCode.stoppingTime_eq_iff _ l q.2 k).mpr
      ⟨hsome_k, fun r hr ↦ by rw [hnone_k r hr]; rfl⟩, hhist_k⟩

private lemma bzVarLeafEvent_estimate {n : ℕ} [NeZero n] (hn : 2 ≤ n) (p Pe : ℝ) (l : Fin n)
    (k : ℕ) (h : Fin k → Fin (n + 1) × Bool) {q : (ℕ → unitInterval) × (ℕ → Bool)}
    (hq : q ∈ bzVarLeafEvent n p Pe l k h) :
    (vlbzNoisySearchCode n p Pe).estimate q.1 l q.2 = bzArgmax (bzPosterior p k h) := by
  have hleaf := (bzVarLeafEvent_iff hn p Pe l k h q).mp hq
  change (vlbzDetNoisySearchCode n p Pe q.1).estimate l q.2 = _
  rw [vlbz_estimate_eq, hq.1, ENat.toNat_natCast]
  have hst := (DetNoisySearchCode.stoppingTime_eq_iff _ l q.2 k).mp hq.1
  have hnone : ∀ r < k, (vlbzDetNoisySearchCode n p Pe q.1).decisionAt l q.2 r = none :=
    fun r hr ↦ Option.not_isSome_iff_eq_none.mp (by simpa using hst.2 r hr)
  cases k with
  | zero =>
    rw [vlbz_decisionAt_zero]
    have h0 : h = ![] := funext fun t ↦ Fin.elim0 t; subst h0
    rw [vlbzDet_step_of_stop hn p Pe q.1 hleaf.1.2]; rfl
  | succ k' =>
    rw [vlbz_decisionAt_succ, hnone k' (Nat.lt_succ_self k'), hq.2,
      vlbzDet_step_of_stop hn p Pe q.1 hleaf.1.2]; rfl

private lemma bzVarLeafEvent_measure_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2) (Pe : ℝ)
    (k : ℕ) (h : Fin k → Fin (n + 1) × Bool) :
    ∃ w : ℝ≥0∞, ∀ l' : Fin n,
      (unitSeedMeasure.prod (bscNoiseMeasure p)) (bzVarLeafEvent n (p : ℝ) Pe l' k h) =
        w * ENNReal.ofReal (bzPosterior (p : ℝ) k h l') := by
  let SeedLeaf : Set (ℕ → unitInterval) := {ω₀ | isBZVarStoppingLeaf n (p : ℝ) Pe k h ∧
    ∀ r : Fin k, (if (ω₀ r.1 : ℝ) < bzVarSplitProb (p : ℝ)
        (bzPosterior (p : ℝ) r.1 (fun t : Fin r.1 ↦ h ⟨t.1, t.2.trans r.2⟩))
      then (bzMedian (bzPosterior (p : ℝ) r.1 (fun t : Fin r.1 ↦ h ⟨t.1, t.2.trans r.2⟩))).castSucc
      else (bzMedian (bzPosterior (p : ℝ) r.1 (fun t : Fin r.1 ↦ h ⟨t.1, t.2.trans r.2⟩))).succ) =
      (h r).1}
  let NoiseLeaf : Fin n → Set (ℕ → Bool) := fun l' ↦
    {z | ∀ r : Fin k, z r.1 = xor (decide ((h r).1.val ≤ l'.val)) (h r).2}
  let S_sum := ∑ l' : Fin n, bzLikelihood (p : ℝ) k h l'
  have hS_pos : 0 < S_sum := Finset.sum_pos
    (fun l' _ ↦ bzLikelihood_pos hp₀ (by linarith) k h l') Finset.univ_nonempty
  refine ⟨unitSeedMeasure SeedLeaf * (n : ℝ≥0∞) * ENNReal.ofReal S_sum, fun l' ↦ ?_⟩
  have hev : bzVarLeafEvent n (p : ℝ) Pe l' k h = SeedLeaf ×ˢ NoiseLeaf l' := by
    ext ⟨ω₀, z⟩; rw [Set.mem_prod, bzVarLeafEvent_iff hn (p : ℝ) Pe l' k h (ω₀, z)]
    simp [SeedLeaf, NoiseLeaf, and_assoc]
  have hnoise_eq : bscNoiseMeasure p (NoiseLeaf l') =
      (n : ℝ≥0∞) * ENNReal.ofReal (bzLikelihood (p : ℝ) k h l') := by
    let A : ℕ → Set Bool := fun r ↦
      if hr : r < k then {xor (decide ((h ⟨r, hr⟩).1.val ≤ l'.val)) (h ⟨r, hr⟩).2} else Set.univ
    have hNL : NoiseLeaf l' = ⋂ r ∈ Finset.range k, (fun z : ℕ → Bool ↦ z r) ⁻¹' A r := by
      ext z; simp only [NoiseLeaf, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range,
        Set.mem_preimage]
      refine ⟨fun hz r hr ↦ ?_, fun hz r ↦ ?_⟩
      · simp only [A, hr, ↓reduceDIte, Set.mem_singleton_iff]; exact hz ⟨r, hr⟩
      · have h1 : z r.1 ∈ A r.1 := hz r.1 r.2
        simp only [A, r.2, ↓reduceDIte, Set.mem_singleton_iff] at h1; exact h1
    rw [hNL, (isIIDSample_eval_bscNoiseMeasure p).measure_biInter_preimage_eq_prod (Finset.range k)
      fun _ _ ↦ MeasurableSet.of_discrete]
    have hprod_fin : (∏ r ∈ Finset.range k, ProbabilityTheory.bernoulliMeasure true false p (A r)) =
        ∏ r : Fin k, ENNReal.ofReal
          (if (h r).2 == decide ((h r).1.val ≤ l'.val) then 1 - (p : ℝ) else (p : ℝ)) := by
      rw [← Fin.prod_univ_eq_prod_range]; refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [show A r.1 = {xor (decide ((h r).1.val ≤ l'.val)) (h r).2} by simp [A, r.2],
        ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def]
      cases decide ((h r).1.val ≤ l'.val) <;> cases (h r).2 <;> simp
    rw [hprod_fin, ← ENNReal.ofReal_prod_of_nonneg (fun r _ ↦ by split_ifs <;> linarith),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n), bzLikelihood,
      ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_mul]
  rw [hev, Measure.prod_prod, hnoise_eq, bzPosterior_eq_likelihood hp₀ hp₁ k h l',
    ENNReal.ofReal_div_of_pos hS_pos,
    mul_assoc (unitSeedMeasure SeedLeaf * (n : ℝ≥0∞)) (ENNReal.ofReal S_sum),
    ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hS_pos).ne' ENNReal.ofReal_ne_top]
  ring

private lemma bzVarLeaf_disjoint {n : ℕ} [NeZero n] (p Pe : ℝ) (l : Fin n) :
    Pairwise fun a b : (k : ℕ) × (Fin k → Fin (n + 1) × Bool) ↦
      Disjoint (bzVarLeafEvent n p Pe l a.1 a.2) (bzVarLeafEvent n p Pe l b.1 b.2) := by
  rintro ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ hne; rw [Set.disjoint_left]; intro q hq1 hq2
  have hk : k₁ = k₂ := ENat.natCast_inj.mp (hq1.1.symm.trans hq2.1)
  subst hk; exact hne (Sigma.ext rfl (heq_of_eq (hq1.2.symm.trans hq2.2)))

private lemma bzVarLeaf_sum_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2) (Pe : ℝ) (l : Fin n) :
    ∑' k : ℕ, ∑ h : Fin k → Fin (n + 1) × Bool,
      (unitSeedMeasure.prod (bscNoiseMeasure p)) (bzVarLeafEvent n (p : ℝ) Pe l k h) = 1 := by
  let μ := unitSeedMeasure.prod (bscNoiseMeasure p)
  let Sfin := {q : (ℕ → unitInterval) × (ℕ → Bool) |
    (vlbzDetNoisySearchCode n (p : ℝ) Pe q.1).stoppingTime l q.2 < ⊤}
  have hunion : (⋃ a : (k : ℕ) × (Fin k → Fin (n + 1) × Bool),
      bzVarLeafEvent n (p : ℝ) Pe l a.1 a.2) = Sfin := by
    ext q; simp only [Set.mem_iUnion, bzVarLeafEvent, Sfin, Set.mem_ofPred_eq, Sigma.exists]
    refine ⟨fun ⟨k, h, hst, _⟩ ↦ hst ▸ ENat.natCast_lt_top k, fun hlt ↦ ?_⟩
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
    exact ⟨k, (vlbzDetNoisySearchCode n (p : ℝ) Pe q.1).history l q.2 k, hk.symm, rfl⟩
  have hSfin_meas : MeasurableSet Sfin := by
    rw [show Sfin = ((fun q : (ℕ → unitInterval) × (ℕ → Bool) ↦
        (vlbzDetNoisySearchCode n (p : ℝ) Pe q.1).stoppingTime l q.2) ⁻¹' {⊤})ᶜ by
      ext q; simp [Sfin, lt_top_iff_ne_top]]
    exact ((vlbzNoisySearchCode n (p : ℝ) Pe).measurable_stoppingTime_pair l
      (measurableSet_singleton ⊤)).compl
  have hμ_fin : μ Sfin = 1 := by
    have hcomp : μ Sfinᶜ = 0 := ae_iff.mp (bzVar_hittingTimeGe_bounds hn hp₀ hp₁ Pe l).2.1
    have hsum := measure_add_measure_compl hSfin_meas (μ := μ)
    rwa [hcomp, add_zero, measure_univ] at hsum
  rw [← hμ_fin, ← hunion, measure_iUnion (bzVarLeaf_disjoint (p : ℝ) Pe l)
      (fun ⟨k, h⟩ ↦ measurableSet_bzVarLeafEvent (p : ℝ) Pe l k h), tsum_sigma']
  exact tsum_congr fun k ↦ (tsum_fintype _).symm

private lemma bzVarLeaf_condErrorProb {n : ℕ} [NeZero n] (hn : 2 ≤ n) {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2) (Pe : ℝ) (l : Fin n) :
    ENNReal.ofReal ((vlbzNoisySearchCode n (p : ℝ) Pe).condErrorProb p l) =
      ∑' k : ℕ, ∑ h : Fin k → Fin (n + 1) × Bool,
        if bzArgmax (bzPosterior (p : ℝ) k h) ≠ l then
          (unitSeedMeasure.prod (bscNoiseMeasure p))
            (bzVarLeafEvent n (p : ℝ) Pe l k h) else 0 := by
  let μ := unitSeedMeasure.prod (bscNoiseMeasure p)
  let E := {q : (ℕ → unitInterval) × (ℕ → Bool) |
    (vlbzNoisySearchCode n (p : ℝ) Pe).estimate q.1 l q.2 ≠ l}
  have hE_ae : (E : Set _) =ᵐ[μ] ⋃ a : (k : ℕ) × (Fin k → Fin (n + 1) × Bool),
        if bzArgmax (bzPosterior (p : ℝ) a.1 a.2) ≠ l then
          bzVarLeafEvent n (p : ℝ) Pe l a.1 a.2 else ∅ := by
    filter_upwards [(bzVar_hittingTimeGe_bounds hn hp₀ hp₁ Pe l).2.1] with q hlt
    simp only [Set.mem_iUnion, Sigma.exists, E, Set.mem_ofPred_eq]
    constructor
    · intro hne
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
      let hk_hist := (vlbzDetNoisySearchCode n (p : ℝ) Pe q.1).history l q.2 k
      have hq_mem : q ∈ bzVarLeafEvent n (p : ℝ) Pe l k hk_hist := ⟨hk.symm, rfl⟩
      have hne' : bzArgmax (bzPosterior (p : ℝ) k hk_hist) ≠ l := by
        rwa [← bzVarLeafEvent_estimate hn (p : ℝ) Pe l k hk_hist hq_mem]
      exact ⟨k, hk_hist, by rwa [ite_eq_left hne']⟩
    · rintro ⟨k, h, hmem⟩
      split_ifs at hmem with hne
      · rwa [bzVarLeafEvent_estimate hn (p : ℝ) Pe l k h hmem]
      · exact False.elim hmem
  have hdisj' : Pairwise fun a b : (k : ℕ) × (Fin k → Fin (n + 1) × Bool) ↦
      Disjoint (if bzArgmax (bzPosterior (p : ℝ) a.1 a.2) ≠ l then
          bzVarLeafEvent n (p : ℝ) Pe l a.1 a.2 else ∅)
        (if bzArgmax (bzPosterior (p : ℝ) b.1 b.2) ≠ l then
          bzVarLeafEvent n (p : ℝ) Pe l b.1 b.2 else ∅) := fun a b hab ↦ by
    by_cases ha : bzArgmax (bzPosterior (p : ℝ) a.1 a.2) ≠ l <;>
      by_cases hb : bzArgmax (bzPosterior (p : ℝ) b.1 b.2) ≠ l <;>
      simp [ha, hb, bzVarLeaf_disjoint (p : ℝ) Pe l hab]
  have hmeas' : ∀ a : (k : ℕ) × (Fin k → Fin (n + 1) × Bool),
      MeasurableSet (if bzArgmax (bzPosterior (p : ℝ) a.1 a.2) ≠ l then
        bzVarLeafEvent n (p : ℝ) Pe l a.1 a.2 else ∅) := fun a ↦ by
    split_ifs <;> [exact measurableSet_bzVarLeafEvent (p : ℝ) Pe l a.1 a.2;
      exact MeasurableSet.empty]
  change ENNReal.ofReal (μ.real E) = _
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), measure_congr hE_ae,
    measure_iUnion hdisj' hmeas', tsum_sigma']
  refine tsum_congr fun k ↦ ?_
  rw [tsum_fintype]; refine Finset.sum_congr rfl fun h _ ↦ ?_
  split_ifs <;> [rfl; exact measure_empty]

private lemma bzVarLeaf_error_sum_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2) {Pe : ℝ} (hPe₀ : 0 < Pe)
    (k : ℕ) (h : Fin k → Fin (n + 1) × Bool) :
    ∑ l : Fin n, (if bzArgmax (bzPosterior (p : ℝ) k h) ≠ l then
      (unitSeedMeasure.prod (bscNoiseMeasure p)) (bzVarLeafEvent n (p : ℝ) Pe l k h) else 0) ≤
    ENNReal.ofReal Pe * ∑ l : Fin n,
      (unitSeedMeasure.prod (bscNoiseMeasure p)) (bzVarLeafEvent n (p : ℝ) Pe l k h) := by
  obtain ⟨w, hw⟩ := bzVarLeafEvent_measure_eq hn hp₀ hp₁ Pe k h
  simp_rw [hw]
  by_cases hstop : ∃ i : Fin n, -Real.log Pe ≤ bzLogOdds (bzPosterior (p : ℝ) k h) i
  · obtain ⟨i, hi⟩ := hstop
    let qk := bzPosterior (p : ℝ) k h
    have hpos := bzPosterior_pos hp₀ hp₁ k h
    have hsum := bzPosterior_sum_eq_one hp₀ hp₁ k h
    have h1qi : 0 < 1 - qk i := sub_pos.mpr (lt_one_of_pos_of_sum_eq_one hn hpos hsum i)
    have hratio : 1 / Pe ≤ qk i / (1 - qk i) := by
      rwa [← Real.log_le_log_iff (one_div_pos.mpr hPe₀) (div_pos (hpos i) h1qi),
        one_div, Real.log_inv]
    have hmax_le : 1 - qk (bzArgmax qk) ≤ Pe :=
      (sub_le_sub_left (le_bzArgmax qk i) 1).trans (by
        rw [div_le_div_iff₀ hPe₀ h1qi, one_mul] at hratio; nlinarith [show qk i ≤ 1 by linarith])
    have hsum_ne : (∑ l : Fin n, if bzArgmax qk ≠ l then qk l else 0) =
        1 - qk (bzArgmax qk) := by
      have := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) qk
        (Finset.mem_univ (bzArgmax qk))
      rw [show ∑ l ∈ Finset.univ.erase (bzArgmax qk), qk l =
          ∑ l : Fin n, if bzArgmax qk ≠ l then qk l else 0 by
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext l; simp [ne_comm]] at this
      linarith [hsum]
    have hsum_enn : (∑ l : Fin n, if bzArgmax qk ≠ l then w * ENNReal.ofReal (qk l) else 0) =
        w * ENNReal.ofReal (1 - qk (bzArgmax qk)) := by
      rw [← hsum_ne, ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ by
        split_ifs <;> [exact (hpos l).le; exact le_rfl]), Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_; split_ifs <;> simp
    rw [hsum_enn, ← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ (hpos l).le), hsum,
      ENNReal.ofReal_one, mul_one, mul_comm (ENNReal.ofReal Pe) w]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hmax_le) bot_le
  · have hw0 : w = 0 := by
      by_contra hne
      have hempty : bzVarLeafEvent n (p : ℝ) Pe 0 k h = ∅ := by
        ext q; simp only [Set.mem_empty_iff_false, iff_false]; intro hq
        exact hstop ((bzVarLeafEvent_iff hn (p : ℝ) Pe 0 k h q).mp hq).1.2
      have h0 := hw 0
      rw [hempty, measure_empty, eq_comm, mul_eq_zero, ENNReal.ofReal_eq_zero] at h0
      exact h0.elim hne fun hle ↦ absurd (bzPosterior_pos hp₀ hp₁ k h 0) (not_lt.mpr hle)
    simp [hw0]

/-- Error probability guarantee for `vlbzNoisySearchCode`:
`avgErrorProb p ≤ Pe` for every `0 < p < 1 / 2` and `0 < Pe`. -/
theorem vlbzNoisySearchCode_avgErrorProb_le {n : ℕ} [NeZero n] {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2) {Pe : ℝ} (hPe₀ : 0 < Pe) :
    (vlbzNoisySearchCode n (p : ℝ) Pe).avgErrorProb p ≤ Pe := by
  have hn_pos := NeZero.pos n
  by_cases hn : n < 2
  · obtain rfl : n = 1 := by omega
    have hzero : (vlbzNoisySearchCode 1 (p : ℝ) Pe).avgErrorProb p = 0 := by
      rw [NoisySearchCode.avgErrorProb_eq_sum_condErrorProb]
      have hcond : ∀ l : Fin 1, (vlbzNoisySearchCode 1 (p : ℝ) Pe).condErrorProb p l = 0 :=
        fun l ↦ by
          change ((vlbzNoisySearchCode 1 (p : ℝ) Pe).μ₀.prod (bscNoiseMeasure p)).real
            {q | (vlbzNoisySearchCode 1 (p : ℝ) Pe).estimate q.1 l q.2 ≠ l} = 0
          simp [Subsingleton.elim ((vlbzNoisySearchCode 1 (p : ℝ) Pe).estimate _ l _) l]
      simp [hcond]
    rw [hzero]; exact hPe₀.le
  · have hn2 : 2 ≤ n := by omega
    let μ := unitSeedMeasure.prod (bscNoiseMeasure p)
    have hcond_nn : ∀ l : Fin n, 0 ≤ (vlbzNoisySearchCode n (p : ℝ) Pe).condErrorProb p l :=
      fun _ ↦ measureReal_nonneg
    have havg_enn : ENNReal.ofReal ((vlbzNoisySearchCode n (p : ℝ) Pe).avgErrorProb p) ≤
        ENNReal.ofReal Pe := by
      rw [NoisySearchCode.avgErrorProb_eq_sum_condErrorProb,
        ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg n)),
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (NeZero.pos n)), ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ hcond_nn l)]
      simp_rw [bzVarLeaf_condErrorProb hn2 hp₀ hp₁ Pe,
        ← tsum_fintype (L := .unconditional (Fin n))]
      calc (n : ℝ≥0∞)⁻¹ * ∑' l : Fin n, ∑' k : ℕ, ∑ h : Fin k → Fin (n + 1) × Bool,
            if bzArgmax (bzPosterior (p : ℝ) k h) ≠ l then
              μ (bzVarLeafEvent n (p : ℝ) Pe l k h) else 0
        _ = (n : ℝ≥0∞)⁻¹ * ∑' k : ℕ, ∑ h : Fin k → Fin (n + 1) × Bool, ∑ l : Fin n,
              if bzArgmax (bzPosterior (p : ℝ) k h) ≠ l then
                μ (bzVarLeafEvent n (p : ℝ) Pe l k h) else 0 := by
            congr 1; rw [tsum_comm]
            refine tsum_congr fun k ↦ ?_; rw [tsum_fintype, Finset.sum_comm]
        _ ≤ (n : ℝ≥0∞)⁻¹ * ∑' k : ℕ, ∑ h : Fin k → Fin (n + 1) × Bool, ENNReal.ofReal Pe *
              ∑ l : Fin n, μ (bzVarLeafEvent n (p : ℝ) Pe l k h) := by
            gcongr with k h; exact bzVarLeaf_error_sum_le hn2 hp₀ hp₁ hPe₀ k h
        _ = ENNReal.ofReal Pe * ((n : ℝ≥0∞)⁻¹ * ∑ l : Fin n, 1) := by
            simp_rw [← Finset.mul_sum, ENNReal.tsum_mul_left]
            rw [show (n : ℝ≥0∞)⁻¹ * (ENNReal.ofReal Pe * ∑' k : ℕ, ∑ h : Fin k → Fin (n + 1) × Bool,
                ∑ l : Fin n, μ (bzVarLeafEvent n (p : ℝ) Pe l k h)) =
              ENNReal.ofReal Pe * ((n : ℝ≥0∞)⁻¹ * ∑' k : ℕ, ∑ h : Fin k → Fin (n + 1) × Bool,
                ∑ l : Fin n, μ (bzVarLeafEvent n (p : ℝ) Pe l k h)) by ring]
            congr 2; rw [show ∑' k : ℕ, ∑ h : Fin k → Fin (n + 1) × Bool, ∑ l : Fin n,
                μ (bzVarLeafEvent n (p : ℝ) Pe l k h) =
              ∑' l : Fin n, ∑' k : ℕ, ∑ h : Fin k → Fin (n + 1) × Bool,
                μ (bzVarLeafEvent n (p : ℝ) Pe l k h) by
              rw [← tsum_comm]; refine tsum_congr fun k ↦ ?_; rw [tsum_fintype, Finset.sum_comm]]
            rw [tsum_fintype]
            exact Finset.sum_congr rfl fun l _ ↦ bzVarLeaf_sum_one hn2 hp₀ hp₁ Pe l
        _ = ENNReal.ofReal Pe := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n))
              (ENNReal.natCast_ne_top n), mul_one]
    exact (ENNReal.ofReal_le_ofReal_iff hPe₀.le).mp havg_enn

end ErrorProb

section Witness

/-- Concrete nontrivial witness for `vlbzNoisySearchCode` on `Fin 2` with crossover probability
`p = 1 / 8` and tolerated error `Pe = 1 / 4`: verifies nontriviality, finite expected queries,
the explicit information-theoretic expected-query bound, and `avgErrorProb p ≤ 1 / 4`. -/
theorem vlbzNoisySearchTwo_witness :
    let p : unitInterval := ⟨1 / 8, by norm_num⟩
    let S := vlbzNoisySearchCode 2 (1 / 8) (1 / 4)
    Nontrivial (Fin 2) ∧ S.IsFiniteExpectedQueries p ∧
      S.expectedQueries p ≤ (Real.logb 2 2 - Real.logb 2 (1 / 4) +
          Real.logb 2 ((1 - 1 / 8 : ℝ) / (1 / 8))) /
        (1 - Real.binEntropy (1 / 8) / Real.log 2) ∧
      S.avgErrorProb p ≤ 1 / 4 :=
  ⟨inferInstance, vlbzNoisySearchCode_isFiniteExpectedQueries (by norm_num) (by norm_num)
      (by norm_num) (1 / 4),
    vlbzNoisySearchCode_expectedQueries_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    vlbzNoisySearchCode_avgErrorProb_le (by norm_num) (by norm_num) (by norm_num)⟩

end Witness
end InformationTheory
