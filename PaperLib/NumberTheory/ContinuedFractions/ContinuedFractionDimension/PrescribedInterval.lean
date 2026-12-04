module

public import PaperLib.Algebra.ContinuedFractions.Cylinders
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.MeasureTheory.Geometric.CantorGap

/-!
# Prescribed-Interval Continued-Fraction Cantor Sets

Hausdorff dimension bounds for prescribed-interval continued-fraction Cantor sets
`prescribedDigitSet u v = {x ∈ (0, 1) | ∀ n ≥ 1, u n ≤ cfDigit x n ≤ v n}`, supporting
Fang--Ma--Song--Wu scaled-block and multiplicative-block dimension theorems in
`PaperLib.NumberTheory.ContinuedFractions.ContinuedFractionDimension.ScaledBlock`.

## Main declarations

- `PaperLib.GenContFract.prescribedDigitSet`, `PaperLib.GenContFract.prescribedDigitSet_def`,
  `PaperLib.GenContFract.mem_prescribedDigitSet_iff`.
- `PaperLib.GenContFract.prescribedBranchCount`, `PaperLib.GenContFract.prescribedBranchCount_def`,
  `PaperLib.GenContFract.prescribedPathDigits`, `PaperLib.GenContFract.prescribedPathDigits_def`,
  `PaperLib.GenContFract.prescribedPathDigits_zero`,
  `PaperLib.GenContFract.prescribedPathDigits_succ`,
  `PaperLib.GenContFract.prescribedCantorLeft`, `PaperLib.GenContFract.prescribedCantorRight`,
  `PaperLib.GenContFract.prescribedCantorLevelSet`, `PaperLib.GenContFract.prescribedCantorGap`.
- `PaperLib.GenContFract.le_dimH_prescribedDigitSet`,
  `PaperLib.GenContFract.dimH_prescribedDigitSet_le`,
  `PaperLib.GenContFract.dimH_prescribedDigitSet_eq_liminf`.
-/

public section

namespace PaperLib.GenContFract

open _root_.GenContFract
open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Private Helpers -/

section PrivateHelpers

private lemma prod_Icc_one_eq_prod_range (f : ℕ → ℝ) (n : ℕ) :
    (∏ k ∈ Finset.Icc 1 n, f k) = ∏ j ∈ Finset.range n, f (j + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [Nat.add_comm]

private lemma prod_Icc_one_eq_prod_range_nat (f : ℕ → ℕ) (n : ℕ) :
    (∏ k ∈ Finset.Icc 1 n, f k) = ∏ j ∈ Finset.range n, f (j + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [Nat.add_comm]

private lemma prod_Icc_one_succ (f : ℕ → ℝ) (n : ℕ) :
    (∏ k ∈ Finset.Icc 1 (n + 1), f k) = (∏ k ∈ Finset.Icc 1 n, f k) * f (n + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_succ_top (by omega),
    Finset.Ico_add_one_right_eq_Icc]

private lemma gaussBranch_mem_Icc_zero_half {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    gaussBranch (d : ℝ) t ∈ Icc (1 / ((d : ℝ) + 1 / 2)) (1 / (d : ℝ)) ∧
      gaussBranch (d : ℝ) t ∈ Icc (0 : ℝ) (1 / 2) := by
  have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden1 : 0 < (d : ℝ) := by linarith
  have hden2 : 0 < (d : ℝ) + t := by linarith
  rw [gaussBranch_eq_inv, ← one_div]
  have hlo : 1 / ((d : ℝ) + 1 / 2) ≤ 1 / ((d : ℝ) + t) :=
    one_div_le_one_div_of_le hden2 (by linarith)
  have hhi : 1 / ((d : ℝ) + t) ≤ 1 / (d : ℝ) :=
    one_div_le_one_div_of_le hden1 (by linarith)
  have hhalf : 1 / (d : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hd_real
  exact ⟨⟨hlo, hhi⟩, ⟨le_trans (by positivity) hlo, hhi.trans hhalf⟩⟩

private lemma prod_Icc_le_cfDenSeq (a : ℕ → ℕ) (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, a k ≤ cfDenSeq a n := by
  rw [prod_Icc_one_eq_prod_range_nat, cfDenSeq_def]
  exact prod_le_cfDen (R := ℕ) fun _ _ ↦ Nat.zero_le _

private lemma cfDenSeq_le_prod_Icc_add_one (a : ℕ → ℕ) (n : ℕ) :
    cfDenSeq a n ≤ ∏ k ∈ Finset.Icc 1 n, (a k + 1) := by
  rw [prod_Icc_one_eq_prod_range_nat (fun k ↦ a k + 1) n, cfDenSeq_def]
  exact cfDen_le_prod_add_one (R := ℕ) fun _ _ ↦ Nat.zero_le _

private lemma cfDenSeq_le_prod_Icc_bound {a v : ℕ → ℕ} {n : ℕ}
    (hav : ∀ j, 1 ≤ j → j ≤ n → a j ≤ v j) :
    cfDenSeq a n ≤ ∏ k ∈ Finset.Icc 1 n, (v k + 1) :=
  (cfDenSeq_le_prod_Icc_add_one a n).trans
    (Finset.prod_le_prod fun k hk ↦ Nat.succ_le_succ
      (hav k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2))

private lemma cfDenSeq_ge_prod_Icc_bound {a u : ℕ → ℕ} {n : ℕ}
    (hua : ∀ j, 1 ≤ j → j ≤ n → u j ≤ a j) :
    ∏ k ∈ Finset.Icc 1 n, u k ≤ cfDenSeq a n :=
  (Finset.prod_le_prod fun k hk ↦
    hua k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2).trans (prod_Icc_le_cfDenSeq a n)

end PrivateHelpers

/-! ### Prescribed-Interval Continued-Fraction Cantor Sets -/

section PrescribedBlock

/-- Prescribed-interval continued-fraction Cantor set
`{x ∈ (0, 1) | ∀ n ≥ 1, u n ≤ cfDigit x n ≤ v n}`. -/
def prescribedDigitSet (u v : ℕ → ℕ) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) 1 | ∀ n, 1 ≤ n → u n ≤ cfDigit x n ∧ cfDigit x n ≤ v n}

/-- Explicit unfolding identity for `PaperLib.GenContFract.prescribedDigitSet`. -/
theorem prescribedDigitSet_def (u v : ℕ → ℕ) :
    prescribedDigitSet u v =
      {x ∈ Ioo (0 : ℝ) 1 | ∀ n, 1 ≤ n → u n ≤ cfDigit x n ∧ cfDigit x n ≤ v n} := by
  rfl

@[grind =]
theorem mem_prescribedDigitSet_iff {u v : ℕ → ℕ} {x : ℝ} :
    x ∈ prescribedDigitSet u v ↔
      x ∈ Ioo (0 : ℝ) 1 ∧ ∀ n, 1 ≤ n → u n ≤ cfDigit x n ∧ cfDigit x n ≤ v n := by
  rfl

/-- Branching count `v n + 1 - u n` at stage `n` for `prescribedDigitSet u v`. -/
def prescribedBranchCount (u v : ℕ → ℕ) (n : ℕ) : ℕ :=
  v n + 1 - u n

/-- Explicit unfolding identity for `PaperLib.GenContFract.prescribedBranchCount`. -/
theorem prescribedBranchCount_def (u v : ℕ → ℕ) (n : ℕ) :
    prescribedBranchCount u v n = v n + 1 - u n := by
  rfl

/-- Digit sequence `0` at `0` and `u n + (ω (n - 1)).1` at `n ≥ 1` along a Cantor path `ω`. -/
def prescribedPathDigits (u v : ℕ → ℕ)
    (ω : ∀ k : ℕ, Fin (prescribedBranchCount u v (k + 1))) : ℕ → ℕ
  | 0 => 0
  | n + 1 => u (n + 1) + (ω n).1

/-- Explicit unfolding identity for `PaperLib.GenContFract.prescribedPathDigits`. -/
theorem prescribedPathDigits_def (u v : ℕ → ℕ)
    (ω : ∀ k : ℕ, Fin (prescribedBranchCount u v (k + 1))) :
    prescribedPathDigits u v ω =
      fun | 0 => 0 | n + 1 => u (n + 1) + (ω n).1 := by
  rfl

@[simp, grind =]
theorem prescribedPathDigits_zero (u v : ℕ → ℕ)
    (ω : ∀ k : ℕ, Fin (prescribedBranchCount u v (k + 1))) :
    prescribedPathDigits u v ω 0 = 0 := by
  rfl

@[simp, grind =]
theorem prescribedPathDigits_succ (u v : ℕ → ℕ)
    (ω : ∀ k : ℕ, Fin (prescribedBranchCount u v (k + 1))) (k : ℕ) :
    prescribedPathDigits u v ω (k + 1) = u (k + 1) + (ω k).1 := by
  rfl

private lemma prescribedBranchCount_pos {u v : ℕ → ℕ}
    (huv : ∀ n, 1 ≤ n → u n + 1 ≤ v n) (k : ℕ) :
    2 ≤ prescribedBranchCount u v (k + 1) := by
  have h := huv (k + 1) (by omega)
  rw [prescribedBranchCount_def]
  omega

private lemma prescribedPathDigits_bounds {u v : ℕ → ℕ}
    (huv : ∀ n, 1 ≤ n → u n + 1 ≤ v n)
    (ω : ∀ k : ℕ, Fin (prescribedBranchCount u v (k + 1))) {n : ℕ} (hn : 1 ≤ n) :
    u n ≤ prescribedPathDigits u v ω n ∧ prescribedPathDigits u v ω n ≤ v n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [prescribedPathDigits_succ]
  have hlt : (ω k).1 < prescribedBranchCount u v (k + 1) := (ω k).2
  have hbr : prescribedBranchCount u v (k + 1) = v (k + 1) + 1 - u (k + 1) := rfl
  have h := huv (k + 1) (by omega)
  omega

private lemma two_le_prescribedPathDigits {u v : ℕ → ℕ}
    (hu : ∀ n, 1 ≤ n → 2 ≤ u n)
    (ω : ∀ k : ℕ, Fin (prescribedBranchCount u v (k + 1))) {n : ℕ} (hn : 1 ≤ n) :
    2 ≤ prescribedPathDigits u v ω n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [prescribedPathDigits_succ]
  have := hu (k + 1) (by omega)
  omega

private lemma one_le_prescribedPathDigits {u v : ℕ → ℕ}
    (hu : ∀ n, 1 ≤ n → 2 ≤ u n)
    (ω : ∀ k : ℕ, Fin (prescribedBranchCount u v (k + 1))) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ prescribedPathDigits u v ω n :=
  le_trans (by norm_num) (two_le_prescribedPathDigits hu ω hn)

private lemma prescribedPathDigits_congr {u v : ℕ → ℕ} {k : ℕ}
    {ω ω' : ∀ j : ℕ, Fin (prescribedBranchCount u v (j + 1))}
    (hpre : ∀ j < k, ω j = ω' j) {n : ℕ} (hn : n ≤ k) :
    prescribedPathDigits u v ω n = prescribedPathDigits u v ω' n := by
  cases n with
  | zero => rfl
  | succ m => rw [prescribedPathDigits_succ, prescribedPathDigits_succ, hpre m (by omega)]

/-- Left endpoint of the level-`k` Cantor interval for `prescribedDigitSet u v` along path `ω`:
`0` at `k = 0`, and `min (φ_k(0)) (φ_k(1 / 2))` for `k ≥ 1`. -/
noncomputable def prescribedCantorLeft (u v : ℕ → ℕ) :
    ℕ → (∀ k : ℕ, Fin (prescribedBranchCount u v (k + 1))) → ℝ
  | 0, _ => 0
  | k + 1, ω =>
    if Even (k + 1) then cylinderParamEval (prescribedPathDigits u v ω) (k + 1) 0
    else cylinderParamEval (prescribedPathDigits u v ω) (k + 1) (1 / 2)

/-- Right endpoint of the level-`k` Cantor interval for `prescribedDigitSet u v` along path `ω`:
`1` at `k = 0`, and `max (φ_k(0)) (φ_k(1 / 2))` for `k ≥ 1`. -/
noncomputable def prescribedCantorRight (u v : ℕ → ℕ) :
    ℕ → (∀ k : ℕ, Fin (prescribedBranchCount u v (k + 1))) → ℝ
  | 0, _ => 1
  | k + 1, ω =>
    if Even (k + 1) then cylinderParamEval (prescribedPathDigits u v ω) (k + 1) (1 / 2)
    else cylinderParamEval (prescribedPathDigits u v ω) (k + 1) 0

/-- Level-`k` ambient set in the Cantor-gap construction for `prescribedDigitSet u v`. -/
def prescribedCantorLevelSet (u v : ℕ → ℕ) : ℕ → Set ℝ
  | 0 => Icc (0 : ℝ) 1
  | k + 1 =>
    {x ∈ Ioo (0 : ℝ) 1 | ∀ j, 1 ≤ j → j ≤ k + 1 → u j ≤ cfDigit x j ∧ cfDigit x j ≤ v j}

/-- Antitone sibling gap lower bound at level `k` (`ε_0 = 1`,
`ε_{k+1} = 1 / (8 * ((v (k + 1) + 1) * ∏ j ∈ Icc 1 k, (v j + 1)) ^ 2)`). -/
noncomputable def prescribedCantorGap (v : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    1 / (8 * (((v (k + 1) : ℝ) + 1) * ∏ j ∈ Finset.Icc 1 k, ((v j : ℝ) + 1)) ^ 2)

private lemma prescribedCantorGap_pos (v : ℕ → ℕ) (k : ℕ) :
    0 < prescribedCantorGap v k := by
  cases k with
  | zero => exact zero_lt_one
  | succ k =>
    dsimp only [prescribedCantorGap]
    have _hprod : 0 < ∏ j ∈ Finset.Icc 1 k, ((v j : ℝ) + 1) :=
      Finset.prod_pos fun j _ ↦ by positivity
    positivity

private lemma prescribedCantorGap_anti (v : ℕ → ℕ) (k : ℕ) :
    prescribedCantorGap v (k + 2) ≤ prescribedCantorGap v (k + 1) := by
  dsimp only [prescribedCantorGap]
  have _hprod : 0 < ∏ j ∈ Finset.Icc 1 k, ((v j : ℝ) + 1) :=
    Finset.prod_pos fun j _ ↦ by positivity
  have hprod1 : ∏ j ∈ Finset.Icc 1 (k + 1), ((v j : ℝ) + 1) =
      (∏ j ∈ Finset.Icc 1 k, ((v j : ℝ) + 1)) * ((v (k + 1) : ℝ) + 1) :=
    prod_Icc_one_succ (fun j ↦ (v j : ℝ) + 1) k
  have hv2 : (1 : ℝ) ≤ (v (k + 2) : ℝ) + 1 :=
    by linarith [Nat.cast_nonneg (α := ℝ) (v (k + 2))]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [hprod1]
  have hbase : ((v (k + 1) : ℝ) + 1) * (∏ j ∈ Finset.Icc 1 k, ((v j : ℝ) + 1)) ≤
      ((v (k + 2) : ℝ) + 1) *
        ((∏ j ∈ Finset.Icc 1 k, ((v j : ℝ) + 1)) * ((v (k + 1) : ℝ) + 1)) := by
    calc ((v (k + 1) : ℝ) + 1) * (∏ j ∈ Finset.Icc 1 k, ((v j : ℝ) + 1))
        = 1 * ((∏ j ∈ Finset.Icc 1 k, ((v j : ℝ) + 1)) * ((v (k + 1) : ℝ) + 1)) := by ring
      _ ≤ ((v (k + 2) : ℝ) + 1) * ((∏ j ∈ Finset.Icc 1 k, ((v j : ℝ) + 1)) *
            ((v (k + 1) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hv2 (by positivity)
  nlinarith

private lemma prescribedCantorLeft_eq_image_endpoints {u v : ℕ → ℕ}
    (hu : ∀ n, 1 ≤ n → 2 ≤ u n) (k : ℕ)
    (ω : ∀ j : ℕ, Fin (prescribedBranchCount u v (j + 1))) :
    Icc (prescribedCantorLeft u v (k + 1) ω) (prescribedCantorRight u v (k + 1) ω) =
      cylinderParamEval (prescribedPathDigits u v ω) (k + 1) '' Icc (0 : ℝ) (1 / 2) := by
  have ha : ∀ j, 1 ≤ j → j ≤ k + 1 → 1 ≤ prescribedPathDigits u v ω j :=
    fun j hj _ ↦ one_le_prescribedPathDigits hu ω hj
  ext x
  rcases Nat.even_or_odd (k + 1) with he | ho
  · have hm := strictMonoOn_cylinderParamEval_of_even ha he
    simp only [prescribedCantorLeft, prescribedCantorRight, he, ↓reduceIte, mem_Icc, mem_image]
    constructor
    · intro hx
      have hsub : x ∈ closedCylinder (prescribedPathDigits u v ω) (k + 1) := by
        rw [closedCylinder_def, cylinderLeft_def, cylinderRight_def, ite_eq_left he,
          ite_eq_left he]
        exact ⟨hx.1, hx.2.trans (hm.monotoneOn (by norm_num) (by norm_num) (by norm_num))⟩
      rw [closedCylinder_eq_image ha] at hsub
      obtain ⟨t, ⟨ht0, _⟩, rfl⟩ := hsub
      refine ⟨t, ⟨ht0, ?_⟩, rfl⟩
      by_contra hgt
      have hlt := hm (by norm_num) ht0 (not_le.mp hgt)
      linarith [hx.2]
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨hm.monotoneOn (by norm_num) ht0 ht0, hm.monotoneOn ht0 (by norm_num) ht1⟩
  · have hm := strictAntiOn_cylinderParamEval_of_odd ha ho
    have hnot : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr ho
    simp only [prescribedCantorLeft, prescribedCantorRight, hnot, ↓reduceIte, mem_Icc, mem_image]
    constructor
    · intro hx
      have hsub : x ∈ closedCylinder (prescribedPathDigits u v ω) (k + 1) := by
        rw [closedCylinder_def, cylinderLeft_def, cylinderRight_def, ite_eq_right hnot,
          ite_eq_right hnot]
        exact ⟨(hm.antitoneOn (by norm_num) (by norm_num) (by norm_num)).trans hx.1, hx.2⟩
      rw [closedCylinder_eq_image ha] at hsub
      obtain ⟨t, ⟨ht0, _⟩, rfl⟩ := hsub
      refine ⟨t, ⟨ht0, ?_⟩, rfl⟩
      by_contra hgt
      have hlt := hm (by norm_num) ht0 (not_le.mp hgt)
      linarith [hx.1]
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨hm.antitoneOn ht0 (by norm_num) ht1, hm.antitoneOn (by norm_num) ht0 ht0⟩

private lemma prescribedCantor_le {u v : ℕ → ℕ} (hu : ∀ n, 1 ≤ n → 2 ≤ u n) (k : ℕ)
    (ω : ∀ j : ℕ, Fin (prescribedBranchCount u v (j + 1))) :
    prescribedCantorLeft u v k ω ≤ prescribedCantorRight u v k ω := by
  cases k with
  | zero => norm_num [prescribedCantorLeft, prescribedCantorRight]
  | succ k =>
    have hmem : cylinderParamEval (prescribedPathDigits u v ω) (k + 1) 0 ∈
        Icc (prescribedCantorLeft u v (k + 1) ω) (prescribedCantorRight u v (k + 1) ω) := by
      rw [prescribedCantorLeft_eq_image_endpoints hu]
      exact ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩
    exact hmem.1.trans hmem.2

private lemma prescribedCantor_Icc_succ_subset {u v : ℕ → ℕ}
    (hu : ∀ n, 1 ≤ n → 2 ≤ u n) (k : ℕ)
    (ω : ∀ j : ℕ, Fin (prescribedBranchCount u v (j + 1))) :
    Icc (prescribedCantorLeft u v (k + 1) ω) (prescribedCantorRight u v (k + 1) ω) ⊆
      Icc (prescribedCantorLeft u v k ω) (prescribedCantorRight u v k ω) := by
  cases k with
  | zero =>
    rw [prescribedCantorLeft_eq_image_endpoints hu]
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [cylinderParamEval_one]
    have hmem := gaussBranch_mem_Icc_zero_half (two_le_prescribedPathDigits hu ω le_rfl) ht0 ht1
    dsimp only [prescribedCantorLeft, prescribedCantorRight]
    exact ⟨hmem.2.1, hmem.2.2.trans (by norm_num)⟩
  | succ k =>
    rw [prescribedCantorLeft_eq_image_endpoints hu (k + 1),
      prescribedCantorLeft_eq_image_endpoints hu k]
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hd : 2 ≤ prescribedPathDigits u v ω (k + 2) := two_le_prescribedPathDigits hu ω (by omega)
    have hden : 0 < (prescribedPathDigits u v ω (k + 2) : ℝ) + t := by
      have : (2 : ℝ) ≤ prescribedPathDigits u v ω (k + 2) := by exact_mod_cast hd
      linarith
    have hgb := gaussBranch_mem_Icc_zero_half hd ht0 ht1
    exact ⟨gaussBranch (prescribedPathDigits u v ω (k + 2) : ℝ) t, hgb.2,
      (cylinderParamEval_succ _ (k + 1) hden).symm⟩

private lemma prescribedCantorLeft_mono {u v : ℕ → ℕ} (hu : ∀ n, 1 ≤ n → 2 ≤ u n) (k : ℕ)
    (ω : ∀ j : ℕ, Fin (prescribedBranchCount u v (j + 1))) :
    prescribedCantorLeft u v k ω ≤ prescribedCantorLeft u v (k + 1) ω :=
  (prescribedCantor_Icc_succ_subset hu k ω ⟨le_rfl, prescribedCantor_le hu (k + 1) ω⟩).1

private lemma prescribedCantorRight_anti {u v : ℕ → ℕ} (hu : ∀ n, 1 ≤ n → 2 ≤ u n) (k : ℕ)
    (ω : ∀ j : ℕ, Fin (prescribedBranchCount u v (j + 1))) :
    prescribedCantorRight u v (k + 1) ω ≤ prescribedCantorRight u v k ω :=
  (prescribedCantor_Icc_succ_subset hu k ω ⟨prescribedCantor_le hu (k + 1) ω, le_rfl⟩).2

private lemma prescribedCantorLeft_congr (u v : ℕ → ℕ) (k : ℕ)
    {ω ω' : ∀ j : ℕ, Fin (prescribedBranchCount u v (j + 1))}
    (hpre : ∀ j < k, ω j = ω' j) :
    prescribedCantorLeft u v k ω = prescribedCantorLeft u v k ω' := by
  cases k with
  | zero => rfl
  | succ k =>
    dsimp only [prescribedCantorLeft]
    split_ifs <;> exact cylinderParamEval_congr
      (fun j _ hj ↦ prescribedPathDigits_congr hpre hj) _

private lemma prescribedCantorRight_congr (u v : ℕ → ℕ) (k : ℕ)
    {ω ω' : ∀ j : ℕ, Fin (prescribedBranchCount u v (j + 1))}
    (hpre : ∀ j < k, ω j = ω' j) :
    prescribedCantorRight u v k ω = prescribedCantorRight u v k ω' := by
  cases k with
  | zero => rfl
  | succ k =>
    dsimp only [prescribedCantorRight]
    split_ifs <;> exact cylinderParamEval_congr
      (fun j _ hj ↦ prescribedPathDigits_congr hpre hj) _

private lemma prescribedCantor_Icc_subset_levelSet {u v : ℕ → ℕ}
    (hu : ∀ n, 1 ≤ n → 2 ≤ u n) (huv : ∀ n, 1 ≤ n → u n + 1 ≤ v n) (k : ℕ)
    (ω : ∀ j : ℕ, Fin (prescribedBranchCount u v (j + 1))) :
    Icc (prescribedCantorLeft u v k ω) (prescribedCantorRight u v k ω) ⊆
      prescribedCantorLevelSet u v k := by
  cases k with
  | zero =>
    simp [prescribedCantorLeft, prescribedCantorRight, prescribedCantorLevelSet]
  | succ k =>
    rw [prescribedCantorLeft_eq_image_endpoints hu k ω]
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have ha : ∀ j, 1 ≤ j → j ≤ k + 1 → 1 ≤ prescribedPathDigits u v ω j :=
      fun j hj _ ↦ one_le_prescribedPathDigits hu ω hj
    have hmem_open : cylinderParamEval (prescribedPathDigits u v ω) (k + 1) t ∈
        Ioo (0 : ℝ) 1 := by
      rcases eq_or_lt_of_le ht0 with rfl | ht0_pos
      · have h2 : ∀ j, 1 ≤ j → j ≤ k + 1 → 2 ≤ prescribedPathDigits u v ω j :=
          fun j hj _ ↦ two_le_prescribedPathDigits hu ω hj
        have ha1 : (2 : ℝ) ≤ prescribedPathDigits u v ω 1 := by
          exact_mod_cast h2 1 le_rfl (by omega)
        rcases k with _ | m
        · rw [cylinderParamEval_one, gaussBranch_eq_inv, add_zero]
          exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩
        · have hcl : cylinderParamEval (prescribedPathDigits u v ω) (m + 2) 0 ∈
              closedCylinder (prescribedPathDigits u v ω) (m + 2) := by
            rw [closedCylinder_eq_image ha]
            exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
          exact closedCylinder_subset_Ioo_zero_one_of_two_le (by omega) ha hcl
      · have hopen : cylinderParamEval (prescribedPathDigits u v ω) (k + 1) t ∈
            openCylinder (prescribedPathDigits u v ω) (k + 1) := by
          rw [openCylinder_eq_image ha]
          exact ⟨t, ⟨ht0_pos, by linarith⟩, rfl⟩
        exact openCylinder_subset_Ioo_zero_one ha hopen
    have hdig := (cfDigit_eq_of_cylinderParamEval ha ht0 (by linarith)
      (Or.inr (Or.inr (two_le_prescribedPathDigits hu ω (by omega))))).2
    refine ⟨hmem_open, fun j hj1 hjk ↦ ?_⟩
    rw [hdig j hj1 hjk]
    exact prescribedPathDigits_bounds huv ω hj1

private lemma prescribedCantor_sibling_sep_aux {u v : ℕ → ℕ}
    (hu : ∀ n, 1 ≤ n → 2 ≤ u n) (huv : ∀ n, 1 ≤ n → u n + 1 ≤ v n) (k : ℕ)
    {ω ω' : ∀ j : ℕ, Fin (prescribedBranchCount u v (j + 1))}
    (hpre : ∀ j < k, ω j = ω' j) (hlt : (ω k).1 < (ω' k).1)
    {x : ℝ} (hx : x ∈ Icc (prescribedCantorLeft u v (k + 1) ω)
      (prescribedCantorRight u v (k + 1) ω))
    {y : ℝ} (hy : y ∈ Icc (prescribedCantorLeft u v (k + 1) ω')
      (prescribedCantorRight u v (k + 1) ω')) :
    prescribedCantorGap v (k + 1) ≤ |x - y| := by
  rw [prescribedCantorLeft_eq_image_endpoints hu k ω] at hx
  rw [prescribedCantorLeft_eq_image_endpoints hu k ω'] at hy
  obtain ⟨tx, ⟨htx0, htx1⟩, rfl⟩ := hx
  obtain ⟨ty, ⟨hty0, hty1⟩, rfl⟩ := hy
  let a := prescribedPathDigits u v ω
  let a' := prescribedPathDigits u v ω'
  have ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j := fun j hj _ ↦ one_le_prescribedPathDigits hu ω hj
  have hcongr : ∀ j, 1 ≤ j → j ≤ k → a' j = a j :=
    fun j _ hjk ↦ (prescribedPathDigits_congr hpre hjk).symm
  let d₁ : ℕ := a (k + 1)
  let d₂ : ℕ := a' (k + 1)
  have hd_lt : d₁ + 1 ≤ d₂ := by
    change u (k + 1) + (ω k).1 + 1 ≤ u (k + 1) + (ω' k).1
    omega
  have hd₁_ge : (2 : ℝ) ≤ d₁ := by exact_mod_cast two_le_prescribedPathDigits hu ω (by omega)
  have hd₂_ge : (2 : ℝ) ≤ d₂ := by exact_mod_cast two_le_prescribedPathDigits hu ω' (by omega)
  have hd₂_le_v : (d₂ : ℝ) ≤ v (k + 1) := by
    exact_mod_cast (prescribedPathDigits_bounds huv ω' (by omega)).2
  let sx : ℝ := gaussBranch (d₁ : ℝ) tx
  let sy : ℝ := gaussBranch (d₂ : ℝ) ty
  have hx_eq : cylinderParamEval a (k + 1) tx = cylinderParamEval a k sx :=
    cylinderParamEval_succ a k (by linarith)
  have hy_eq : cylinderParamEval a' (k + 1) ty = cylinderParamEval a k sy := by
    rw [cylinderParamEval_succ a' k (by linarith)]
    exact cylinderParamEval_congr hcongr _
  have hsx_pos : 0 ≤ sx := (gaussBranch_mem_Icc_zero_half
    (two_le_prescribedPathDigits hu ω (by omega)) htx0 htx1).2.1
  have hsy_pos : 0 ≤ sy := (gaussBranch_mem_Icc_zero_half
    (two_le_prescribedPathDigits hu ω' (by omega)) hty0 hty1).2.1
  have hsx_ge : 1 / ((d₁ : ℝ) + 1 / 2) ≤ sx :=
    (gaussBranch_mem_Icc_zero_half (two_le_prescribedPathDigits hu ω (by omega)) htx0 htx1).1.1
  have hsy_le : sy ≤ 1 / (d₂ : ℝ) :=
    (gaussBranch_mem_Icc_zero_half (two_le_prescribedPathDigits hu ω' (by omega)) hty0 hty1).1.2
  have hsep_s : 1 / (2 * ((v (k + 1) : ℝ) + 1) ^ 2) ≤ sx - sy := by
    have hd₁_half_le : (d₁ : ℝ) + 1 / 2 ≤ (v (k + 1) : ℝ) + 1 := by
      have : (d₁ : ℝ) + 1 ≤ d₂ := by exact_mod_cast hd_lt
      linarith
    have hd₂_le : (d₂ : ℝ) ≤ (v (k + 1) : ℝ) + 1 := by linarith
    have hgap : 1 / ((d₁ : ℝ) + 1 / 2) - 1 / (d₂ : ℝ) ≤ sx - sy := by linarith
    have hnum : (1 : ℝ) / 2 ≤ (d₂ : ℝ) - ((d₁ : ℝ) + 1 / 2) := by
      have : (d₁ : ℝ) + 1 ≤ d₂ := by exact_mod_cast hd_lt
      linarith
    have hden_pos : 0 < ((d₁ : ℝ) + 1 / 2) * (d₂ : ℝ) := by positivity
    have hden_le : ((d₁ : ℝ) + 1 / 2) * (d₂ : ℝ) ≤ ((v (k + 1) : ℝ) + 1) ^ 2 := by
      nlinarith [hd₁_half_le, hd₂_le]
    have h1 : (1 / 2 : ℝ) * (1 / ((v (k + 1) : ℝ) + 1) ^ 2) ≤
        ((d₂ : ℝ) - ((d₁ : ℝ) + 1 / 2)) * (1 / (((d₁ : ℝ) + 1 / 2) * (d₂ : ℝ))) :=
      mul_le_mul hnum (one_div_le_one_div_of_le hden_pos hden_le) (by positivity) (by linarith)
    have hlhs : 1 / (2 * ((v (k + 1) : ℝ) + 1) ^ 2) =
        (1 / 2 : ℝ) * (1 / ((v (k + 1) : ℝ) + 1) ^ 2) := by
      have hv1 : ((v (k + 1) : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      field_simp [hv1]
    have hrhs : ((d₂ : ℝ) - ((d₁ : ℝ) + 1 / 2)) * (1 / (((d₁ : ℝ) + 1 / 2) * (d₂ : ℝ))) =
        1 / ((d₁ : ℝ) + 1 / 2) - 1 / (d₂ : ℝ) := by
      field_simp [(by linarith : (d₁ : ℝ) + 1 / 2 ≠ 0), (by linarith : (d₂ : ℝ) ≠ 0)]
    linarith [hgap]
  have hsub := cylinderParamEval_sub ha hsy_pos hsx_pos
  rw [hx_eq, hy_eq, hsub, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hden_sx : 0 < (cfDenSeq a k : ℝ) + sx * (cfDenPrev a k : ℝ) :=
    cylinderParamEval_den_pos ha hsx_pos
  have hden_sy : 0 < (cfDenSeq a k : ℝ) + sy * (cfDenPrev a k : ℝ) :=
    cylinderParamEval_den_pos ha hsy_pos
  have hq_le : (cfDenSeq a k : ℝ) ≤ ∏ j ∈ Finset.Icc 1 k, ((v j : ℝ) + 1) := by
    have hnat : cfDenSeq a k ≤ ∏ j ∈ Finset.Icc 1 k, (v j + 1) :=
      cfDenSeq_le_prod_Icc_bound fun j hj1 _ ↦ (prescribedPathDigits_bounds huv ω hj1).2
    simpa only [Nat.cast_prod, Nat.cast_add, Nat.cast_one] using
      (Nat.cast_le (α := ℝ)).mpr hnat
  have hqp_le : (cfDenPrev a k : ℝ) ≤ cfDenSeq a k := by
    exact_mod_cast cfDenPrev_le_cfDenSeq ha
  have hsx_le_half : sx ≤ 1 / 2 :=
    (gaussBranch_mem_Icc_zero_half (two_le_prescribedPathDigits hu ω (by omega)) htx0 htx1).2.2
  have hsy_le_half : sy ≤ 1 / 2 :=
    (gaussBranch_mem_Icc_zero_half (two_le_prescribedPathDigits hu ω' (by omega)) hty0 hty1).2.2
  have hden1_le : (cfDenSeq a k : ℝ) + sx * (cfDenPrev a k : ℝ) ≤
      2 * ∏ j ∈ Finset.Icc 1 k, ((v j : ℝ) + 1) := by
    have h1 : sx * (cfDenPrev a k : ℝ) ≤ cfDenSeq a k := by nlinarith
    linarith
  have hden2_le : (cfDenSeq a k : ℝ) + sy * (cfDenPrev a k : ℝ) ≤
      2 * ∏ j ∈ Finset.Icc 1 k, ((v j : ℝ) + 1) := by
    have h1 : sy * (cfDenPrev a k : ℝ) ≤ cfDenSeq a k := by nlinarith
    linarith
  have hden_prod_pos : 0 < ((cfDenSeq a k : ℝ) + sx * (cfDenPrev a k : ℝ)) *
      ((cfDenSeq a k : ℝ) + sy * (cfDenPrev a k : ℝ)) := mul_pos hden_sx hden_sy
  have hden_prod_le : ((cfDenSeq a k : ℝ) + sx * (cfDenPrev a k : ℝ)) *
      ((cfDenSeq a k : ℝ) + sy * (cfDenPrev a k : ℝ)) ≤
      4 * (∏ j ∈ Finset.Icc 1 k, ((v j : ℝ) + 1)) ^ 2 := by
    nlinarith
  have hsx_sub_pos : 0 < sx - sy := lt_of_lt_of_le (by positivity) hsep_s
  rw [abs_of_pos hsx_sub_pos, abs_of_pos hden_prod_pos]
  dsimp only [prescribedCantorGap]
  have _hprod_pos : 0 < ∏ j ∈ Finset.Icc 1 k, ((v j : ℝ) + 1) :=
    Finset.prod_pos fun j _ ↦ by positivity
  have hmul : (1 / (2 * ((v (k + 1) : ℝ) + 1) ^ 2)) *
      (1 / (4 * (∏ j ∈ Finset.Icc 1 k, ((v j : ℝ) + 1)) ^ 2)) ≤
      (sx - sy) * (1 / (((cfDenSeq a k : ℝ) + sx * (cfDenPrev a k : ℝ)) *
        ((cfDenSeq a k : ℝ) + sy * (cfDenPrev a k : ℝ)))) :=
    mul_le_mul hsep_s (one_div_le_one_div_of_le hden_prod_pos hden_prod_le)
      (by positivity) hsx_sub_pos.le
  have hlhs_eq : 1 / (8 * (((v (k + 1) : ℝ) + 1) * ∏ j ∈ Finset.Icc 1 k, ((v j : ℝ) + 1)) ^ 2) =
      (1 / (2 * ((v (k + 1) : ℝ) + 1) ^ 2)) *
        (1 / (4 * (∏ j ∈ Finset.Icc 1 k, ((v j : ℝ) + 1)) ^ 2)) := by
    field_simp; ring
  rw [hlhs_eq, div_eq_mul_one_div (sx - sy)]
  exact hmul

private lemma prescribedCantor_sibling_sep {u v : ℕ → ℕ}
    (hu : ∀ n, 1 ≤ n → 2 ≤ u n) (huv : ∀ n, 1 ≤ n → u n + 1 ≤ v n) (k : ℕ)
    (ω ω' : ∀ j : ℕ, Fin (prescribedBranchCount u v (j + 1)))
    (hpre : ∀ j < k, ω j = ω' j) (hne : ω k ≠ ω' k)
    {x : ℝ} (hx : x ∈ Icc (prescribedCantorLeft u v (k + 1) ω)
      (prescribedCantorRight u v (k + 1) ω))
    {y : ℝ} (hy : y ∈ Icc (prescribedCantorLeft u v (k + 1) ω')
      (prescribedCantorRight u v (k + 1) ω')) :
    prescribedCantorGap v (k + 1) ≤ |x - y| := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact prescribedCantor_sibling_sep_aux hu huv k hpre hlt hx hy
  · rw [abs_sub_comm]
    exact prescribedCantor_sibling_sep_aux hu huv k (fun j hj ↦ (hpre j hj).symm) hgt hy hx

private lemma iInter_prescribedCantorLevelSet_subset (u v : ℕ → ℕ) :
    (⋂ k : ℕ, prescribedCantorLevelSet u v k) ⊆ prescribedDigitSet u v := by
  intro x hx
  rw [mem_iInter] at hx
  have hx1 := hx 1
  simp only [prescribedCantorLevelSet] at hx1
  refine mem_prescribedDigitSet_iff.mpr ⟨hx1.1, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (hx (k + 1)).2 (k + 1) (by omega) le_rfl

/-- Cantor-gap Hausdorff dimension lower bound for `prescribedDigitSet u v` in `ℝ≥0∞` form. -/
theorem le_dimH_prescribedDigitSet {u v : ℕ → ℕ}
    (hu : ∀ n, 1 ≤ n → 2 ≤ u n) (huv : ∀ n, 1 ≤ n → u n + 1 ≤ v n) :
    ENNReal.ofReal (Filter.liminf (fun n : ℕ ↦
      Real.log (∏ k ∈ Finset.Icc 1 n, ((v k + 1 - u k : ℕ) : ℝ)) /
        (-Real.log (((v (n + 1) + 1 - u (n + 1) : ℕ) : ℝ) /
          (8 * (((v (n + 1) : ℝ) + 1) * ∏ k ∈ Finset.Icc 1 n, ((v k : ℝ) + 1)) ^ 2)))) atTop) ≤
      dimH (prescribedDigitSet u v) := by
  have hcantor := MeasureTheory.liminf_le_dimH_iInter_of_cantor_tree_gaps_succ
    (m := prescribedBranchCount u v) (a := prescribedCantorLeft u v)
    (b := prescribedCantorRight u v) (ε := prescribedCantorGap v)
    (E := prescribedCantorLevelSet u v)
    (prescribedBranchCount_pos huv)
    (prescribedCantor_le hu)
    (prescribedCantorLeft_mono hu)
    (prescribedCantorRight_anti hu)
    (prescribedCantorLeft_congr u v)
    (prescribedCantorRight_congr u v)
    (fun k ↦ prescribedCantorGap_pos v (k + 1))
    (fun k ↦ prescribedCantorGap_anti v k)
    (fun k ω ω' hpre hne _ hx _ hy ↦
      prescribedCantor_sibling_sep hu huv k ω ω' hpre hne hx hy)
    (prescribedCantor_Icc_subset_levelSet hu huv)
  have hmono : dimH (⋂ k : ℕ, prescribedCantorLevelSet u v k) ≤ dimH (prescribedDigitSet u v) :=
    dimH_mono (iInter_prescribedCantorLevelSet_subset u v)
  refine le_trans ?_ (hcantor.trans hmono)
  have hfun : (fun n : ℕ ↦
      Real.log (∏ k ∈ Finset.Icc 1 n, ((v k + 1 - u k : ℕ) : ℝ)) /
        (-Real.log (((v (n + 1) + 1 - u (n + 1) : ℕ) : ℝ) /
          (8 * (((v (n + 1) : ℝ) + 1) * ∏ k ∈ Finset.Icc 1 n, ((v k : ℝ) + 1)) ^ 2)))) =
      fun k : ℕ ↦
        Real.log (∏ j ∈ Finset.range k, (prescribedBranchCount u v (j + 1) : ℝ)) /
          (-Real.log ((prescribedBranchCount u v (k + 1) : ℝ) *
            prescribedCantorGap v (k + 1))) := by
    ext n
    rw [prod_Icc_one_eq_prod_range (fun k ↦ ((v k + 1 - u k : ℕ) : ℝ)) n]
    simp only [prescribedBranchCount_def, prescribedCantorGap, mul_one_div]
  rw [hfun]

private noncomputable def prescribedCoverDigits (u v : ℕ → ℕ) {n : ℕ}
    (w : ∀ k : Fin n, {d : ℕ // u (k.1 + 1) ≤ d ∧ d ≤ v (k.1 + 1)}) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if hj : j < n then (w ⟨j, hj⟩).1 else 1

private noncomputable def prescribedSubcylinder (u v : ℕ → ℕ) (n : ℕ)
    (w : ∀ k : Fin n, {d : ℕ // u (k.1 + 1) ≤ d ∧ d ≤ v (k.1 + 1)}) : Set ℝ :=
  cylinderParamEval (prescribedCoverDigits u v w) n ''
    Icc (1 / ((v (n + 1) : ℝ) + 1)) (1 / (u (n + 1) : ℝ))

private lemma one_le_prescribedCoverDigits {u v : ℕ → ℕ}
    (hu : ∀ n, 1 ≤ n → 2 ≤ u n) {n : ℕ}
    (w : ∀ k : Fin n, {d : ℕ // u (k.1 + 1) ≤ d ∧ d ≤ v (k.1 + 1)})
    {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ prescribedCoverDigits u v w j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  dsimp only [prescribedCoverDigits]
  split_ifs with hm
  · exact le_trans (by omega : 1 ≤ 2) ((hu (m + 1) (Nat.succ_pos m)).trans (w ⟨m, hm⟩).2.1)
  · exact le_rfl

private lemma prescribedDigitSet_subset_iUnion_subcylinder {u v : ℕ → ℕ}
    (hu : ∀ n, 1 ≤ n → 2 ≤ u n) (n : ℕ) :
    prescribedDigitSet u v ⊆
      ⋃ w : ∀ k : Fin n, {d : ℕ // u (k.1 + 1) ≤ d ∧ d ≤ v (k.1 + 1)},
        prescribedSubcylinder u v n w := by
  intro x hx
  rw [mem_prescribedDigitSet_iff] at hx
  let w : ∀ k : Fin n, {d : ℕ // u (k.1 + 1) ≤ d ∧ d ≤ v (k.1 + 1)} :=
    fun k ↦ ⟨cfDigit x (k.1 + 1), hx.2 (k.1 + 1) (by omega)⟩
  refine mem_iUnion.mpr ⟨w, ?_⟩
  let a := prescribedCoverDigits u v w
  have ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j :=
    fun j hj _ ↦ one_le_prescribedCoverDigits hu w hj
  have h1 : ∀ j, 1 ≤ j → 1 ≤ cfDigit x j := fun j hj ↦
    le_trans (by have := hu j hj; omega) (hx.2 j hj).1
  have hx01 : x ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hx.1
  have hxt : x = cylinderParamEval a n (gaussMap^[n] x) := by
    rw [cylinderParamEval_eq_foldr ha (iterate_gaussMap_mem_Ico hx01 n).1]
    have hmap : (List.range n).map (fun i ↦ (a (i + 1) : ℝ)) =
        (List.range n).map (fun i ↦ (cfDigit x (i + 1) : ℝ)) :=
      List.map_congr_left fun i hi ↦ by
        have hi' : i < n := List.mem_range.mp hi
        simp [a, w, prescribedCoverDigits, hi']
    rw [hmap, ← eq_foldr_gaussBranch_cfDigit hx01 n]
  refine ⟨gaussMap^[n] x, ?_, hxt.symm⟩
  have htail_pos : 0 < gaussMap^[n] x := (one_le_cfDigit_succ_iff hx01 n).mp (h1 (n + 1) (by omega))
  have hdig_eq : (cfDigit x (n + 1) : ℝ) = ⌊(gaussMap^[n] x)⁻¹⌋ := by
    rw [← Int.cast_natCast, cfDigit_succ_cast_int hx01 n, gaussDigit_eq_floor_inv]
  have hu_le_fl : (u (n + 1) : ℝ) ≤ (cfDigit x (n + 1) : ℝ) := by
    exact_mod_cast (hx.2 (n + 1) (by omega)).1
  have hinv_ge : (u (n + 1) : ℝ) ≤ (gaussMap^[n] x)⁻¹ :=
    hu_le_fl.trans (hdig_eq ▸ Int.floor_le ((gaussMap^[n] x)⁻¹))
  have hinv_lt : (gaussMap^[n] x)⁻¹ < (v (n + 1) : ℝ) + 1 := by
    have h1lt := Int.lt_floor_add_one (gaussMap^[n] x)⁻¹
    rw [← hdig_eq] at h1lt
    have hfl_le_v : (cfDigit x (n + 1) : ℝ) ≤ v (n + 1) := by
      exact_mod_cast (hx.2 (n + 1) (by omega)).2
    linarith
  have hu_pos : (0 : ℝ) < u (n + 1) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num) (hu (n + 1) (by omega))
  exact ⟨by rw [one_div]; exact ((inv_lt_comm₀ htail_pos (by positivity)).mp hinv_lt).le,
    by rw [one_div]; exact (le_inv_comm₀ hu_pos htail_pos).mp hinv_ge⟩

private lemma ediam_prescribedSubcylinder_le {u v : ℕ → ℕ}
    (hu : ∀ n, 1 ≤ n → 2 ≤ u n) (n : ℕ)
    (w : ∀ k : Fin n, {d : ℕ // u (k.1 + 1) ≤ d ∧ d ≤ v (k.1 + 1)}) :
    Metric.ediam (prescribedSubcylinder u v n w) ≤
      ENNReal.ofReal (1 / ((u (n + 1) : ℝ) *
        (∏ k ∈ Finset.Icc 1 n, (u k : ℝ)) ^ 2)) := by
  let a := prescribedCoverDigits u v w
  have ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j :=
    fun j hj _ ↦ one_le_prescribedCoverDigits hu w hj
  have hu_pos : (0 : ℝ) < u (n + 1) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num) (hu (n + 1) (by omega))
  have hq_ge : ∏ k ∈ Finset.Icc 1 n, (u k : ℝ) ≤ cfDenSeq a n := by
    have hnat : ∏ k ∈ Finset.Icc 1 n, u k ≤ cfDenSeq a n := by
      refine cfDenSeq_ge_prod_Icc_bound fun j hj1 _ ↦ ?_
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      simp only [a, prescribedCoverDigits, show m < n by omega, ↓reduceDIte]
      exact (w ⟨m, by omega⟩).2.1
    simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr hnat
  have hprod_pos : 0 < ∏ k ∈ Finset.Icc 1 n, (u k : ℝ) :=
    Finset.prod_pos fun k hk ↦ by
      exact_mod_cast lt_of_lt_of_le (by norm_num) (hu k (Finset.mem_Icc.mp hk).1)
  refine Metric.ediam_le fun x hx y hy ↦ ?_
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  have hs0 : 0 ≤ s := le_trans (by positivity) hs.1
  have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
  have hsub := cylinderParamEval_sub ha hs0 ht0
  have hq_pos : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hqp_nonneg : (0 : ℝ) ≤ cfDenPrev a n := Nat.cast_nonneg _
  have hden_s : (cfDenSeq a n : ℝ) ≤ (cfDenSeq a n : ℝ) + s * (cfDenPrev a n : ℝ) :=
    le_add_of_nonneg_right (mul_nonneg hs0 hqp_nonneg)
  have hden_t : (cfDenSeq a n : ℝ) ≤ (cfDenSeq a n : ℝ) + t * (cfDenPrev a n : ℝ) :=
    le_add_of_nonneg_right (mul_nonneg ht0 hqp_nonneg)
  have hden_prod : (cfDenSeq a n : ℝ) ^ 2 ≤
      ((cfDenSeq a n : ℝ) + t * (cfDenPrev a n : ℝ)) *
        ((cfDenSeq a n : ℝ) + s * (cfDenPrev a n : ℝ)) := by
    have _hs_pos : 0 < (cfDenSeq a n : ℝ) + s * (cfDenPrev a n : ℝ) := by linarith [hq_pos]
    nlinarith
  have hts_abs : |t - s| ≤ 1 / (u (n + 1) : ℝ) := by
    rw [abs_le]
    have hs2 : s ≤ 1 / (u (n + 1) : ℝ) := hs.2
    have ht2 : t ≤ 1 / (u (n + 1) : ℝ) := ht.2
    exact ⟨by linarith [hs0, ht0], by linarith [hs0, ht0]⟩
  have hdist : dist (cylinderParamEval a n s) (cylinderParamEval a n t) ≤
      1 / ((u (n + 1) : ℝ) * (∏ k ∈ Finset.Icc 1 n, (u k : ℝ)) ^ 2) := by
    rw [Real.dist_eq, abs_sub_comm, hsub, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_pos (mul_pos (cylinderParamEval_den_pos ha ht0)
        (cylinderParamEval_den_pos ha hs0))]
    calc |t - s| / (((cfDenSeq a n : ℝ) + t * (cfDenPrev a n : ℝ)) *
            ((cfDenSeq a n : ℝ) + s * (cfDenPrev a n : ℝ)))
        ≤ (1 / (u (n + 1) : ℝ)) / (∏ k ∈ Finset.Icc 1 n, (u k : ℝ)) ^ 2 :=
          div_le_div₀ (by positivity) hts_abs (sq_pos_of_pos hprod_pos)
            (le_trans (pow_le_pow_left₀ hprod_pos.le hq_ge 2) hden_prod)
      _ = 1 / ((u (n + 1) : ℝ) * (∏ k ∈ Finset.Icc 1 n, (u k : ℝ)) ^ 2) := by ring
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal hdist

private lemma finite_prescribedCoverIndex (u v : ℕ → ℕ) (n : ℕ) :
    Finite (∀ k : Fin n, {d : ℕ // u (k.1 + 1) ≤ d ∧ d ≤ v (k.1 + 1)}) := by
  have : ∀ k : Fin n, Finite {d : ℕ // u (k.1 + 1) ≤ d ∧ d ≤ v (k.1 + 1)} := fun k ↦
    Finite.of_injective
      (fun d : {d : ℕ // u (k.1 + 1) ≤ d ∧ d ≤ v (k.1 + 1)} ↦ (⟨d.1, Finset.mem_Icc.mpr d.2⟩ :
        ↥(Finset.Icc (u (k.1 + 1)) (v (k.1 + 1)))))
      fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
  exact Pi.finite

private lemma card_prescribedCoverIndex (u v : ℕ → ℕ) (n : ℕ) :
    Nat.card (∀ k : Fin n, {d : ℕ // u (k.1 + 1) ≤ d ∧ d ≤ v (k.1 + 1)}) =
      ∏ k ∈ Finset.Icc 1 n, (v k + 1 - u k) := by
  have heq : ∀ k : Fin n,
      Nat.card {d : ℕ // u (k.1 + 1) ≤ d ∧ d ≤ v (k.1 + 1)} =
        v (k.1 + 1) + 1 - u (k.1 + 1) := fun k ↦ by
    have hbi : {d : ℕ // u (k.1 + 1) ≤ d ∧ d ≤ v (k.1 + 1)} ≃
        Finset.Icc (u (k.1 + 1)) (v (k.1 + 1)) :=
      ⟨fun d ↦ ⟨d.1, Finset.mem_Icc.mpr d.2⟩,
       fun d ↦ ⟨d.1, Finset.mem_Icc.mp d.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr hbi, Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Icc]
  rw [Nat.card_pi, Finset.prod_congr rfl fun k _ ↦ heq k,
    Fin.prod_univ_eq_prod_range (fun j ↦ v (j + 1) + 1 - u (j + 1)) n,
    ← prod_Icc_one_eq_prod_range_nat (fun k ↦ v k + 1 - u k) n]

/-- Covering Hausdorff dimension upper bound for `prescribedDigitSet u v` in `ℝ≥0∞` form.
Any `s` strictly above `liminf` of the stage covering exponent bounds
`dimH (prescribedDigitSet u v)`. -/
theorem dimH_prescribedDigitSet_le {u v : ℕ → ℕ}
    (hu : ∀ n, 1 ≤ n → 2 ≤ u n) (huv : ∀ n, 1 ≤ n → u n + 1 ≤ v n) :
    dimH (prescribedDigitSet u v) ≤
      Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal
        (Real.log (∏ k ∈ Finset.Icc 1 n, ((v k + 1 - u k : ℕ) : ℝ)) /
          Real.log ((u (n + 1) : ℝ) * (∏ k ∈ Finset.Icc 1 n, (u k : ℝ)) ^ 2))) atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun s hs ↦ ?_
  rcases eq_or_ne s ⊤ with rfl | hs_top
  · exact le_top
  have hs_pos : 0 < s := lt_of_le_of_lt zero_le hs
  obtain ⟨s', hLs', hs's⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hs
  have hs'_pos : (0 : ℝ) < (s' : ℝ) := by
    have : (0 : ℝ≥0∞) < s' := lt_of_le_of_lt zero_le hLs'
    exact_mod_cast this
  let ε : ℝ := (s.toReal - (s' : ℝ)) / 2
  have hs'_lt_s : (s' : ℝ) < s.toReal := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal hs_top] at hs's
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hs_pos.ne' hs_top)).mp hs's
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hfreq_lt : ∃ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.log (∏ k ∈ Finset.Icc 1 n, ((v k + 1 - u k : ℕ) : ℝ)) /
        Real.log ((u (n + 1) : ℝ) * (∏ k ∈ Finset.Icc 1 n, (u k : ℝ)) ^ 2)) < (s' : ℝ≥0∞) :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) hLs'
  have hex_seq : ∃ φ : ℕ → ℕ, (∀ n, n ≤ φ n) ∧ ∀ n,
      ENNReal.ofReal (Real.log (∏ k ∈ Finset.Icc 1 (φ n + 1), ((v k + 1 - u k : ℕ) : ℝ)) /
        Real.log ((u (φ n + 2) : ℝ) * (∏ k ∈ Finset.Icc 1 (φ n + 1), (u k : ℝ)) ^ 2)) <
        (s' : ℝ≥0∞) := by
    have hchoice : ∀ n : ℕ, ∃ m ≥ n + 1,
        ENNReal.ofReal (Real.log (∏ k ∈ Finset.Icc 1 m, ((v k + 1 - u k : ℕ) : ℝ)) /
          Real.log ((u (m + 1) : ℝ) * (∏ k ∈ Finset.Icc 1 m, (u k : ℝ)) ^ 2)) <
          (s' : ℝ≥0∞) := fun n ↦ frequently_atTop.mp hfreq_lt (n + 1)
    choose m hm1 hm_lt using hchoice
    refine ⟨fun n ↦ m n - 1, fun n ↦ Nat.le_sub_of_add_le (hm1 n), fun n ↦ ?_⟩
    have hmn := hm1 n
    have hsucc : m n - 1 + 1 = m n := Nat.sub_add_cancel (by omega)
    have hsucc2 : m n - 1 + 2 = m n + 1 := by omega
    rw [hsucc, hsucc2]
    exact hm_lt n
  obtain ⟨φ, hφ_ge, hφ_lt⟩ := hex_seq
  let ι : ℕ → Type := fun n ↦
    ∀ k : Fin (φ n + 1), {d : ℕ // u (k.1 + 1) ≤ d ∧ d ≤ v (k.1 + 1)}
  have h_finite : ∀ n, Finite (ι n) := fun n ↦ finite_prescribedCoverIndex u v (φ n + 1)
  have h_countable : ∀ n, Countable (ι n) := fun n ↦ by
    have := h_finite n; infer_instance
  let r : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (1 / (2 * ((2 : ℝ) ^ (n + 1)) ^ 2))
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hpow : Tendsto (fun n : ℕ ↦ ((4 : ℝ)⁻¹) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa only [mul_zero] using (hpow.const_mul (1 / 2 : ℝ)).congr fun n ↦ by
      rw [inv_pow]
      have h4 : (4 : ℝ) ^ (n + 1) = (2 ^ (n + 1)) ^ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
      rw [h4]
      ring
  let t : ∀ n, ι n → Set ℝ := fun n w ↦ prescribedSubcylinder u v (φ n + 1) w
  have ht_diam : ∀ n (w : ι n), Metric.ediam (t n w) ≤ r n := fun n w ↦ by
    refine (ediam_prescribedSubcylinder_le hu (φ n + 1) w).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hu_succ : (2 : ℝ) ≤ u (φ n + 2) := by exact_mod_cast hu (φ n + 2) (by omega)
    have hprod_ge : (2 : ℝ) ^ (n + 1) ≤
        ∏ k ∈ Finset.Icc 1 (φ n + 1), (u k : ℝ) := by
      have h1 : (2 : ℕ) ^ (φ n + 1) ≤ ∏ k ∈ Finset.Icc 1 (φ n + 1), u k := by
        have h2 : (∏ _k ∈ Finset.Icc 1 (φ n + 1), 2) ≤
            ∏ k ∈ Finset.Icc 1 (φ n + 1), u k :=
          Finset.prod_le_prod fun k hk ↦ hu k (Finset.mem_Icc.mp hk).1
        simpa only [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel] using h2
      have h1_real : (2 : ℝ) ^ (φ n + 1) ≤ ∏ k ∈ Finset.Icc 1 (φ n + 1), (u k : ℝ) := by
        exact_mod_cast h1
      exact (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (hφ_ge n))).trans h1_real
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul hu_succ (pow_le_pow_left₀ (by positivity) hprod_ge 2) (by positivity)
        (by positivity))
  have hcov : ∀ n, prescribedDigitSet u v ⊆ ⋃ w : ι n, t n w :=
    fun n ↦ prescribedDigitSet_subset_iUnion_subcylinder hu (φ n + 1)
  let s_real : ℝ := (s' : ℝ) + ε
  have hs_real_pos : 0 ≤ s_real := by dsimp [s_real]; positivity
  have hs_real_lt : s_real < s.toReal := by dsimp [s_real, ε]; linarith
  have hsum : ∀ n, (∑' w : ι n, Metric.ediam (t n w) ^ s_real) ≤ 1 := fun n ↦ by
    let m := φ n + 1
    let N_card : ℕ := ∏ k ∈ Finset.Icc 1 m, (v k + 1 - u k)
    let D_real : ℝ := (u (m + 1) : ℝ) * (∏ k ∈ Finset.Icc 1 m, (u k : ℝ)) ^ 2
    have hN_ge_one : (1 : ℝ) ≤ N_card := by
      exact_mod_cast Finset.one_le_prod fun k hk ↦ by
        have := huv k (Finset.mem_Icc.mp hk).1
        omega
    have hD_ge_two : (2 : ℝ) ≤ D_real := by
      have hu1 : (2 : ℝ) ≤ u (m + 1) := by exact_mod_cast hu (m + 1) (by omega)
      have hp1 : (1 : ℝ) ≤ ∏ k ∈ Finset.Icc 1 m, (u k : ℝ) := by
        exact_mod_cast Finset.one_le_prod fun k hk ↦ by
          have := hu k (Finset.mem_Icc.mp hk).1
          omega
      dsimp only [D_real]
      nlinarith
    have hD_pos : 0 < D_real := by linarith
    have hlogD_pos : 0 < Real.log D_real := Real.log_pos (by linarith)
    have hN0_m := hφ_lt n
    have hratio_lt : Real.log (N_card : ℝ) / Real.log D_real < (s' : ℝ) := by
      rw [← ENNReal.ofReal_coe_nnreal] at hN0_m
      have hcast : (N_card : ℝ) =
          ∏ k ∈ Finset.Icc 1 m, ((v k + 1 - u k : ℕ) : ℝ) := by
        simp [N_card, Nat.cast_prod]
      rw [← hcast] at hN0_m
      exact (ENNReal.ofReal_lt_ofReal_iff hs'_pos).mp hN0_m
    have hprod_le_one : (N_card : ℝ) * D_real ^ (-s_real) ≤ 1 := by
      have hlog_le : Real.log ((N_card : ℝ) * D_real ^ (-s_real)) ≤ 0 := by
        rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hD_pos _).ne',
          Real.log_rpow hD_pos]
        have hmul : Real.log (N_card : ℝ) < (s' : ℝ) * Real.log D_real :=
          (div_lt_iff₀ hlogD_pos).mp hratio_lt
        nlinarith [hlogD_pos, hε]
      calc (N_card : ℝ) * D_real ^ (-s_real)
          = Real.exp (Real.log ((N_card : ℝ) * D_real ^ (-s_real))) :=
            (Real.exp_log (mul_pos (by linarith) (Real.rpow_pos_of_pos hD_pos _))).symm
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hlog_le
        _ = 1 := Real.exp_zero
    have hterm : ∀ w : ι n,
        Metric.ediam (t n w) ^ s_real ≤ ENNReal.ofReal (D_real ^ (-s_real)) := fun w ↦ by
      calc Metric.ediam (t n w) ^ s_real
          ≤ ENNReal.ofReal (1 / D_real) ^ s_real :=
            ENNReal.rpow_le_rpow (ediam_prescribedSubcylinder_le hu m w) hs_real_pos
        _ = ENNReal.ofReal ((1 / D_real) ^ s_real) := ENNReal.ofReal_rpow_of_pos (by positivity)
        _ = ENNReal.ofReal (D_real ^ (-s_real)) := by
            rw [one_div, Real.inv_rpow hD_pos.le, Real.rpow_neg hD_pos.le]
    let : Fintype (ι n) := Fintype.ofFinite (ι n)
    have hcard : Nat.card (ι n) = N_card := card_prescribedCoverIndex u v m
    calc ∑' w : ι n, Metric.ediam (t n w) ^ s_real
        ≤ ∑' _ : ι n, ENNReal.ofReal (D_real ^ (-s_real)) := tsum_le_tsum hterm
      _ = ∑ _w : ι n, ENNReal.ofReal (D_real ^ (-s_real)) := tsum_fintype _
      _ = (Nat.card (ι n) : ℝ≥0∞) * ENNReal.ofReal (D_real ^ (-s_real)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul]
      _ = ENNReal.ofReal ((N_card : ℝ) * D_real ^ (-s_real)) := by
          rw [hcard, ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hprod_le_one
      _ = 1 := ENNReal.ofReal_one
  have hdim_le : dimH (prescribedDigitSet u v) ≤ ENNReal.ofReal s_real :=
    Dynamics.dimH_le_of_forall_ediam_le_tsum hs_real_pos hr_tend t (by simp) ht_diam hcov hsum
  exact hdim_le.trans ((ENNReal.ofReal_le_ofReal hs_real_lt.le).trans
    (by rw [ENNReal.ofReal_toReal hs_top]))

/-- Full `ℝ≥0∞` dimension formula for `prescribedDigitSet u v` when the upper- and lower-bound
asymptotic exponents coincide. -/
theorem dimH_prescribedDigitSet_eq_liminf {u v : ℕ → ℕ}
    (hu : ∀ n, 1 ≤ n → 2 ≤ u n) (huv : ∀ n, 1 ≤ n → u n + 1 ≤ v n)
    (heq : Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal
      (Real.log (∏ k ∈ Finset.Icc 1 n, ((v k + 1 - u k : ℕ) : ℝ)) /
        Real.log ((u (n + 1) : ℝ) * (∏ k ∈ Finset.Icc 1 n, (u k : ℝ)) ^ 2))) atTop ≤
      ENNReal.ofReal (Filter.liminf (fun n : ℕ ↦
        Real.log (∏ k ∈ Finset.Icc 1 n, ((v k + 1 - u k : ℕ) : ℝ)) /
          (-Real.log (((v (n + 1) + 1 - u (n + 1) : ℕ) : ℝ) /
            (8 * (((v (n + 1) : ℝ) + 1) * ∏ k ∈ Finset.Icc 1 n, ((v k : ℝ) + 1)) ^ 2))))
        atTop)) :
    dimH (prescribedDigitSet u v) =
      ENNReal.ofReal (Filter.liminf (fun n : ℕ ↦
        Real.log (∏ k ∈ Finset.Icc 1 n, ((v k + 1 - u k : ℕ) : ℝ)) /
          (-Real.log (((v (n + 1) + 1 - u (n + 1) : ℕ) : ℝ) /
            (8 * (((v (n + 1) : ℝ) + 1) * ∏ k ∈ Finset.Icc 1 n, ((v k : ℝ) + 1)) ^ 2))))
        atTop) :=
  le_antisymm ((dimH_prescribedDigitSet_le hu huv).trans heq) (le_dimH_prescribedDigitSet hu huv)

end PrescribedBlock

end PaperLib.GenContFract
