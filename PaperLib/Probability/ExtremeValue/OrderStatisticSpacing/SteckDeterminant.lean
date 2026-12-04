/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.OrderStatistic.Joint
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.MeasurableSpace.StrictMono

/-!
# Steck's Determinantal Formula for Uniform Order Statistics

Given monotone lower and upper threshold vectors `u, v : Fin n → ℝ`, Steck's determinantal formula
expresses the Lebesgue volume of the ordered two-sided rectangle
`{y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Set.Icc (u i) (v i)}` as the determinant of an `n × n`
lower-Hessenberg matrix `ProbabilityTheory.steckMatrix u v` with unit superdiagonal and truncated
polynomial power entries `max (v j - u i) 0 ^ (i + 1 - j) / (i + 1 - j)!` on and below the main
diagonal. Combining this volume identity with the joint density `n!` of unit-uniform order
statistics (`TauCeti.Probability.map_orderStatistics_pi_uniformMeasure`) and coordinate-permutation
invariance yields exact determinantal rectangle probabilities and one-sided upper-tail probabilities
under standard Lean axioms, both unconditionally and on individual strict rank chambers
`{x : Fin n → ℝ | StrictMono (x ∘ ⇑σ)}`.

The proof follows Pitman's elementary inductive Fubini–cofactor argument: peeling the top coordinate
`y (Fin.last (r + 1)) = s` splits each lower-dimensional ordered slice at `s` into a difference of
two `(r + 1) × (r + 1)` determinants, which equals a single `(r + 2) × (r + 2)` auxiliary
determinant expanded first along its last column and then integrated term-by-term along its last
row.

## Main declarations

* `ProbabilityTheory.steckMatrix`, `ProbabilityTheory.steckUpperMatrix`:
  two-sided and row-constant one-sided Steck lower-Hessenberg matrices, with `_def`, `_apply`,
  superdiagonal, constant-upper-bound bridge (`steckMatrix_const_right`, `steckMatrix_const_one`),
  and unconditional Hessenberg–Appell determinant recurrence (`det_steckUpperMatrix_snoc`).
* `ProbabilityTheory.volume_strictMono_mem_Icc_eq_det_steckMatrix`,
  `ProbabilityTheory.volume_strictMono_mem_Icc`,
  `ProbabilityTheory.volume_strictMono_mem_Ioo_eq_det_steckMatrix`,
  `ProbabilityTheory.volume_strictMono_mem_Ioc_eq_det_steckMatrix`,
  `ProbabilityTheory.volume_strictMono_mem_Ico_eq_det_steckMatrix`,
  `ProbabilityTheory.det_steckMatrix_nonneg`:
  general two-sided Steck volume identity on `ℝⁿ` for arbitrary monotone `u, v : Fin n → ℝ`.
* `ProbabilityTheory.map_orderStatistics_restrict_strictMono_comp`,
  `ProbabilityTheory.measureReal_strictMono_comp_and_orderStatistics_mem_Icc_eq_det_steckMatrix`,
  `ProbabilityTheory.measureReal_orderStatistics_mem_Icc_eq_det_steckMatrix`,
  `ProbabilityTheory.measureReal_orderStatistics_mem_Ioo_eq_det_steckMatrix`,
  `ProbabilityTheory.measureReal_orderStatistics_mem_Ioc_eq_det_steckMatrix`,
  `ProbabilityTheory.measureReal_orderStatistics_mem_Ico_eq_det_steckMatrix`,
  `ProbabilityTheory.measureReal_iid_orderStatistics_mem_Icc_eq_det_steckMatrix`:
  two-sided rectangle probabilities for unit-uniform order statistics and single rank chambers.
* `ProbabilityTheory.det_steckUpperMatrix_nonneg`,
  `ProbabilityTheory.volume_strictMono_mem_Ioo_and_ge_eq_det_steckUpperMatrix`,
  `ProbabilityTheory.measureReal_orderStatistics_ge_eq_det_steckUpperMatrix`,
  `ProbabilityTheory.measureReal_orderStatistics_gt_eq_det_steckUpperMatrix`,
  `ProbabilityTheory.measureReal_strictMono_comp_and_orderStatistics_ge_eq_det_steckUpperMatrix`,
  `ProbabilityTheory.measureReal_strictMono_comp_and_orderStatistics_gt_eq_det_steckUpperMatrix`,
  `ProbabilityTheory.measureReal_iid_orderStatistics_ge_eq_det_steckUpperMatrix`, and
  `ProbabilityTheory.measureReal_iid_strictMono_comp_and_orderStatistics_ge_eq_det_steckUpperMatrix`
  for one-sided upper-tail probabilities in terms of `steckUpperMatrix (fun i ↦ 1 - ℓ i)`.
* `ProbabilityTheory.det_steckMatrix_zero`, `ProbabilityTheory.det_steckMatrix_one`,
  `ProbabilityTheory.det_steckMatrix_two`, `ProbabilityTheory.det_steckUpperMatrix_zero`,
  `ProbabilityTheory.det_steckUpperMatrix_one`, `ProbabilityTheory.det_steckUpperMatrix_two`,
  `ProbabilityTheory.det_steckMatrix_eq_zero_of_le`,
  `ProbabilityTheory.exists_not_monotone_left_det_steckMatrix_lt_zero`,
  `ProbabilityTheory.exists_not_monotone_right_det_steckMatrix_lt_zero`:
  closed-form small-dimension determinants, degenerate-interval vanishing, and sharpness of both
  monotonicity hypotheses.

## References

* G. P. Steck, *Rectangle probabilities for uniform order statistics and the probability that the
  empirical distribution function lies between two distribution functions*, Ann. Math. Statist.
  **42** (1971), 1–11.
* E. J. G. Pitman, *Simple proofs of Steck's determinantal expressions for probabilities in uniform
  order statistics*, Bull. Austral. Math. Soc. **7** (1972), 227–232.
-/

public section

open Filter Function MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Two-Sided and Upper-Tail Steck Lower-Hessenberg Matrices -/

/-- The `n × n` two-sided Steck lower-Hessenberg matrix associated with lower and upper threshold
vectors `u, v : Fin n → ℝ`, with `(i, j)`-entry `max (v j - u i) 0 ^ (i + 1 - j) / (i + 1 - j)!`
for `(j : ℕ) ≤ (i : ℕ) + 1` (in particular `1` on the superdiagonal `(j : ℕ) = (i : ℕ) + 1`) and
`0` above the superdiagonal. -/
noncomputable def steckMatrix {n : ℕ} (u v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦
    if (j : ℕ) ≤ (i : ℕ) + 1 then
      max (v j - u i) 0 ^ ((i : ℕ) + 1 - (j : ℕ)) / (((i : ℕ) + 1 - (j : ℕ)).factorial : ℝ)
    else 0

theorem steckMatrix_def {n : ℕ} (u v : Fin n → ℝ) :
    steckMatrix u v = Matrix.of fun (i j : Fin n) ↦
      if (j : ℕ) ≤ (i : ℕ) + 1 then
        max (v j - u i) 0 ^ ((i : ℕ) + 1 - (j : ℕ)) / (((i : ℕ) + 1 - (j : ℕ)).factorial : ℝ)
      else 0 := by
  rfl

@[simp, grind =]
theorem steckMatrix_apply {n : ℕ} (u v : Fin n → ℝ) (i j : Fin n) :
    steckMatrix u v i j =
      if (j : ℕ) ≤ (i : ℕ) + 1 then
        max (v j - u i) 0 ^ ((i : ℕ) + 1 - (j : ℕ)) / (((i : ℕ) + 1 - (j : ℕ)).factorial : ℝ)
      else 0 := by
  rw [steckMatrix_def, Matrix.of_apply]

theorem steckMatrix_apply_of_le {n : ℕ} (u v : Fin n → ℝ) {i j : Fin n}
    (h : (j : ℕ) ≤ (i : ℕ) + 1) :
    steckMatrix u v i j =
      max (v j - u i) 0 ^ ((i : ℕ) + 1 - (j : ℕ)) / (((i : ℕ) + 1 - (j : ℕ)).factorial : ℝ) := by
  simp [h]

theorem steckMatrix_apply_of_gt {n : ℕ} (u v : Fin n → ℝ) {i j : Fin n}
    (h : (i : ℕ) + 1 < (j : ℕ)) :
    steckMatrix u v i j = 0 := by
  simp [Nat.not_le_of_gt h]

theorem steckMatrix_apply_superdiag {n : ℕ} (u v : Fin n → ℝ) {i j : Fin n}
    (h : (j : ℕ) = (i : ℕ) + 1) :
    steckMatrix u v i j = 1 := by
  simp [h]

/-- The `n × n` row-constant one-sided Steck lower-Hessenberg matrix associated with gap vector
`a : Fin n → ℝ`, with `(i, j)`-entry `a i ^ (i + 1 - j) / (i + 1 - j)!` for `(j : ℕ) ≤ (i : ℕ) + 1`
(in particular `1` on the superdiagonal `(j : ℕ) = (i : ℕ) + 1`) and `0` above the superdiagonal. -/
noncomputable def steckUpperMatrix {n : ℕ} (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦
    if (j : ℕ) ≤ (i : ℕ) + 1 then
      a i ^ ((i : ℕ) + 1 - (j : ℕ)) / (((i : ℕ) + 1 - (j : ℕ)).factorial : ℝ)
    else 0

theorem steckUpperMatrix_def {n : ℕ} (a : Fin n → ℝ) :
    steckUpperMatrix a = Matrix.of fun (i j : Fin n) ↦
      if (j : ℕ) ≤ (i : ℕ) + 1 then
        a i ^ ((i : ℕ) + 1 - (j : ℕ)) / (((i : ℕ) + 1 - (j : ℕ)).factorial : ℝ)
      else 0 := by
  rfl

@[simp, grind =]
theorem steckUpperMatrix_apply {n : ℕ} (a : Fin n → ℝ) (i j : Fin n) :
    steckUpperMatrix a i j =
      if (j : ℕ) ≤ (i : ℕ) + 1 then
        a i ^ ((i : ℕ) + 1 - (j : ℕ)) / (((i : ℕ) + 1 - (j : ℕ)).factorial : ℝ)
      else 0 := by
  rw [steckUpperMatrix_def, Matrix.of_apply]

theorem steckUpperMatrix_apply_of_le {n : ℕ} (a : Fin n → ℝ) {i j : Fin n}
    (h : (j : ℕ) ≤ (i : ℕ) + 1) :
    steckUpperMatrix a i j =
      a i ^ ((i : ℕ) + 1 - (j : ℕ)) / (((i : ℕ) + 1 - (j : ℕ)).factorial : ℝ) := by
  simp [h]

theorem steckUpperMatrix_apply_of_gt {n : ℕ} (a : Fin n → ℝ) {i j : Fin n}
    (h : (i : ℕ) + 1 < (j : ℕ)) :
    steckUpperMatrix a i j = 0 := by
  simp [Nat.not_le_of_gt h]

theorem steckUpperMatrix_apply_superdiag {n : ℕ} (a : Fin n → ℝ) {i j : Fin n}
    (h : (j : ℕ) = (i : ℕ) + 1) :
    steckUpperMatrix a i j = 1 := by
  simp [h]

/-- When the upper bound vector is a constant `c` dominating `u`, `steckMatrix u (fun _ ↦ c)`
coincides with the row-constant matrix `steckUpperMatrix (fun i ↦ c - u i)`. -/
theorem steckMatrix_const_right {n : ℕ} (u : Fin n → ℝ) (c : ℝ) (hu : ∀ i, u i ≤ c) :
    steckMatrix u (fun _ ↦ c) = steckUpperMatrix (fun i ↦ c - u i) := by
  ext i j
  simp [max_eq_left (sub_nonneg.mpr (hu i))]

/-- When every lower bound satisfies `ℓ i ≤ 1`, `steckMatrix ℓ (fun _ ↦ 1)` reduces to
`steckUpperMatrix (fun i ↦ 1 - ℓ i)`. -/
theorem steckMatrix_const_one {n : ℕ} (ℓ : Fin n → ℝ) (hℓ : ∀ i, ℓ i ≤ 1) :
    steckMatrix ℓ (fun _ ↦ 1) = steckUpperMatrix (fun i ↦ 1 - ℓ i) :=
  steckMatrix_const_right ℓ 1 hℓ

/-! ### 2. Hessenberg–Appell Polynomial Recurrence -/

private lemma det_submatrix_steckUpperMatrix_snoc :
    ∀ {m : ℕ} (a : Fin m → ℝ) (b : ℝ) (j : Fin (m + 1)),
      ((steckUpperMatrix (Fin.snoc a b)).submatrix Fin.castSucc j.succAbove).det =
        (steckUpperMatrix (fun p : Fin (j : ℕ) ↦ a (Fin.castLE (Nat.lt_succ_iff.mp j.isLt) p))).det
  | 0, a, b, j => by
      simp [Fin.eq_zero j]
  | k + 1, a, b, j => by
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · have hsub : (steckUpperMatrix (Fin.snoc a b)).submatrix
            Fin.castSucc (Fin.last (k + 1)).succAbove = steckUpperMatrix a := by
          ext p q
          simp [Fin.succAbove_last]
        rw [hsub]
        let e : Fin (k + 1) ≃ Fin ((Fin.last (k + 1) : Fin (k + 2)) : ℕ) :=
          finCongr (Fin.val_last (k + 1)).symm
        rw [← Matrix.det_reindex_self e (steckUpperMatrix a)]
        rfl
      · let B := (steckUpperMatrix (Fin.snoc a b)).submatrix Fin.castSucc j'.castSucc.succAbove
        change B.det = _
        rw [Matrix.det_succ_column B (Fin.last k)]
        have hlast_succ : j'.castSucc.succAbove (Fin.last k) = Fin.last (k + 1) := by
          ext
          simp only [Fin.succAbove, Fin.val_castSucc, Fin.val_last, Fin.lt_def]
          split_ifs with hlt
          · omega
          · simp
        have hcol_zero : ∀ p : Fin (k + 1), p ≠ Fin.last k → B p (Fin.last k) = 0 := by
          intro p hp
          have hlt : (p : ℕ) < k := Nat.lt_of_le_of_ne (Fin.le_last p) (Fin.val_ne_of_ne hp)
          simp only [B, Matrix.submatrix_apply, hlast_succ]
          apply steckUpperMatrix_apply_of_gt
          simp only [Fin.val_castSucc, Fin.val_last]
          omega
        rw [Finset.sum_eq_single (Fin.last k) (fun p _ hp ↦ by simp [hcol_zero p hp])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        have hentry : B (Fin.last k) (Fin.last k) = 1 := by
          simp only [B, Matrix.submatrix_apply, hlast_succ]
          apply steckUpperMatrix_apply_superdiag
          simp
        have hsign : (-1 : ℝ) ^ ((Fin.last k : ℕ) + (Fin.last k : ℕ)) = 1 := by
          simp [← two_mul]
        rw [hsign, hentry, one_mul, one_mul]
        have hminor : B.submatrix (Fin.last k).succAbove (Fin.last k).succAbove =
            (steckUpperMatrix (Fin.snoc (a ∘ Fin.castSucc) (a (Fin.last k)))).submatrix
              Fin.castSucc j'.succAbove := by
          ext p q
          simp only [B, Matrix.submatrix_apply, Fin.succAbove_last]
          have hja : j'.castSucc.succAbove q.castSucc = (j'.succAbove q).castSucc := by
            ext
            simp only [Fin.succAbove, Fin.val_castSucc, Fin.lt_def]
            split_ifs <;> simp
          rw [hja]
          simp [Fin.snoc_castSucc]
        rw [hminor, det_submatrix_steckUpperMatrix_snoc (a ∘ Fin.castSucc) (a (Fin.last k)) j']
        rfl

/-- Unconditional Hessenberg–Appell polynomial recurrence for the determinant of
`steckUpperMatrix (Fin.snoc a b)` obtained by Laplace expansion along the final row. -/
theorem det_steckUpperMatrix_snoc {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    (steckUpperMatrix (Fin.snoc a b)).det =
      ∑ j : Fin (n + 1), (-1 : ℝ) ^ (n - (j : ℕ)) *
        (b ^ (n + 1 - (j : ℕ)) / ((n + 1 - (j : ℕ)).factorial : ℝ)) *
        (steckUpperMatrix
          (fun p : Fin (j : ℕ) ↦ a (Fin.castLE (Nat.lt_succ_iff.mp j.isLt) p))).det := by
  rw [Matrix.det_succ_row (steckUpperMatrix (Fin.snoc a b)) (Fin.last n)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsign : (-1 : ℝ) ^ ((Fin.last n : ℕ) + (j : ℕ)) = (-1 : ℝ) ^ (n - (j : ℕ)) := by
    rw [Fin.val_last]
    have hpar : n + (j : ℕ) = (n - (j : ℕ)) + 2 * (j : ℕ) := by omega
    rw [hpar, pow_add, pow_mul]
    norm_num
  have hentry : steckUpperMatrix (Fin.snoc a b) (Fin.last n) j =
      b ^ (n + 1 - (j : ℕ)) / ((n + 1 - (j : ℕ)).factorial : ℝ) := by
    rw [steckUpperMatrix_apply_of_le]
    · simp [Fin.snoc_last]
    · simp only [Fin.val_last]
      exact le_trans (Nat.lt_succ_iff.mp j.isLt) (Nat.le_succ n)
  rw [hsign, hentry, Fin.succAbove_last, det_submatrix_steckUpperMatrix_snoc]

/-! ### 3. General Two-Sided Steck Determinantal Volume Identity -/

private lemma hasDerivAt_neg_max_sub_pow_div_factorial (v : ℝ) {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(max (v - t) 0 ^ (m + 1) / ((m + 1).factorial : ℝ)))
      (max (v - s) 0 ^ m / (m.factorial : ℝ)) s := by
  have hm0 : m ≠ 0 := by omega
  have hm1 : m + 1 ≠ 0 := by omega
  rcases lt_trichotomy s v with hsv | rfl | hvs
  · have hmem : Iio v ∈ 𝓝 s := Iio_mem_nhds hsv
    have hcongr : (fun t : ℝ ↦ -(max (v - t) 0 ^ (m + 1) / ((m + 1).factorial : ℝ))) =ᶠ[𝓝 s]
        fun t : ℝ ↦ -((v - t) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
      filter_upwards [hmem] with t ht
      simp [max_eq_left (sub_nonneg.mpr (le_of_lt ht))]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hcongr
    have hsub0 : HasDerivAt (fun t : ℝ ↦ v - t) (0 - 1) s :=
      (hasDerivAt_const s v).sub (hasDerivAt_id s)
    have hsub : HasDerivAt (fun t : ℝ ↦ v - t) (-1) s := by
      convert hsub0 using 1
      ring
    have hpow : HasDerivAt (fun t : ℝ ↦ (v - t) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (v - s) ^ m * (-1)) s := hsub.pow (m + 1)
    have hdiv := (hpow.div_const (((m + 1).factorial : ℝ))).neg
    convert hdiv using 1
    rw [max_eq_left (sub_nonneg.mpr (le_of_lt hsv)), Nat.factorial_succ, Nat.cast_mul]
    have hmp : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hmp]
  · rw [sub_self, max_self, zero_pow hm0, zero_div]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hε zero_lt_one)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, lt_min_iff] at hh
    have hmax : |max (s - (s + h)) 0| ≤ |h| := by
      rw [show s - (s + h) = -h by ring]
      rcases le_total (-h) 0 with hle | hge
      · simp [max_eq_right hle]
      · rw [max_eq_left hge, abs_neg]
    have hpow_le : |max (s - (s + h)) 0| ^ (m + 1) ≤ |h| ^ 2 := by
      calc
        |max (s - (s + h)) 0| ^ (m + 1) ≤ |h| ^ (m + 1) := by gcongr
        _ ≤ |h| ^ 2 := pow_le_pow_of_le_one (abs_nonneg h) (le_of_lt hh.2) (by omega)
    have hfac : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (m + 1)
    have hlhs : ‖-(max (s - (s + h)) 0 ^ (m + 1) / ((m + 1).factorial : ℝ)) -
        (-(max (s - s) 0 ^ (m + 1) / ((m + 1).factorial : ℝ))) - h • (0 : ℝ)‖ =
        |max (s - (s + h)) 0| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      simp only [sub_self, max_self, zero_pow hm1, zero_div, neg_zero, sub_zero, smul_zero,
        Real.norm_eq_abs, abs_neg, abs_div, abs_pow, Nat.abs_cast]
    rw [hlhs, Real.norm_eq_abs]
    calc
      |max (s - (s + h)) 0| ^ (m + 1) / ((m + 1).factorial : ℝ)
        ≤ |max (s - (s + h)) 0| ^ (m + 1) / 1 := by gcongr
      _ = |max (s - (s + h)) 0| ^ (m + 1) := div_one _
      _ ≤ |h| ^ 2 := hpow_le
      _ = |h| * |h| := sq |h|
      _ ≤ ε * |h| := mul_le_mul_of_nonneg_right (le_of_lt hh.1) (abs_nonneg h)
  · have hmem : Ioi v ∈ 𝓝 s := Ioi_mem_nhds hvs
    have hcongr : (fun t : ℝ ↦ -(max (v - t) 0 ^ (m + 1) / ((m + 1).factorial : ℝ))) =ᶠ[𝓝 s]
        fun _ : ℝ ↦ 0 := by
      filter_upwards [hmem] with t ht
      simp [max_eq_right (sub_nonpos.mpr (le_of_lt ht)), zero_pow hm1]
    rw [max_eq_right (sub_nonpos.mpr (le_of_lt hvs)), zero_pow hm0, zero_div]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hcongr

private lemma intervalIntegral_max_sub_pow_div_factorial (v a b : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∫ s in a..b, max (v - s) 0 ^ m / (m.factorial : ℝ) =
      max (v - a) 0 ^ (m + 1) / ((m + 1).factorial : ℝ) -
        max (v - b) 0 ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ -(max (v - t) 0 ^ (m + 1) / ((m + 1).factorial : ℝ)))
        (max (v - s) 0 ^ m / (m.factorial : ℝ)) s :=
    fun s _ ↦ hasDerivAt_neg_max_sub_pow_div_factorial v hm s
  have hcont : Continuous fun s : ℝ ↦ max (v - s) 0 ^ m / (m.factorial : ℝ) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  ring

private lemma intervalIntegrable_finset_sum_real {ι : Type*} (t : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ) (hf : ∀ i ∈ t, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun s ↦ ∑ i ∈ t, f i s) volume a b := by
  classical
  induction t using Finset.induction_on with
  | empty => exact intervalIntegrable_const
  | insert i₀ t hi₀ ih =>
      have hi₀_int := hf i₀ (Finset.mem_insert_self i₀ t)
      have ht_int := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
      simpa [Finset.sum_insert hi₀] using hi₀_int.add ht_int

private lemma intervalIntegral_finset_sum_real {ι : Type*} (t : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ) (hf : ∀ i ∈ t, IntervalIntegrable (f i) volume a b) :
    (∫ s in a..b, ∑ i ∈ t, f i s) = ∑ i ∈ t, ∫ s in a..b, f i s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i₀ t hi₀ ih =>
      have hi₀_int := hf i₀ (Finset.mem_insert_self i₀ t)
      have ht_int := intervalIntegrable_finset_sum_real t f a b
        fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
      simp_rw [Finset.sum_insert hi₀]
      rw [intervalIntegral.integral_add hi₀_int ht_int,
        ih (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))]

private noncomputable def steckAuxMatrix {r : ℕ} (u v : Fin (r + 2) → ℝ) (s : ℝ) :
    Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ :=
  Matrix.of fun (i j : Fin (r + 2)) ↦
    if i = Fin.last (r + 1) then
      max (v j - s) 0 ^ (r + 1 - (j : ℕ)) / ((r + 1 - (j : ℕ)).factorial : ℝ)
    else
      steckMatrix u v i j

private lemma det_steckAuxMatrix_eq_sub {r : ℕ} (u v : Fin (r + 2) → ℝ) (s : ℝ) :
    (steckAuxMatrix u v s).det =
      (steckMatrix (u ∘ Fin.castSucc) (v ∘ Fin.castSucc)).det -
        (steckMatrix (Fin.snoc (fun p : Fin r ↦ u p.castSucc.castSucc) s)
          (v ∘ Fin.castSucc)).det := by
  let N := steckAuxMatrix u v s
  change N.det = _
  rw [Matrix.det_succ_column N (Fin.last (r + 1))]
  let i₁ : Fin (r + 2) := (Fin.last r).castSucc
  let i₂ : Fin (r + 2) := Fin.last (r + 1)
  have hi_ne : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  have hcol_zero : ∀ i : Fin (r + 2), i ≠ i₁ → i ≠ i₂ → N i (Fin.last (r + 1)) = 0 := by
    intro i hi1 hi2
    have hlt : (i : ℕ) < r := by
      have hle : (i : ℕ) ≤ r + 1 := Fin.le_last i
      have hne1 : (i : ℕ) ≠ r := by simpa [i₁, Fin.ext_iff] using hi1
      have hne2 : (i : ℕ) ≠ r + 1 := by simpa [i₂, Fin.ext_iff] using hi2
      omega
    have hN : N i (Fin.last (r + 1)) = steckMatrix u v i (Fin.last (r + 1)) :=
      ite_eq_right_iff.mpr fun h ↦ (hi2 h).elim
    rw [hN]
    apply steckMatrix_apply_of_gt
    simp only [Fin.val_last]
    omega
  have hsum : ∑ i : Fin (r + 2),
        (-1 : ℝ) ^ ((i : ℕ) + (Fin.last (r + 1) : ℕ)) * N i (Fin.last (r + 1)) *
          (N.submatrix i.succAbove (Fin.last (r + 1)).succAbove).det =
      (-1 : ℝ) ^ ((i₂ : ℕ) + (Fin.last (r + 1) : ℕ)) * N i₂ (Fin.last (r + 1)) *
          (N.submatrix i₂.succAbove (Fin.last (r + 1)).succAbove).det +
      (-1 : ℝ) ^ ((i₁ : ℕ) + (Fin.last (r + 1) : ℕ)) * N i₁ (Fin.last (r + 1)) *
          (N.submatrix i₁.succAbove (Fin.last (r + 1)).succAbove).det := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₂),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ i₁⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase i₂).erase i₁,
        (-1 : ℝ) ^ ((x : ℕ) + (Fin.last (r + 1) : ℕ)) * N x (Fin.last (r + 1)) *
          (N.submatrix x.succAbove (Fin.last (r + 1)).succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx1 : x ≠ i₁ := (Finset.mem_erase.mp hx).1
      have hx2 : x ≠ i₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [hcol_zero x hx1 hx2]
    rw [hrest, add_zero]
  rw [hsum]
  have hN2 : N i₂ (Fin.last (r + 1)) = 1 := by
    simp [N, i₂, steckAuxMatrix]
  have hN1 : N i₁ (Fin.last (r + 1)) = 1 := by
    have hN : N i₁ (Fin.last (r + 1)) = steckMatrix u v i₁ (Fin.last (r + 1)) :=
      ite_eq_right_iff.mpr fun h ↦ (hi_ne h).elim
    rw [hN]
    apply steckMatrix_apply_superdiag
    simp [i₁]
  have hsign2 : (-1 : ℝ) ^ ((i₂ : ℕ) + (Fin.last (r + 1) : ℕ)) = 1 := by
    simp [i₂, ← two_mul]
  have hsign1 : (-1 : ℝ) ^ ((i₁ : ℕ) + (Fin.last (r + 1) : ℕ)) = -1 := by
    simp only [i₁, Fin.val_castSucc, Fin.val_last]
    have hodd : r + (r + 1) = 2 * r + 1 := by ring
    rw [hodd, pow_add, pow_mul]
    norm_num
  have hsub2 : N.submatrix i₂.succAbove (Fin.last (r + 1)).succAbove =
      steckMatrix (u ∘ Fin.castSucc) (v ∘ Fin.castSucc) := by
    ext p q
    have hp : p.castSucc ≠ Fin.last (r + 1) := Fin.castSucc_ne_last p
    simp [N, i₂, steckAuxMatrix, Fin.succAbove_last, hp]
  have hsub1 : N.submatrix i₁.succAbove (Fin.last (r + 1)).succAbove =
      steckMatrix (Fin.snoc (fun p : Fin r ↦ u p.castSucc.castSucc) s) (v ∘ Fin.castSucc) := by
    ext p q
    simp only [Matrix.submatrix_apply, Fin.succAbove_last]
    refine Fin.lastCases ?_ (fun p' ↦ ?_) p
    · have hsucc : i₁.succAbove (Fin.last r) = Fin.last (r + 1) := by
        ext
        simp [i₁, Fin.succAbove]
      rw [hsucc]
      simp only [N, steckAuxMatrix, Matrix.of_apply, ↓reduceIte, Fin.val_castSucc]
      rw [steckMatrix_apply_of_le]
      · simp [Fin.snoc_last]
      · simp only [Fin.val_last]
        exact le_trans (Nat.lt_succ_iff.mp q.isLt) (Nat.le_succ r)
    · have hsucc : i₁.succAbove p'.castSucc = p'.castSucc.castSucc := by
        ext
        simp only [i₁, Fin.succAbove, Fin.val_castSucc, Fin.val_last, Fin.lt_def]
        split_ifs with hlt
        · rfl
        · exact (hlt p'.isLt).elim
      rw [hsucc]
      have hpne : p'.castSucc.castSucc ≠ Fin.last (r + 1) := Fin.castSucc_ne_last _
      simp [N, steckAuxMatrix, hpne, Fin.snoc_castSucc]
  rw [hsign2, hN2, hsub2, hsign1, hN1, hsub1]
  ring

private lemma intervalIntegral_det_steckAuxMatrix {r : ℕ} {u v : Fin (r + 2) → ℝ}
    (hv : Monotone v) (huv : u (Fin.last (r + 1)) ≤ v (Fin.last (r + 1))) :
    ∫ s in u (Fin.last (r + 1))..v (Fin.last (r + 1)), (steckAuxMatrix u v s).det =
      (steckMatrix u v).det := by
  let a := u (Fin.last (r + 1))
  let b := v (Fin.last (r + 1))
  let c : Fin (r + 2) → ℝ := fun j ↦
    (-1 : ℝ) ^ ((Fin.last (r + 1) : ℕ) + (j : ℕ)) *
      ((steckMatrix u v).submatrix (Fin.last (r + 1)).succAbove j.succAbove).det
  have hexpand : ∀ s : ℝ, (steckAuxMatrix u v s).det =
      ∑ j : Fin (r + 2), c j *
        (max (v j - s) 0 ^ (r + 1 - (j : ℕ)) / ((r + 1 - (j : ℕ)).factorial : ℝ)) := by
    intro s
    rw [Matrix.det_succ_row (steckAuxMatrix u v s) (Fin.last (r + 1))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hminor : (steckAuxMatrix u v s).submatrix (Fin.last (r + 1)).succAbove j.succAbove =
        (steckMatrix u v).submatrix (Fin.last (r + 1)).succAbove j.succAbove := by
      ext p q
      simp [steckAuxMatrix, Fin.succAbove_last, Fin.castSucc_ne_last p]
    have hentry : steckAuxMatrix u v s (Fin.last (r + 1)) j =
        max (v j - s) 0 ^ (r + 1 - (j : ℕ)) / ((r + 1 - (j : ℕ)).factorial : ℝ) := by
      simp [steckAuxMatrix]
    rw [hminor, hentry]
    simp only [c]
    ring
  simp_rw [hexpand]
  rw [intervalIntegral_finset_sum_real]
  · rw [Matrix.det_succ_row (steckMatrix u v) (Fin.last (r + 1))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    have hjle : (j : ℕ) ≤ r + 2 := le_trans (Fin.le_last j) (Nat.le_succ _)
    have hentry : steckMatrix u v (Fin.last (r + 1)) j =
        max (v j - a) 0 ^ (r + 2 - (j : ℕ)) / ((r + 2 - (j : ℕ)).factorial : ℝ) := by
      rw [steckMatrix_apply_of_le]
      · simp [a]
      · simp [hjle]
    rw [hentry]
    have hterm : ∫ s in a..b,
        max (v j - s) 0 ^ (r + 1 - (j : ℕ)) / ((r + 1 - (j : ℕ)).factorial : ℝ) =
        max (v j - a) 0 ^ (r + 2 - (j : ℕ)) / ((r + 2 - (j : ℕ)).factorial : ℝ) := by
      by_cases hjlast : j = Fin.last (r + 1)
      · subst hjlast
        simp only [Fin.val_last, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
          intervalIntegral.integral_const, smul_eq_mul, mul_one]
        have hsub : r + 2 - (r + 1) = 1 := by omega
        rw [hsub]
        simp [a, b, max_eq_left (sub_nonneg.mpr huv)]
      · have hjlt : (j : ℕ) < r + 1 :=
          Nat.lt_of_le_of_ne (Fin.le_last j) (Fin.val_ne_of_ne hjlast)
        have hm1 : 1 ≤ r + 1 - (j : ℕ) := by omega
        have hmp1 : r + 1 - (j : ℕ) + 1 = r + 2 - (j : ℕ) := by omega
        have hmp1_ne : r + 2 - (j : ℕ) ≠ 0 := by omega
        rw [intervalIntegral_max_sub_pow_div_factorial (v j) a b hm1, hmp1]
        have hvjb : v j ≤ b := hv (Fin.le_last j)
        rw [max_eq_right (sub_nonpos.mpr hvjb), zero_pow hmp1_ne, zero_div, sub_zero]
    rw [hterm]
    simp only [c]
    ring
  · intro j _
    have hcont : Continuous fun s : ℝ ↦
        c j * (max (v j - s) 0 ^ (r + 1 - (j : ℕ)) / ((r + 1 - (j : ℕ)).factorial : ℝ)) := by
      fun_prop
    exact hcont.intervalIntegrable a b

private lemma det_steckMatrix_eq_zero_of_last_le {m : ℕ} {u v : Fin (m + 1) → ℝ}
    (hv : Monotone v) (hvu : v (Fin.last m) ≤ u (Fin.last m)) :
    (steckMatrix u v).det = 0 := by
  apply Matrix.det_eq_zero_of_row_eq_zero (Fin.last m)
  intro j
  have hjle : (j : ℕ) ≤ m + 1 := le_trans (Fin.le_last j) (Nat.le_succ _)
  rw [steckMatrix_apply_of_le u v (by simp [hjle])]
  have hvj : v j ≤ u (Fin.last m) := le_trans (hv (Fin.le_last j)) hvu
  have hpos : (Fin.last m : ℕ) + 1 - (j : ℕ) ≠ 0 := by
    simp only [Fin.val_last]
    have hlt := j.isLt
    omega
  rw [max_eq_right (sub_nonpos.mpr hvj), zero_pow hpos, zero_div]

private lemma measurableSet_strictMono_mem_Icc {n : ℕ} (u v : Fin n → ℝ) :
    MeasurableSet {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Icc (u i) (v i)} := by
  have h1 : MeasurableSet {y : Fin n → ℝ | StrictMono y} := measurableSet_setOf_strictMono
  have h2 : MeasurableSet {y : Fin n → ℝ | ∀ i, y i ∈ Icc (u i) (v i)} := by
    have heq : {y : Fin n → ℝ | ∀ i, y i ∈ Icc (u i) (v i)} =
        ⋂ i : Fin n, (fun y : Fin n → ℝ ↦ y i) ⁻¹' Icc (u i) (v i) := by
      ext y; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Icc.preimage (measurable_pi_apply i)
  exact h1.inter h2

private lemma volume_strictMono_mem_Icc_lt_top {n : ℕ} (u v : Fin n → ℝ) :
    volume {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Icc (u i) (v i)} < ⊤ := by
  have hsub : {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Icc (u i) (v i)} ⊆
      univ.pi fun i : Fin n ↦ Icc (u i) (v i) := fun y hy i _ ↦ hy.2 i
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  change (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))
      (univ.pi fun i : Fin n ↦ Icc (u i) (v i)) < ⊤
  rw [Measure.pi_pi]
  exact ENNReal.prod_lt_top fun i _ ↦ by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top

private lemma strictMono_snoc_iff {r : ℕ} (z : Fin (r + 1) → ℝ) (s : ℝ) :
    StrictMono (Fin.snoc z s) ↔ StrictMono z ∧ z (Fin.last r) < s := by
  constructor
  · intro h
    refine ⟨fun i j hij ↦ ?_, ?_⟩
    · simpa using h (Fin.castSucc_lt_castSucc_iff.mpr hij)
    · simpa using h (Fin.castSucc_lt_last (Fin.last r))
  · rintro ⟨hz, hlast⟩ i j
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · refine Fin.lastCases (fun hlt ↦ (lt_irrefl _ hlt).elim) (fun i' _ ↦ ?_) i
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact lt_of_le_of_lt (hz.monotone (Fin.le_last i')) hlast
    · refine Fin.lastCases (fun hlt ↦ ?_) (fun i' hij' ↦ ?_) i
      · exact (not_lt_of_ge (Fin.le_last j'.castSucc) hlt).elim
      · simp only [Fin.snoc_castSucc]
        exact hz (Fin.castSucc_lt_castSucc_iff.mp hij')

private lemma monotone_snoc_init_castSucc {r : ℕ} {u : Fin (r + 2) → ℝ} (hu : Monotone u)
    {s : ℝ} (hus : u (Fin.last r).castSucc ≤ s) :
    Monotone (Fin.snoc (fun p : Fin r ↦ u p.castSucc.castSucc) s) := by
  intro i j
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · refine Fin.lastCases (fun _ ↦ le_rfl) (fun i' _ ↦ ?_) i
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact le_trans (hu (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i'.castSucc))) hus
  · refine Fin.lastCases (fun hle ↦ (not_lt_of_ge hle (Fin.castSucc_lt_last j')).elim)
      (fun i' hij' ↦ ?_) i
    simp only [Fin.snoc_castSucc]
    exact hu (Fin.castSucc_le_castSucc_iff.mpr
      (Fin.castSucc_le_castSucc_iff.mpr (Fin.castSucc_le_castSucc_iff.mp hij')))

private lemma setOf_strictMono_mem_Icc_and_le_last_eq {r : ℕ} (u v : Fin (r + 2) → ℝ)
    {s : ℝ} (hus : u (Fin.last r).castSucc ≤ s) :
    {z : Fin (r + 1) → ℝ |
        (StrictMono z ∧ ∀ i : Fin (r + 1), z i ∈ Icc (u i.castSucc) (v i.castSucc)) ∧
          s ≤ z (Fin.last r)} =
      {z : Fin (r + 1) → ℝ | StrictMono z ∧
        ∀ i : Fin (r + 1),
          z i ∈ Icc (Fin.snoc (α := fun _ ↦ ℝ) (fun p : Fin r ↦ u p.castSucc.castSucc) s i)
            (v i.castSucc)} := by
  ext z
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hz, hmem⟩, hsz⟩
    refine ⟨hz, fun i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp only [Fin.snoc_last, mem_Icc]
      exact ⟨hsz, (hmem (Fin.last r)).2⟩
    · simpa [Fin.snoc_castSucc] using hmem i'.castSucc
  · rintro ⟨hz, hmem⟩
    refine ⟨⟨hz, fun i ↦ ?_⟩, ?_⟩
    · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · have hlast := hmem (Fin.last r)
        simp only [Fin.snoc_last, mem_Icc] at hlast ⊢
        exact ⟨le_trans hus hlast.1, hlast.2⟩
      · simpa [Fin.snoc_castSucc] using hmem i'.castSucc
    · have hlast := hmem (Fin.last r)
      simpa [Fin.snoc_last] using hlast.1

private lemma volume_strictMono_mem_Icc_eq_det_aux :
    ∀ {n : ℕ} {u v : Fin n → ℝ}, Monotone u → Monotone v →
      volume.real {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Icc (u i) (v i)} =
        (steckMatrix u v).det
  | 0, u, v, _, _ => by
      have huniv : {y : Fin 0 → ℝ | StrictMono y ∧ ∀ i, y i ∈ Icc (u i) (v i)} = univ := by
        ext y
        simp [StrictMono]
      rw [huniv]
      change ((Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) univ).toReal = _
      rw [Measure.pi_univ]
      simp
  | 1, u, v, _, _ => by
      let e := MeasurableEquiv.funUnique (Fin 1) ℝ
      have hmp : MeasurePreserving e volume volume := MeasureTheory.volume_preserving_funUnique _ _
      have hpre : e ⁻¹' Icc (u 0) (v 0) =
          {y : Fin 1 → ℝ | StrictMono y ∧ ∀ i, y i ∈ Icc (u i) (v i)} := by
        ext y
        simp only [e, MeasurableEquiv.funUnique_apply, mem_preimage, mem_ofPred_eq,
          Fin.forall_fin_one]
        refine ⟨fun hy ↦ ⟨fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij, hy⟩,
          fun hy ↦ hy.2⟩
      rw [← hpre, Measure.real, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet,
        Real.volume_Icc]
      rcases le_total (u 0) (v 0) with huv | hvu
      · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]
        simp [Matrix.det_unique, max_eq_left (sub_nonneg.mpr huv)]
      · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hvu)]
        simp [Matrix.det_unique, max_eq_right (sub_nonpos.mpr hvu)]
  | r + 2, u, v, hu, hv => by
      by_cases huv : u (Fin.last (r + 1)) ≤ v (Fin.last (r + 1))
      · let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 2) ↦ ℝ) (Fin.last (r + 1))).symm
        have hmp : MeasurePreserving e (volume.prod volume) volume :=
          (MeasureTheory.volume_preserving_piFinSuccAbove
            (fun _ : Fin (r + 2) ↦ ℝ) (Fin.last (r + 1))).symm
        have he_apply : ∀ (s : ℝ) (z : Fin (r + 1) → ℝ), e (s, z) = Fin.snoc z s := by
          intro s z
          ext i
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        let S := {y : Fin (r + 2) → ℝ | StrictMono y ∧ ∀ i, y i ∈ Icc (u i) (v i)}
        have hS_meas : MeasurableSet S := measurableSet_strictMono_mem_Icc u v
        let A := {z : Fin (r + 1) → ℝ |
          StrictMono z ∧ ∀ i : Fin (r + 1), z i ∈ Icc (u i.castSucc) (v i.castSucc)}
        have hA_meas : MeasurableSet A :=
          measurableSet_strictMono_mem_Icc (u ∘ Fin.castSucc) (v ∘ Fin.castSucc)
        have hA_fin : volume A ≠ ⊤ := (volume_strictMono_mem_Icc_lt_top _ _).ne
        have hpre : ∀ s : ℝ, Prod.mk s ⁻¹' (e ⁻¹' S) =
            if s ∈ Icc (u (Fin.last (r + 1))) (v (Fin.last (r + 1))) then
              {z ∈ A | z (Fin.last r) < s}
            else ∅ := by
          intro s
          ext z
          simp only [S, A, mem_preimage, he_apply, mem_ofPred_eq, strictMono_snoc_iff,
            Fin.forall_fin_succ']
          by_cases hs : s ∈ Icc (u (Fin.last (r + 1))) (v (Fin.last (r + 1)))
          · simp only [hs, ↓reduceIte, mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]
            tauto
          · simp only [hs, ↓reduceIte, mem_empty_iff_false, iff_false, Fin.snoc_last]
            tauto
        have hprod : volume S =
            ∫⁻ s in Icc (u (Fin.last (r + 1))) (v (Fin.last (r + 1))),
              volume {z ∈ A | z (Fin.last r) < s} ∂volume := by
          rw [← hmp.measure_preimage hS_meas.nullMeasurableSet,
            Measure.prod_apply (hS_meas.preimage e.measurable)]
          simp_rw [hpre]
          rw [← lintegral_indicator measurableSet_Icc]
          refine lintegral_congr fun s ↦ ?_
          by_cases hs : s ∈ Icc (u (Fin.last (r + 1))) (v (Fin.last (r + 1))) <;> simp [hs]
        have hslice_real : ∀ s ∈ Icc (u (Fin.last (r + 1))) (v (Fin.last (r + 1))),
            volume.real {z ∈ A | z (Fin.last r) < s} = (steckAuxMatrix u v s).det := by
          intro s hs
          have hus : u (Fin.last r).castSucc ≤ s :=
            le_trans (hu (Fin.le_last (Fin.last r).castSucc)) hs.1
          let A_lt := {z ∈ A | z (Fin.last r) < s}
          let A_ge := {z ∈ A | s ≤ z (Fin.last r)}
          have hge_meas : MeasurableSet A_ge :=
            hA_meas.inter (measurableSet_Ici.preimage (measurable_pi_apply (Fin.last r)))
          have hunion : A = A_lt ∪ A_ge := by
            ext z
            simp only [A_lt, A_ge, mem_union, mem_ofPred_eq]
            exact ⟨fun hz ↦ (lt_or_ge (z (Fin.last r)) s).imp (fun h ↦ ⟨hz, h⟩) (fun h ↦ ⟨hz, h⟩),
              fun h ↦ h.elim And.left And.left⟩
          have hdisj : Disjoint A_lt A_ge :=
            disjoint_left.mpr fun z hz1 hz2 ↦ not_lt_of_ge hz2.2 hz1.2
          have hlt_fin : volume A_lt ≠ ⊤ :=
            ne_of_lt (lt_of_le_of_lt (measure_mono fun _ hz ↦ hz.1) (lt_top_iff_ne_top.mpr hA_fin))
          have hge_fin : volume A_ge ≠ ⊤ :=
            ne_of_lt (lt_of_le_of_lt (measure_mono fun _ hz ↦ hz.1) (lt_top_iff_ne_top.mpr hA_fin))
          have hadd : volume.real A = volume.real A_lt + volume.real A_ge := by
            rw [hunion, measureReal_union (h₁ := hlt_fin) (h₂ := hge_fin) hdisj hge_meas]
          have hcs_mono : Monotone (Fin.castSucc : Fin (r + 1) → Fin (r + 2)) :=
            fun a b hab ↦ Fin.castSucc_le_castSucc_iff.mpr hab
          have hvolA : volume.real A =
              (steckMatrix (u ∘ Fin.castSucc) (v ∘ Fin.castSucc)).det :=
            volume_strictMono_mem_Icc_eq_det_aux (hu.comp hcs_mono) (hv.comp hcs_mono)
          have hvolAge : volume.real A_ge =
              (steckMatrix (Fin.snoc (fun p : Fin r ↦ u p.castSucc.castSucc) s)
                (v ∘ Fin.castSucc)).det := by
            change volume.real {z : Fin (r + 1) → ℝ |
              (StrictMono z ∧ ∀ i : Fin (r + 1), z i ∈ Icc (u i.castSucc) (v i.castSucc)) ∧
                s ≤ z (Fin.last r)} = _
            rw [setOf_strictMono_mem_Icc_and_le_last_eq u v hus]
            exact volume_strictMono_mem_Icc_eq_det_aux
              (monotone_snoc_init_castSucc hu hus) (hv.comp hcs_mono)
          rw [det_steckAuxMatrix_eq_sub, ← hvolA, ← hvolAge]
          linarith
        have hmeas_slice : Measurable fun s : ℝ ↦ volume {z ∈ A | z (Fin.last r) < s} :=
          Monotone.measurable fun _ _ hs ↦ measure_mono fun _ hz ↦ ⟨hz.1, lt_of_lt_of_le hz.2 hs⟩
        have hlt_top_ae : ∀ᵐ s ∂volume.restrict (Icc (u (Fin.last (r + 1))) (v (Fin.last (r + 1)))),
            volume {z ∈ A | z (Fin.last r) < s} < ⊤ :=
          Filter.Eventually.of_forall fun s ↦
            lt_of_le_of_lt (measure_mono fun _ hz ↦ hz.1) (lt_top_iff_ne_top.mpr hA_fin)
        change (volume S).toReal = _
        rw [hprod, ← integral_toReal hmeas_slice.aemeasurable hlt_top_ae]
        have hint_congr : ∫ s in Icc (u (Fin.last (r + 1))) (v (Fin.last (r + 1))),
              (volume {z ∈ A | z (Fin.last r) < s}).toReal ∂volume =
            ∫ s in Icc (u (Fin.last (r + 1))) (v (Fin.last (r + 1))),
              (steckAuxMatrix u v s).det ∂volume :=
          setIntegral_congr_fun measurableSet_Icc fun s hs ↦ hslice_real s hs
        rw [hint_congr, MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le huv]
        exact intervalIntegral_det_steckAuxMatrix hv huv
      · push Not at huv
        have hempty : {y : Fin (r + 2) → ℝ | StrictMono y ∧ ∀ i, y i ∈ Icc (u i) (v i)} = ∅ := by
          ext y
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro _ hy
          have hlast := hy (Fin.last (r + 1))
          linarith [hlast.1, hlast.2]
        rw [hempty, measureReal_empty, det_steckMatrix_eq_zero_of_last_le hv (le_of_lt huv)]

/-- **Steck's determinantal volume formula** (general two-sided form): for any monotone lower and
upper threshold vectors `u, v : Fin n → ℝ`, the Lebesgue volume of the strictly increasing region
`{y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Set.Icc (u i) (v i)}` equals `(steckMatrix u v).det`. -/
theorem volume_strictMono_mem_Icc_eq_det_steckMatrix {n : ℕ} {u v : Fin n → ℝ}
    (hu : Monotone u) (hv : Monotone v) :
    volume.real {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Icc (u i) (v i)} =
      (steckMatrix u v).det :=
  volume_strictMono_mem_Icc_eq_det_aux hu hv

/-- Extended-nonnegative-real Lebesgue volume version of Steck's determinantal theorem. -/
theorem volume_strictMono_mem_Icc {n : ℕ} {u v : Fin n → ℝ}
    (hu : Monotone u) (hv : Monotone v) :
    volume {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Icc (u i) (v i)} =
      ENNReal.ofReal (steckMatrix u v).det := by
  rw [← volume_strictMono_mem_Icc_eq_det_steckMatrix hu hv, Measure.real,
    ENNReal.ofReal_toReal (volume_strictMono_mem_Icc_lt_top u v).ne]

/-- For monotone threshold vectors `u, v : Fin n → ℝ`, `(steckMatrix u v).det` is nonnegative. -/
theorem det_steckMatrix_nonneg {n : ℕ} {u v : Fin n → ℝ}
    (hu : Monotone u) (hv : Monotone v) :
    0 ≤ (steckMatrix u v).det := by
  rw [← volume_strictMono_mem_Icc_eq_det_steckMatrix hu hv]
  exact measureReal_nonneg

private lemma volume_coord_eq_zero : ∀ {n : ℕ} (i : Fin n) (c : ℝ),
    volume {y : Fin n → ℝ | y i = c} = 0
  | 0, i, _ => Fin.elim0 i
  | m + 1, i, c => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
      have hmp : MeasurePreserving e volume (volume.prod volume) :=
        MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
      have hpre : {y : Fin (m + 1) → ℝ | y i = c} = e ⁻¹' ({c} ×ˢ univ) := by
        ext y
        simp [e, MeasurableEquiv.piFinSuccAbove_apply]
      have hmeas_prod : NullMeasurableSet ({c} ×ˢ (univ : Set (Fin m → ℝ))) (volume.prod volume) :=
        ((measurableSet_singleton c).prod MeasurableSet.univ).nullMeasurableSet
      rw [hpre, hmp.measure_preimage hmeas_prod, Measure.prod_prod, Real.volume_singleton,
        zero_mul]

private lemma volume_strictMono_boundary_eq_zero {n : ℕ} (u v : Fin n → ℝ) :
    volume ({y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Icc (u i) (v i)} \
        {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (u i) (v i)}) = 0 := by
  have hsub : {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Icc (u i) (v i)} \
        {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (u i) (v i)} ⊆
      ⋃ i : Fin n, ({y : Fin n → ℝ | y i = u i} ∪ {y : Fin n → ℝ | y i = v i}) := by
    intro y ⟨⟨hy_mono, hy_cc⟩, hy_not_oo⟩
    by_contra hnot
    apply hy_not_oo
    refine ⟨hy_mono, fun i ↦ ?_⟩
    simp only [mem_iUnion, mem_union, mem_ofPred_eq, not_exists, not_or] at hnot
    exact ⟨lt_of_le_of_ne (hy_cc i).1 (Ne.symm (hnot i).1),
      lt_of_le_of_ne (hy_cc i).2 (hnot i).2⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  exact measure_union_null (volume_coord_eq_zero i (u i)) (volume_coord_eq_zero i (v i))

/-- Open-interval version of Steck's determinantal volume formula. -/
theorem volume_strictMono_mem_Ioo_eq_det_steckMatrix {n : ℕ} {u v : Fin n → ℝ}
    (hu : Monotone u) (hv : Monotone v) :
    volume.real {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (u i) (v i)} =
      (steckMatrix u v).det := by
  rw [← volume_strictMono_mem_Icc_eq_det_steckMatrix hu hv]
  have hsub : {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (u i) (v i)} ⊆
      {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Icc (u i) (v i)} :=
    fun y hy ↦ ⟨hy.1, fun i ↦ Ioo_subset_Icc_self (hy.2 i)⟩
  have hae : ({y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (u i) (v i)} : Set (Fin n → ℝ))
      =ᵐ[volume] {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Icc (u i) (v i)} := by
    rw [ae_eq_set]
    exact ⟨by rw [sdiff_eq_empty.mpr hsub, measure_empty], volume_strictMono_boundary_eq_zero u v⟩
  exact measureReal_congr hae

/-- Left-open, right-closed interval version of Steck's determinantal volume formula. -/
theorem volume_strictMono_mem_Ioc_eq_det_steckMatrix {n : ℕ} {u v : Fin n → ℝ}
    (hu : Monotone u) (hv : Monotone v) :
    volume.real {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioc (u i) (v i)} =
      (steckMatrix u v).det := by
  have h1 : {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioc (u i) (v i)} ⊆
      {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Icc (u i) (v i)} :=
    fun y hy ↦ ⟨hy.1, fun i ↦ Ioc_subset_Icc_self (hy.2 i)⟩
  have h2 : {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (u i) (v i)} ⊆
      {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioc (u i) (v i)} :=
    fun y hy ↦ ⟨hy.1, fun i ↦ Ioo_subset_Ioc_self (hy.2 i)⟩
  apply le_antisymm
  · rw [← volume_strictMono_mem_Icc_eq_det_steckMatrix hu hv]
    exact measureReal_mono h1 (volume_strictMono_mem_Icc_lt_top u v).ne
  · rw [← volume_strictMono_mem_Ioo_eq_det_steckMatrix hu hv]
    exact measureReal_mono h2 (lt_of_le_of_lt (measure_mono h1)
      (volume_strictMono_mem_Icc_lt_top u v)).ne

/-- Left-closed, right-open interval version of Steck's determinantal volume formula. -/
theorem volume_strictMono_mem_Ico_eq_det_steckMatrix {n : ℕ} {u v : Fin n → ℝ}
    (hu : Monotone u) (hv : Monotone v) :
    volume.real {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ico (u i) (v i)} =
      (steckMatrix u v).det := by
  have h1 : {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ico (u i) (v i)} ⊆
      {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Icc (u i) (v i)} :=
    fun y hy ↦ ⟨hy.1, fun i ↦ Ico_subset_Icc_self (hy.2 i)⟩
  have h2 : {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (u i) (v i)} ⊆
      {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ico (u i) (v i)} :=
    fun y hy ↦ ⟨hy.1, fun i ↦ Ioo_subset_Ico_self (hy.2 i)⟩
  apply le_antisymm
  · rw [← volume_strictMono_mem_Icc_eq_det_steckMatrix hu hv]
    exact measureReal_mono h1 (volume_strictMono_mem_Icc_lt_top u v).ne
  · rw [← volume_strictMono_mem_Ioo_eq_det_steckMatrix hu hv]
    exact measureReal_mono h2 (lt_of_le_of_lt (measure_mono h1)
      (volume_strictMono_mem_Icc_lt_top u v)).ne

/-! ### 4. Rectangle Probabilities for Unit-Uniform Order Statistics and Rank Chambers -/

/-- Restricted to a single strict rank chamber `{x : Fin n → ℝ | StrictMono (x ∘ ⇑σ)}`, the
order-statistic map pushes the product unit-uniform measure forward to Lebesgue measure restricted
to the strictly increasing open unit cube `{y | StrictMono y ∧ ∀ i, y i ∈ Set.Ioo 0 1}` (without
the `n!` multiplicity summed over all chambers). -/
theorem map_orderStatistics_restrict_strictMono_comp (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).restrict
        {x : Fin n → ℝ | StrictMono (x ∘ ⇑σ)}).map (fun x i ↦ orderStatistic i x) =
      volume.restrict {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1} := by
  let ρ := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1
  let S : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ orderStatistic i x
  let C : Set (Fin n → ℝ) := {x : Fin n → ℝ | StrictMono (x ∘ ⇑σ)}
  have hmono : MeasurableSet {x : Fin n → ℝ | StrictMono x} := measurableSet_setOf_strictMono
  have hC : MeasurableSet C :=
    hmono.preimage (Measurable.of_eval fun i ↦ measurable_pi_apply (σ i))
  have hperm : MeasurePreserving (fun x : Fin n → ℝ ↦ x ∘ ⇑σ) ρ ρ := by
    convert measurePreserving_piCongrLeft (fun _ : Fin n ↦ uniformMeasure 0 1) σ.symm using 1
    funext x i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hmap_chamber : (ρ.restrict C).map S = ρ.restrict {x | StrictMono x} := by
    conv_rhs => rw [← hperm.map_eq, Measure.restrict_map hperm.measurable hmono]
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem hC] with x hx
    funext i
    simp only [S, orderStatistic_def]
    exact congrFun (Tuple.unique_monotone (Tuple.monotone_sort x) hx.monotone) i
  have hunit : uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
    rw [uniformMeasure_eq_smul]
    norm_num
    exact restrict_Ioo_eq_restrict_Ioc.symm
  have hprod : ρ = volume.restrict (univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1) := by
    simp only [ρ, hunit]
    exact (Measure.restrict_pi_pi _ _).symm
  have hsets : {y : Fin n → ℝ | StrictMono y} ∩ (univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1) =
      {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1} := by
    ext y; simp
  rw [hmap_chamber, hprod,
    Measure.restrict_restrict' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo), hsets]

private lemma volume_strictMono_mem_Ioo_zero_one_inter_eq_det {n : ℕ} {u v : Fin n → ℝ}
    (hu : Monotone u) (hv : Monotone v) (hu0 : ∀ i, 0 ≤ u i) (hv1 : ∀ i, v i ≤ 1)
    {I : Fin n → Set ℝ} (hsub_oo : ∀ i, Ioo (u i) (v i) ⊆ I i)
    (hsub_cc : ∀ i, I i ⊆ Icc (u i) (v i)) :
    volume.real ({y : Fin n → ℝ | ∀ i, y i ∈ I i} ∩
        {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1}) =
      (steckMatrix u v).det := by
  let E := {y : Fin n → ℝ | ∀ i, y i ∈ I i} ∩
    {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1}
  change volume.real E = _
  have hupper : E ⊆ {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Icc (u i) (v i)} :=
    fun y ⟨hyI, hyS, _⟩ ↦ ⟨hyS, fun i ↦ hsub_cc i (hyI i)⟩
  have hlower : {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (u i) (v i)} ⊆ E := by
    intro y ⟨hyS, hyoo⟩
    refine ⟨fun i ↦ hsub_oo i (hyoo i), hyS, fun i ↦ ?_⟩
    exact ⟨lt_of_le_of_lt (hu0 i) (hyoo i).1, lt_of_lt_of_le (hyoo i).2 (hv1 i)⟩
  apply le_antisymm
  · rw [← volume_strictMono_mem_Icc_eq_det_steckMatrix hu hv]
    exact measureReal_mono hupper (volume_strictMono_mem_Icc_lt_top u v).ne
  · rw [← volume_strictMono_mem_Ioo_eq_det_steckMatrix hu hv]
    exact measureReal_mono hlower
      (lt_of_le_of_lt (measure_mono hupper) (volume_strictMono_mem_Icc_lt_top u v)).ne

private lemma measurable_orderStatistics_tuple (n : ℕ) :
    Measurable (fun x : Fin n → ℝ ↦ fun i : Fin n ↦ orderStatistic i x) :=
  Measurable.of_eval fun i ↦ measurable_orderStatistic i

/-- On a single strict rank chamber `{x | StrictMono (x ∘ ⇑σ)}`, the unit-uniform probability that
every order statistic lies in `[u i, v i]` equals `(steckMatrix u v).det`. -/
theorem measureReal_strictMono_comp_and_orderStatistics_mem_Icc_eq_det_steckMatrix
    {n : ℕ} (σ : Equiv.Perm (Fin n)) {u v : Fin n → ℝ}
    (hu : Monotone u) (hv : Monotone v) (hu0 : ∀ i, 0 ≤ u i) (hv1 : ∀ i, v i ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).real
        {x : Fin n → ℝ | StrictMono (x ∘ ⇑σ) ∧
          ∀ i, orderStatistic i x ∈ Icc (u i) (v i)} =
      (steckMatrix u v).det := by
  let C : Set (Fin n → ℝ) := {x : Fin n → ℝ | StrictMono (x ∘ ⇑σ)}
  let B : Set (Fin n → ℝ) := {y : Fin n → ℝ | ∀ i, y i ∈ Icc (u i) (v i)}
  have hB : MeasurableSet B := by
    have heq : B = ⋂ i : Fin n, (fun y : Fin n → ℝ ↦ y i) ⁻¹' Icc (u i) (v i) := by ext y; simp [B]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Icc.preimage (measurable_pi_apply i)
  have hevent : {x : Fin n → ℝ | StrictMono (x ∘ ⇑σ) ∧ ∀ i, orderStatistic i x ∈ Icc (u i) (v i)} =
      ((fun x i ↦ orderStatistic i x) ⁻¹' B) ∩ C := by
    ext x; simp [B, C, and_comm]
  rw [hevent, Measure.real, ← Measure.restrict_apply ((measurable_orderStatistics_tuple n) hB),
    ← Measure.map_apply (measurable_orderStatistics_tuple n) hB,
    map_orderStatistics_restrict_strictMono_comp, Measure.restrict_apply hB, ← Measure.real]
  exact volume_strictMono_mem_Ioo_zero_one_inter_eq_det hu hv hu0 hv1
    (fun _ ↦ Ioo_subset_Icc_self) (fun _ ↦ Subset.rfl)

private lemma measureReal_orderStatistics_mem_eq_det_aux {n : ℕ} {u v : Fin n → ℝ}
    (hu : Monotone u) (hv : Monotone v) (hu0 : ∀ i, 0 ≤ u i) (hv1 : ∀ i, v i ≤ 1)
    {I : Fin n → Set ℝ} (hI_meas : ∀ i, MeasurableSet (I i))
    (hsub_oo : ∀ i, Ioo (u i) (v i) ⊆ I i) (hsub_cc : ∀ i, I i ⊆ Icc (u i) (v i)) :
    (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).real
        {x : Fin n → ℝ | ∀ i, orderStatistic i x ∈ I i} =
      (n.factorial : ℝ) * (steckMatrix u v).det := by
  let B : Set (Fin n → ℝ) := {y : Fin n → ℝ | ∀ i, y i ∈ I i}
  have hB : MeasurableSet B := by
    have heq : B = ⋂ i : Fin n, (fun y : Fin n → ℝ ↦ y i) ⁻¹' I i := by ext y; simp [B]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ (hI_meas i).preimage (measurable_pi_apply i)
  have hmap := congrArg (fun μ : Measure (Fin n → ℝ) ↦ (μ B).toReal)
    (map_orderStatistics_pi_uniformMeasure n)
  rw [Measure.map_apply (measurable_orderStatistics_tuple n) hB] at hmap
  change ((Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1)
    ((fun x i ↦ orderStatistic i x) ⁻¹' B)).toReal = _
  rw [hmap, withDensity_indicator (measurableSet_strictMono_mem_Ioo n 0 1), withDensity_const,
    smul_apply, Measure.restrict_apply hB, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast]
  congr 1
  exact volume_strictMono_mem_Ioo_zero_one_inter_eq_det hu hv hu0 hv1 hsub_oo hsub_cc

/-- **Steck's determinantal theorem** (general two-sided closed-interval form): for monotone vectors
`u, v : Fin n → ℝ` with `0 ≤ u i` and `v i ≤ 1`, the probability under `n` independent unit-uniform
coordinates that `orderStatistic i x ∈ [u i, v i]` for every `i` equals
`n! * (steckMatrix u v).det`. -/
theorem measureReal_orderStatistics_mem_Icc_eq_det_steckMatrix {n : ℕ} {u v : Fin n → ℝ}
    (hu : Monotone u) (hv : Monotone v) (hu0 : ∀ i, 0 ≤ u i) (hv1 : ∀ i, v i ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).real
        {x : Fin n → ℝ | ∀ i, orderStatistic i x ∈ Icc (u i) (v i)} =
      (n.factorial : ℝ) * (steckMatrix u v).det :=
  measureReal_orderStatistics_mem_eq_det_aux hu hv hu0 hv1
    (fun _ ↦ measurableSet_Icc) (fun _ ↦ Ioo_subset_Icc_self) (fun _ ↦ Subset.rfl)

/-- Open-interval version of Steck's two-sided determinantal probability formula. -/
theorem measureReal_orderStatistics_mem_Ioo_eq_det_steckMatrix {n : ℕ} {u v : Fin n → ℝ}
    (hu : Monotone u) (hv : Monotone v) (hu0 : ∀ i, 0 ≤ u i) (hv1 : ∀ i, v i ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).real
        {x : Fin n → ℝ | ∀ i, orderStatistic i x ∈ Ioo (u i) (v i)} =
      (n.factorial : ℝ) * (steckMatrix u v).det :=
  measureReal_orderStatistics_mem_eq_det_aux hu hv hu0 hv1
    (fun _ ↦ measurableSet_Ioo) (fun _ ↦ Subset.rfl) (fun _ ↦ Ioo_subset_Icc_self)

/-- Left-open, right-closed interval version of Steck's two-sided determinantal probability
formula. -/
theorem measureReal_orderStatistics_mem_Ioc_eq_det_steckMatrix {n : ℕ} {u v : Fin n → ℝ}
    (hu : Monotone u) (hv : Monotone v) (hu0 : ∀ i, 0 ≤ u i) (hv1 : ∀ i, v i ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).real
        {x : Fin n → ℝ | ∀ i, orderStatistic i x ∈ Ioc (u i) (v i)} =
      (n.factorial : ℝ) * (steckMatrix u v).det :=
  measureReal_orderStatistics_mem_eq_det_aux hu hv hu0 hv1
    (fun _ ↦ measurableSet_Ioc) (fun _ ↦ Ioo_subset_Ioc_self) (fun _ ↦ Ioc_subset_Icc_self)

/-- Left-closed, right-open interval version of Steck's two-sided determinantal probability
formula. -/
theorem measureReal_orderStatistics_mem_Ico_eq_det_steckMatrix {n : ℕ} {u v : Fin n → ℝ}
    (hu : Monotone u) (hv : Monotone v) (hu0 : ∀ i, 0 ≤ u i) (hv1 : ∀ i, v i ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).real
        {x : Fin n → ℝ | ∀ i, orderStatistic i x ∈ Ico (u i) (v i)} =
      (n.factorial : ℝ) * (steckMatrix u v).det :=
  measureReal_orderStatistics_mem_eq_det_aux hu hv hu0 hv1
    (fun _ ↦ measurableSet_Ico) (fun _ ↦ Ioo_subset_Ico_self) (fun _ ↦ Ico_subset_Icc_self)

/-- Sample-space `HasLaw` version of Steck's two-sided determinantal theorem for an independent
family `X : Fin n → Ω → ℝ` of unit-uniform random variables. -/
theorem measureReal_iid_orderStatistics_mem_Icc_eq_det_steckMatrix
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P)
    {u v : Fin n → ℝ} (hu : Monotone u) (hv : Monotone v)
    (hu0 : ∀ i, 0 ≤ u i) (hv1 : ∀ i, v i ≤ 1) :
    P.real {ω | ∀ i, orderStatistic i (fun j ↦ X j ω) ∈ Icc (u i) (v i)} =
      (n.factorial : ℝ) * (steckMatrix u v).det := by
  have hpi : HasLaw (fun ω j ↦ X j ω) (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) P :=
    hindep.hasLaw_pi hlaw
  let E : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∀ i, orderStatistic i x ∈ Icc (u i) (v i)}
  have hE : MeasurableSet E := by
    have heq : E = ⋂ i : Fin n, (fun x : Fin n → ℝ ↦ orderStatistic i x) ⁻¹' Icc (u i) (v i) := by
      ext x; simp [E]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Icc.preimage (measurable_orderStatistic i)
  change P.real ((fun ω j ↦ X j ω) ⁻¹' E) = _
  rw [Measure.real, ← Measure.map_apply_of_aemeasurable hpi.aemeasurable hE, hpi.map_eq,
    ← Measure.real]
  exact measureReal_orderStatistics_mem_Icc_eq_det_steckMatrix hu hv hu0 hv1

/-! ### 5. One-Sided Upper-Tail Specialization (`steckUpperMatrix`) -/

/-- For any antitone nonnegative gap vector `a : Fin n → ℝ`, `(steckUpperMatrix a).det` is
nonnegative. -/
theorem det_steckUpperMatrix_nonneg {n : ℕ} {a : Fin n → ℝ}
    (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i) :
    0 ≤ (steckUpperMatrix a).det := by
  have heq : steckUpperMatrix a = steckMatrix (fun i ↦ -a i) (fun _ ↦ 0) := by
    rw [steckMatrix_const_right (fun i ↦ -a i) 0 (fun i ↦ neg_nonpos.mpr (ha0 i))]
    congr 1
    ext i
    ring
  rw [heq]
  exact det_steckMatrix_nonneg (fun i j hij ↦ neg_le_neg (ha hij)) monotone_const

/-- Lebesgue volume of the one-sided upper-tail ordered simplex
`{y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Set.Ioo 0 1 ∧ ℓ i ≤ y i}` in terms of
`steckUpperMatrix (fun i ↦ 1 - ℓ i)`. -/
theorem volume_strictMono_mem_Ioo_and_ge_eq_det_steckUpperMatrix {n : ℕ} {ℓ : Fin n → ℝ}
    (hℓ : Monotone ℓ) (hℓ0 : ∀ i, 0 ≤ ℓ i) (hℓ1 : ∀ i, ℓ i ≤ 1) :
    volume.real {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1 ∧ ℓ i ≤ y i} =
      (steckUpperMatrix (fun i ↦ 1 - ℓ i)).det := by
  rw [← steckMatrix_const_one ℓ hℓ1]
  have heq : {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1 ∧ ℓ i ≤ y i} =
      {y : Fin n → ℝ | ∀ i, y i ∈ Ico (ℓ i) 1} ∩
        {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1} := by
    ext y
    simp only [mem_ofPred_eq, mem_inter_iff, mem_Ioo, mem_Ico]
    exact ⟨fun ⟨hs, h⟩ ↦ ⟨fun i ↦ ⟨(h i).2, (h i).1.2⟩, hs, fun i ↦ (h i).1⟩,
      fun ⟨h1, hs, h2⟩ ↦ ⟨hs, fun i ↦ ⟨h2 i, (h1 i).1⟩⟩⟩
  rw [heq]
  exact volume_strictMono_mem_Ioo_zero_one_inter_eq_det hℓ monotone_const hℓ0 (fun _ ↦ le_rfl)
    (fun _ ↦ Ioo_subset_Ico_self) (fun _ ↦ Ico_subset_Icc_self)

private lemma ae_all_mem_Ioo_pi_uniformMeasure (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1), ∀ i : Fin n, x i ∈ Ioo (0 : ℝ) 1 := by
  have hunit : uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
    rw [uniformMeasure_eq_smul]
    norm_num
    exact restrict_Ioo_eq_restrict_Ioc.symm
  have hprod : (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) =
      volume.restrict (univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1) := by
    simp_rw [hunit]
    exact (Measure.restrict_pi_pi _ _).symm
  rw [hprod]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ : Fin n ↦ measurableSet_Ioo)]
    with x hx i
  exact hx i (mem_univ i)

/-- **Steck's one-sided upper-tail determinantal theorem**: for a monotone lower-threshold vector
`ℓ : Fin n → ℝ` in `[0, 1]`, the probability under `n` independent unit-uniform coordinates that
`ℓ i ≤ orderStatistic i x` for every `i` equals `n! * (steckUpperMatrix (fun i ↦ 1 - ℓ i)).det`. -/
theorem measureReal_orderStatistics_ge_eq_det_steckUpperMatrix {n : ℕ} {ℓ : Fin n → ℝ}
    (hℓ : Monotone ℓ) (hℓ0 : ∀ i, 0 ≤ ℓ i) (hℓ1 : ∀ i, ℓ i ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).real
        {x : Fin n → ℝ | ∀ i, ℓ i ≤ orderStatistic i x} =
      (n.factorial : ℝ) * (steckUpperMatrix (fun i ↦ 1 - ℓ i)).det := by
  rw [← steckMatrix_const_one ℓ hℓ1,
    ← measureReal_orderStatistics_mem_Icc_eq_det_steckMatrix hℓ monotone_const hℓ0 (fun _ ↦ le_rfl)]
  apply measureReal_congr
  filter_upwards [ae_all_mem_Ioo_pi_uniformMeasure n] with x hx
  simp only [mem_Icc]
  refine ⟨fun h i ↦ ⟨h i, ?_⟩, fun h i ↦ (h i).1⟩
  rw [orderStatistic_def]
  exact le_of_lt (hx (Tuple.sort x i)).2

/-- Strict-inequality version of Steck's one-sided upper-tail determinantal theorem. -/
theorem measureReal_orderStatistics_gt_eq_det_steckUpperMatrix {n : ℕ} {ℓ : Fin n → ℝ}
    (hℓ : Monotone ℓ) (hℓ0 : ∀ i, 0 ≤ ℓ i) (hℓ1 : ∀ i, ℓ i ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).real
        {x : Fin n → ℝ | ∀ i, ℓ i < orderStatistic i x} =
      (n.factorial : ℝ) * (steckUpperMatrix (fun i ↦ 1 - ℓ i)).det := by
  rw [← steckMatrix_const_one ℓ hℓ1,
    ← measureReal_orderStatistics_mem_Ioo_eq_det_steckMatrix hℓ monotone_const hℓ0 (fun _ ↦ le_rfl)]
  apply measureReal_congr
  filter_upwards [ae_all_mem_Ioo_pi_uniformMeasure n] with x hx
  simp only [mem_Ioo]
  refine ⟨fun h i ↦ ⟨h i, ?_⟩, fun h i ↦ (h i).1⟩
  rw [orderStatistic_def]
  exact (hx (Tuple.sort x i)).2

/-- Single rank-chamber version of Steck's one-sided upper-tail determinantal theorem: for any
permutation `σ : Equiv.Perm (Fin n)` and monotone `ℓ : Fin n → ℝ` in `[0, 1]`, the joint
unit-uniform probability of the relative-order event `StrictMono (x ∘ ⇑σ)` together with the lower
threshold bounds `∀ i, ℓ i ≤ orderStatistic i x` equals
`(steckUpperMatrix (fun i ↦ 1 - ℓ i)).det`. -/
theorem measureReal_strictMono_comp_and_orderStatistics_ge_eq_det_steckUpperMatrix
    {n : ℕ} (σ : Equiv.Perm (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : Monotone ℓ) (hℓ0 : ∀ i, 0 ≤ ℓ i) (hℓ1 : ∀ i, ℓ i ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).real
        {x : Fin n → ℝ | StrictMono (x ∘ ⇑σ) ∧ ∀ i, ℓ i ≤ orderStatistic i x} =
      (steckUpperMatrix (fun i ↦ 1 - ℓ i)).det := by
  rw [← steckMatrix_const_one ℓ hℓ1,
    ← measureReal_strictMono_comp_and_orderStatistics_mem_Icc_eq_det_steckMatrix
        σ hℓ monotone_const hℓ0 (fun _ ↦ le_rfl)]
  apply measureReal_congr
  filter_upwards [ae_all_mem_Ioo_pi_uniformMeasure n] with x hx
  simp only [mem_Icc]
  refine ⟨fun ⟨hs, h⟩ ↦ ⟨hs, fun i ↦ ⟨h i, ?_⟩⟩, fun ⟨hs, h⟩ ↦ ⟨hs, fun i ↦ (h i).1⟩⟩
  rw [orderStatistic_def]
  exact le_of_lt (hx (Tuple.sort x i)).2

/-- Strict-inequality single rank-chamber version of Steck's one-sided upper-tail determinantal
theorem. -/
theorem measureReal_strictMono_comp_and_orderStatistics_gt_eq_det_steckUpperMatrix
    {n : ℕ} (σ : Equiv.Perm (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : Monotone ℓ) (hℓ0 : ∀ i, 0 ≤ ℓ i) (hℓ1 : ∀ i, ℓ i ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).real
        {x : Fin n → ℝ | StrictMono (x ∘ ⇑σ) ∧ ∀ i, ℓ i < orderStatistic i x} =
      (steckUpperMatrix (fun i ↦ 1 - ℓ i)).det := by
  let ρ := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1
  let C : Set (Fin n → ℝ) := {x : Fin n → ℝ | StrictMono (x ∘ ⇑σ)}
  let B : Set (Fin n → ℝ) := {y : Fin n → ℝ | ∀ i, y i ∈ Ioo (ℓ i) 1}
  have hB : MeasurableSet B := by
    have heq : B = ⋂ i : Fin n, (fun y : Fin n → ℝ ↦ y i) ⁻¹' Ioo (ℓ i) 1 := by ext y; simp [B]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Ioo.preimage (measurable_pi_apply i)
  have hae : ({x : Fin n → ℝ | StrictMono (x ∘ ⇑σ) ∧ ∀ i, ℓ i < orderStatistic i x} :
      Set (Fin n → ℝ)) =ᵐ[ρ] (((fun x i ↦ orderStatistic i x) ⁻¹' B) ∩ C) := by
    filter_upwards [ae_all_mem_Ioo_pi_uniformMeasure n] with x hx
    simp only [B, C, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioo]
    refine ⟨fun ⟨hs, h⟩ ↦ ⟨fun i ↦ ⟨h i, ?_⟩, hs⟩, fun ⟨h, hs⟩ ↦ ⟨hs, fun i ↦ (h i).1⟩⟩
    rw [orderStatistic_def]
    exact (hx (Tuple.sort x i)).2
  rw [measureReal_congr hae, Measure.real,
    ← Measure.restrict_apply ((measurable_orderStatistics_tuple n) hB),
    ← Measure.map_apply (measurable_orderStatistics_tuple n) hB,
    map_orderStatistics_restrict_strictMono_comp, Measure.restrict_apply hB, ← Measure.real,
    ← steckMatrix_const_one ℓ hℓ1]
  exact volume_strictMono_mem_Ioo_zero_one_inter_eq_det hℓ monotone_const hℓ0 (fun _ ↦ le_rfl)
    (fun _ ↦ Subset.rfl) (fun _ ↦ Ioo_subset_Icc_self)

/-- Sample-space `HasLaw` version of Steck's one-sided upper-tail determinantal theorem for an
independent family `X : Fin n → Ω → ℝ` of unit-uniform random variables. -/
theorem measureReal_iid_orderStatistics_ge_eq_det_steckUpperMatrix
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P)
    {ℓ : Fin n → ℝ} (hℓ : Monotone ℓ) (hℓ0 : ∀ i, 0 ≤ ℓ i) (hℓ1 : ∀ i, ℓ i ≤ 1) :
    P.real {ω | ∀ i, ℓ i ≤ orderStatistic i (fun j ↦ X j ω)} =
      (n.factorial : ℝ) * (steckUpperMatrix (fun i ↦ 1 - ℓ i)).det := by
  have hpi : HasLaw (fun ω j ↦ X j ω) (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) P :=
    hindep.hasLaw_pi hlaw
  let E : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∀ i, ℓ i ≤ orderStatistic i x}
  have hE : MeasurableSet E := by
    have heq : E = ⋂ i : Fin n, (fun x : Fin n → ℝ ↦ orderStatistic i x) ⁻¹' Ici (ℓ i) := by
      ext x; simp [E]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Ici.preimage (measurable_orderStatistic i)
  change P.real ((fun ω j ↦ X j ω) ⁻¹' E) = _
  rw [Measure.real, ← Measure.map_apply_of_aemeasurable hpi.aemeasurable hE, hpi.map_eq,
    ← Measure.real]
  exact measureReal_orderStatistics_ge_eq_det_steckUpperMatrix hℓ hℓ0 hℓ1

/-- Sample-space single rank-chamber version of Steck's one-sided upper-tail determinantal theorem
for an independent family `X : Fin n → Ω → ℝ` of unit-uniform random variables. -/
theorem measureReal_iid_strictMono_comp_and_orderStatistics_ge_eq_det_steckUpperMatrix
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P)
    (σ : Equiv.Perm (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : Monotone ℓ) (hℓ0 : ∀ i, 0 ≤ ℓ i) (hℓ1 : ∀ i, ℓ i ≤ 1) :
    P.real {ω | StrictMono ((fun j ↦ X j ω) ∘ ⇑σ) ∧
        ∀ i, ℓ i ≤ orderStatistic i (fun j ↦ X j ω)} =
      (steckUpperMatrix (fun i ↦ 1 - ℓ i)).det := by
  have hpi : HasLaw (fun ω j ↦ X j ω) (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) P :=
    hindep.hasLaw_pi hlaw
  let E : Set (Fin n → ℝ) :=
    {x : Fin n → ℝ | StrictMono (x ∘ ⇑σ) ∧ ∀ i, ℓ i ≤ orderStatistic i x}
  have hE : MeasurableSet E := by
    have h1 : MeasurableSet {x : Fin n → ℝ | StrictMono (x ∘ ⇑σ)} :=
      measurableSet_setOf_strictMono.preimage (Measurable.of_eval fun i ↦ measurable_pi_apply (σ i))
    have h2 : MeasurableSet {x : Fin n → ℝ | ∀ i, ℓ i ≤ orderStatistic i x} := by
      have heq : {x : Fin n → ℝ | ∀ i, ℓ i ≤ orderStatistic i x} =
          ⋂ i : Fin n, (fun x : Fin n → ℝ ↦ orderStatistic i x) ⁻¹' Ici (ℓ i) := by
        ext x; simp
      rw [heq]
      exact MeasurableSet.iInter fun i ↦ measurableSet_Ici.preimage (measurable_orderStatistic i)
    exact h1.inter h2
  change P.real ((fun ω j ↦ X j ω) ⁻¹' E) = _
  rw [Measure.real, ← Measure.map_apply_of_aemeasurable hpi.aemeasurable hE, hpi.map_eq,
    ← Measure.real]
  exact measureReal_strictMono_comp_and_orderStatistics_ge_eq_det_steckUpperMatrix σ hℓ hℓ0 hℓ1

/-! ### 6. Small-Dimension Closed Forms, Degenerate Vanishing, and Monotonicity Sharpness -/

/-- Closed form of `(steckMatrix u v).det` for `n = 0`. -/
theorem det_steckMatrix_zero (u v : Fin 0 → ℝ) : (steckMatrix u v).det = 1 :=
  Matrix.det_fin_zero

/-- Closed form of `(steckUpperMatrix a).det` for `n = 0`. -/
theorem det_steckUpperMatrix_zero (a : Fin 0 → ℝ) : (steckUpperMatrix a).det = 1 :=
  Matrix.det_fin_zero

/-- Closed form of `(steckMatrix u v).det` for `n = 1`. -/
theorem det_steckMatrix_one (u v : Fin 1 → ℝ) :
    (steckMatrix u v).det = max (v 0 - u 0) 0 := by
  simp [Matrix.det_unique]

/-- Closed form of `(steckUpperMatrix a).det` for `n = 1`. -/
theorem det_steckUpperMatrix_one (a : Fin 1 → ℝ) :
    (steckUpperMatrix a).det = a 0 := by
  simp [Matrix.det_unique]

/-- Closed form of `(steckMatrix u v).det` for `n = 2`. -/
theorem det_steckMatrix_two (u v : Fin 2 → ℝ) :
    (steckMatrix u v).det =
      max (v 0 - u 0) 0 * max (v 1 - u 1) 0 - max (v 0 - u 1) 0 ^ 2 / 2 := by
  rw [Matrix.det_fin_two]
  simp only [steckMatrix_apply, Fin.val_zero, Fin.val_one]
  norm_num

/-- Closed form of `(steckUpperMatrix a).det` for `n = 2`. -/
theorem det_steckUpperMatrix_two (a : Fin 2 → ℝ) :
    (steckUpperMatrix a).det = a 0 * a 1 - a 1 ^ 2 / 2 := by
  rw [Matrix.det_fin_two]
  simp only [steckUpperMatrix_apply, Fin.val_zero, Fin.val_one]
  norm_num

/-- Whenever `u` and `v` are monotone and some coordinate interval degenerates (`v i ≤ u i`),
`(steckMatrix u v).det = 0`. -/
theorem det_steckMatrix_eq_zero_of_le {n : ℕ} {u v : Fin n → ℝ}
    (hu : Monotone u) (hv : Monotone v) (hdeg : ∃ i, v i ≤ u i) :
    (steckMatrix u v).det = 0 := by
  rcases hdeg with ⟨i₀, hi₀⟩
  rw [← volume_strictMono_mem_Icc_eq_det_steckMatrix hu hv]
  have hsub : {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Icc (u i) (v i)} ⊆
      {y : Fin n → ℝ | y i₀ = u i₀} := by
    intro y ⟨_, hy⟩
    exact le_antisymm (le_trans (hy i₀).2 hi₀) (hy i₀).1
  rw [Measure.real, measure_mono_null hsub (volume_coord_eq_zero i₀ (u i₀)), ENNReal.toReal_zero]

/-- Sharpness of `Monotone u`: there exist threshold vectors `u, v : Fin 2 → ℝ` in `[0, 1]` with
`u ≤ v` and `Monotone v` (failing `Monotone u`) for which `(steckMatrix u v).det < 0`, so
`(steckMatrix u v).det` cannot equal any measure or volume. -/
theorem exists_not_monotone_left_det_steckMatrix_lt_zero :
    ∃ u v : Fin 2 → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ v i ∧ v i ≤ 1) ∧ Monotone v ∧ ¬ Monotone u ∧
      (steckMatrix u v).det < 0 := by
  refine ⟨![4 / 5, 1 / 5], ![1, 1], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro i j _
    fin_cases i <;> fin_cases j <;> norm_num
  · intro hmono
    have h01 : (4 / 5 : ℝ) ≤ 1 / 5 := hmono (by decide : (0 : Fin 2) ≤ 1)
    norm_num at h01
  · rw [det_steckMatrix_two]
    norm_num

/-- Sharpness of `Monotone v`: there exist threshold vectors `u, v : Fin 2 → ℝ` in `[0, 1]` with
`u ≤ v` and `Monotone u` (failing `Monotone v`) for which `(steckMatrix u v).det < 0`, so
`(steckMatrix u v).det` cannot equal any measure or volume. -/
theorem exists_not_monotone_right_det_steckMatrix_lt_zero :
    ∃ u v : Fin 2 → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ v i ∧ v i ≤ 1) ∧ Monotone u ∧ ¬ Monotone v ∧
      (steckMatrix u v).det < 0 := by
  refine ⟨![0, 0], ![4 / 5, 1 / 5], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro i j _
    fin_cases i <;> fin_cases j <;> norm_num
  · intro hmono
    have h01 : (4 / 5 : ℝ) ≤ 1 / 5 := hmono (by decide : (0 : Fin 2) ≤ 1)
    norm_num at h01
  · rw [det_steckMatrix_two]
    norm_num

end ProbabilityTheory
