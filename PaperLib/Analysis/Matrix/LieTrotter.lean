/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SchattenNorm

import PaperLib.Analysis.Matrix.Loewner.PowerConvexity
import PaperLib.Analysis.Matrix.SchattenDuhamel
import PaperLib.Analysis.Matrix.MatrixPinching.WordTrace
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Matrix Lie–Trotter Product Formula, Rotfel'd Trace Inequality, and Schatten Power-Hölder Bound

This module establishes three foundational matrix analysis inequalities over `RCLike` fields `𝕜`
under standard Lean axioms:

1. **Matrix Lie–Trotter product formula**: quantitative `O(1 / N²)` single-step and `O(1 / N)`
   iterated bounds under the `ℓ²` operator norm (`Matrix.Norms.L2Operator`), yielding convergence
   of `(∏ A ∈ L, exp (A / N)) ^ N` to `exp (∑ A ∈ L, A)` for arbitrary lists `L` and two-matrix
   products `(exp (A / N) * exp (B / N)) ^ N → exp (A + B)`.
2. **Rotfel'd–McCarthy trace and Schatten `p`-subadditivity inequalities**: for `p ∈ (0, 1]` and
   positive semidefinite matrices `A, B`, `re Tr((A + B)^p) ≤ re Tr(A^p) + re Tr(B^p)`, extended
   to finite sums and `Matrix.schattenNorm p`.
3. **Schatten power-Hölder bound**: for `p > 0` (in particular `p ≥ 1`) and `k ≥ 1`,
   `‖X ^ k‖_p ≤ ‖X‖_{kp} ^ k`.

## Main results

- `PaperLib.Matrix.norm_list_prod_exp_sub_exp_sum_le`,
  `PaperLib.Matrix.norm_pow_list_prod_exp_div_sub_exp_le`,
  `PaperLib.Matrix.tendsto_pow_list_prod_exp_div`,
  `PaperLib.Matrix.tendsto_pow_exp_div_mul_exp_div`.
- `PaperLib.Matrix.PosDef.re_trace_add_rpow_le`,
  `PaperLib.Matrix.PosSemidef.re_trace_add_rpow_le`,
  `PaperLib.Matrix.PosSemidef.re_trace_sum_rpow_le`,
  `PaperLib.Matrix.PosSemidef.schattenNorm_rpow_eq_re_trace_rpow`,
  `PaperLib.Matrix.PosSemidef.schattenNorm_add_rpow_le`,
  `PaperLib.Matrix.PosSemidef.schattenNorm_sum_rpow_le`.
- `PaperLib.Matrix.schattenNorm_pow_le_of_pos`,
  `PaperLib.Matrix.schattenNorm_pow_le`.

## References

* R. Bhatia, *Matrix Analysis* (1997), Graduate Texts in Mathematics 169, Chapters IV & IX, ISBN
  978-0-387-94846-1.
* B. Simon, *Trace Ideals and Their Applications* (2005), Mathematical Surveys and Monographs 120,
  Chapters 1--2, ISBN 978-0-8218-3581-4.
* R. A. Horn and C. R. Johnson, *Matrix Analysis* (2013), Cambridge University Press, Chapters 5 &
  7, ISBN 978-0-521-54823-6.
-/

public section

noncomputable section

open Filter Set Topology _root_.Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace PaperLib.Matrix

/-! ### Matrix Lie–Trotter Product Formula -/

section LieTrotter

private lemma real_exp_eq_tsum (x : ℝ) :
    Real.exp x = ∑' k : ℕ, (Nat.factorial k : ℝ)⁻¹ * x ^ k := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  simp only [smul_eq_mul]

private lemma real_exp_sub_one_eq_tsum (x : ℝ) :
    Real.exp x - 1 = ∑' k : ℕ, (Nat.factorial (k + 1) : ℝ)⁻¹ * x ^ (k + 1) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa only [smul_eq_mul] using (NormedSpace.hasSum_exp_sub_one (𝕂 := ℝ) x).tsum_eq.symm

private lemma real_exp_sub_one_sub_eq_tsum (x : ℝ) :
    Real.exp x - 1 - x = ∑' k : ℕ, (Nat.factorial (k + 2) : ℝ)⁻¹ * x ^ (k + 2) := by
  have hs : Summable fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ * x ^ k := by
    simpa only [smul_eq_mul] using NormedSpace.expSeries_summable' (𝕂 := ℝ) x
  have hsplit := hs.sum_add_tsum_nat_add 2
  rw [← real_exp_eq_tsum, Finset.sum_range_succ, Finset.sum_range_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, mul_one, one_mul] at hsplit
  linarith

private lemma real_exp_sub_one_sub_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.exp x - 1 - x ≤ Real.exp y - 1 - y := by
  rw [real_exp_sub_one_sub_eq_tsum, real_exp_sub_one_sub_eq_tsum]
  have hs (z : ℝ) : Summable fun k : ℕ ↦ (Nat.factorial (k + 2) : ℝ)⁻¹ * z ^ (k + 2) := by
    simpa only [smul_eq_mul] using
      (summable_nat_add_iff 2).mpr (NormedSpace.expSeries_summable' (𝕂 := ℝ) z)
  refine (hs x).tsum_le_tsum (fun k ↦ ?_) (hs y)
  gcongr

private lemma real_exp_sub_one_sub_le {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - 1 - x ≤ (x ^ 2 / 2) * Real.exp x := by
  rw [real_exp_sub_one_sub_eq_tsum, real_exp_eq_tsum, ← tsum_mul_left]
  have hs1 : Summable fun k : ℕ ↦ (Nat.factorial (k + 2) : ℝ)⁻¹ * x ^ (k + 2) := by
    simpa only [smul_eq_mul] using
      (summable_nat_add_iff 2).mpr (NormedSpace.expSeries_summable' (𝕂 := ℝ) x)
  have hs2 : Summable fun k : ℕ ↦ (x ^ 2 / 2) * ((Nat.factorial k : ℝ)⁻¹ * x ^ k) :=
    ((NormedSpace.expSeries_summable' (𝕂 := ℝ) x).congr
      fun k ↦ by simp [smul_eq_mul]).mul_left _
  refine hs1.tsum_le_tsum (fun k ↦ ?_) hs2
  have hfac : (2 * Nat.factorial k : ℝ) ≤ (Nat.factorial (k + 2) : ℝ) := by
    exact_mod_cast show 2 * Nat.factorial k ≤ Nat.factorial (k + 2) by
      rw [Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by nlinarith)
  have hinv : (Nat.factorial (k + 2) : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ * (Nat.factorial k : ℝ)⁻¹ := by
    rw [← mul_inv]
    exact inv_anti₀ (by positivity) hfac
  calc (Nat.factorial (k + 2) : ℝ)⁻¹ * x ^ (k + 2)
      ≤ ((2 : ℝ)⁻¹ * (Nat.factorial k : ℝ)⁻¹) * x ^ (k + 2) :=
        mul_le_mul_of_nonneg_right hinv (pow_nonneg hx _)
    _ = (x ^ 2 / 2) * ((Nat.factorial k : ℝ)⁻¹ * x ^ k) := by
        rw [pow_add]; ring

private lemma list_sum_map_smul {n 𝕜 : Type*} [Semiring 𝕜] (c : 𝕜) (L : List (Matrix n n 𝕜)) :
    (L.map fun A ↦ c • A).sum = c • L.sum := by
  induction L with
  | nil => simp
  | cons A L ih => simp [ih, smul_add]

section MatrixExp

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

attribute [local instance] _root_.Matrix.l2OpNormedAlgebraReal

private lemma norm_tsum_expSeries_tail_le (X : Matrix n n 𝕜) (m : ℕ) :
    ‖∑' k : ℕ, (Nat.factorial (k + (m + 1)) : ℝ)⁻¹ • X ^ (k + (m + 1))‖ ≤
      ∑' k : ℕ, (Nat.factorial (k + (m + 1)) : ℝ)⁻¹ * ‖X‖ ^ (k + (m + 1)) := by
  have hns : Summable fun k : ℕ ↦ ‖(Nat.factorial (k + (m + 1)) : ℝ)⁻¹ • X ^ (k + (m + 1))‖ :=
    (summable_nat_add_iff (m + 1)).mpr (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) X)
  have hrs : Summable fun k : ℕ ↦ (Nat.factorial (k + (m + 1)) : ℝ)⁻¹ * ‖X‖ ^ (k + (m + 1)) := by
    simpa only [smul_eq_mul] using
      (summable_nat_add_iff (m + 1)).mpr (NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖X‖)
  refine (norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum (fun k ↦ ?_) hrs)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_pow_le' X (Nat.succ_pos _)) (by positivity)

private lemma norm_exp_sub_one_le (X : Matrix n n 𝕜) :
    ‖NormedSpace.exp X - 1‖ ≤ Real.exp ‖X‖ - 1 := by
  have hsub : NormedSpace.exp X - 1 =
      ∑' k : ℕ, (Nat.factorial (k + 1) : ℝ)⁻¹ • X ^ (k + 1) :=
    (NormedSpace.hasSum_exp_sub_one (𝕂 := ℝ) X).tsum_eq.symm
  rw [hsub, real_exp_sub_one_eq_tsum]
  exact norm_tsum_expSeries_tail_le X 0

private lemma norm_exp_sub_one_sub_le (X : Matrix n n 𝕜) :
    ‖NormedSpace.exp X - 1 - X‖ ≤ Real.exp ‖X‖ - 1 - ‖X‖ := by
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) X
  have hsplit := hs.sum_add_tsum_nat_add 2
  have hexp := congr_fun (NormedSpace.exp_eq_tsum ℝ (𝔸 := Matrix n n 𝕜)) X
  rw [← hexp, Finset.sum_range_succ, Finset.sum_range_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one,
    one_smul, one_smul] at hsplit
  have hsub : NormedSpace.exp X - 1 - X =
      ∑' k : ℕ, (Nat.factorial (k + 2) : ℝ)⁻¹ • X ^ (k + 2) := by
    rw [sub_sub, ← hsplit, add_sub_cancel_left]
  rw [hsub, real_exp_sub_one_sub_eq_tsum]
  exact norm_tsum_expSeries_tail_le X 1

private lemma norm_list_sum_le (L : List (Matrix n n 𝕜)) : ‖L.sum‖ ≤ (L.map norm).sum := by
  induction L with
  | nil => simp
  | cons A L ih =>
    simpa using (norm_add_le A L.sum).trans (by gcongr)

private lemma list_map_norm_sum_nonneg (L : List (Matrix n n 𝕜)) :
    0 ≤ (L.map norm).sum :=
  List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨B, _, rfl⟩
    exact norm_nonneg B

private lemma norm_list_prod_exp_sub_one_sub_sum_le (L : List (Matrix n n 𝕜)) :
    ‖(L.map NormedSpace.exp).prod - 1 - L.sum‖ ≤
      Real.exp (L.map norm).sum - 1 - (L.map norm).sum := by
  induction L with
  | nil => simp
  | cons A L ih =>
    set P := (L.map NormedSpace.exp).prod
    set S := L.sum
    set r := (L.map norm).sum
    have hSr : ‖S‖ ≤ r := norm_list_sum_le L
    have hP1 : ‖P - 1‖ ≤ Real.exp r - 1 := by
      have hid : P - 1 = (P - 1 - S) + S := by abel
      calc ‖P - 1‖ = ‖(P - 1 - S) + S‖ := by conv_lhs => rw [hid]
        _ ≤ ‖P - 1 - S‖ + ‖S‖ := norm_add_le _ _
        _ ≤ (Real.exp r - 1 - r) + r := add_le_add ih hSr
        _ = Real.exp r - 1 := by ring
    have hA1 : ‖NormedSpace.exp A - 1‖ ≤ Real.exp ‖A‖ - 1 := norm_exp_sub_one_le A
    have hA2 : ‖NormedSpace.exp A - 1 - A‖ ≤ Real.exp ‖A‖ - 1 - ‖A‖ :=
      norm_exp_sub_one_sub_le A
    have hid : NormedSpace.exp A * P - 1 - (A + S) =
        (NormedSpace.exp A - 1) * (P - 1) + (NormedSpace.exp A - 1 - A) + (P - 1 - S) := by
      noncomm_ring
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    calc ‖NormedSpace.exp A * P - 1 - (A + S)‖
        = ‖(NormedSpace.exp A - 1) * (P - 1) + (NormedSpace.exp A - 1 - A) + (P - 1 - S)‖ := by
          conv_lhs => rw [hid]
      _ ≤ ‖(NormedSpace.exp A - 1) * (P - 1) + (NormedSpace.exp A - 1 - A)‖ + ‖P - 1 - S‖ :=
          norm_add_le _ _
      _ ≤ (‖(NormedSpace.exp A - 1) * (P - 1)‖ + ‖NormedSpace.exp A - 1 - A‖) + ‖P - 1 - S‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖NormedSpace.exp A - 1‖ * ‖P - 1‖ + ‖NormedSpace.exp A - 1 - A‖ + ‖P - 1 - S‖ := by
          gcongr; exact norm_mul_le _ _
      _ ≤ (Real.exp ‖A‖ - 1) * (Real.exp r - 1) + (Real.exp ‖A‖ - 1 - ‖A‖) +
            (Real.exp r - 1 - r) := by
          have h1 : 0 ≤ Real.exp ‖A‖ - 1 := by linarith [Real.one_le_exp (norm_nonneg A)]
          gcongr
      _ = Real.exp (‖A‖ + r) - 1 - (‖A‖ + r) := by
          rw [Real.exp_add]; ring

/-- Single-step quadratic remainder estimate for the product of matrix exponentials relative to
the exponential of the sum, in the `ℓ²` operator norm. -/
theorem norm_list_prod_exp_sub_exp_sum_le (L : List (Matrix n n 𝕜)) :
    ‖(L.map NormedSpace.exp).prod - NormedSpace.exp L.sum‖ ≤
      (L.map norm).sum ^ 2 * Real.exp (L.map norm).sum := by
  set r := (L.map norm).sum
  have hr0 : 0 ≤ r := list_map_norm_sum_nonneg L
  have hid : (L.map NormedSpace.exp).prod - NormedSpace.exp L.sum =
      ((L.map NormedSpace.exp).prod - 1 - L.sum) - (NormedSpace.exp L.sum - 1 - L.sum) := by
    abel
  calc ‖(L.map NormedSpace.exp).prod - NormedSpace.exp L.sum‖
      = ‖((L.map NormedSpace.exp).prod - 1 - L.sum) -
          (NormedSpace.exp L.sum - 1 - L.sum)‖ := by conv_lhs => rw [hid]
    _ ≤ ‖(L.map NormedSpace.exp).prod - 1 - L.sum‖ +
          ‖NormedSpace.exp L.sum - 1 - L.sum‖ := norm_sub_le _ _
    _ ≤ (Real.exp r - 1 - r) + (Real.exp ‖L.sum‖ - 1 - ‖L.sum‖) :=
        add_le_add (norm_list_prod_exp_sub_one_sub_sum_le L) (norm_exp_sub_one_sub_le L.sum)
    _ ≤ (Real.exp r - 1 - r) + (Real.exp r - 1 - r) :=
        add_le_add le_rfl (real_exp_sub_one_sub_mono (norm_nonneg _) (norm_list_sum_le L))
    _ ≤ (r ^ 2 / 2) * Real.exp r + (r ^ 2 / 2) * Real.exp r :=
        add_le_add (real_exp_sub_one_sub_le hr0) (real_exp_sub_one_sub_le hr0)
    _ = r ^ 2 * Real.exp r := by ring

private lemma norm_pow_sub_pow_le {C D : Matrix n n 𝕜} {M : ℝ}
    (hC : ‖C‖ ≤ M) (hD : ‖D‖ ≤ M) (k : ℕ) :
    ‖C ^ k - D ^ k‖ ≤ (k : ℝ) * M ^ (k - 1) * ‖C - D‖ := by
  have hM : 0 ≤ M := (norm_nonneg C).trans hC
  induction k with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)
      have hDk : ‖D ^ k‖ ≤ M ^ k := (norm_pow_le' D (Nat.pos_of_ne_zero hk)).trans
        (pow_le_pow_left₀ (norm_nonneg D) hD k)
      have hid : C ^ (k + 1) - D ^ (k + 1) = C * (C ^ k - D ^ k) + (C - D) * D ^ k := by
        rw [pow_succ', pow_succ']; noncomm_ring
      calc ‖C ^ (k + 1) - D ^ (k + 1)‖
          = ‖C * (C ^ k - D ^ k) + (C - D) * D ^ k‖ := by conv_lhs => rw [hid]
        _ ≤ ‖C * (C ^ k - D ^ k)‖ + ‖(C - D) * D ^ k‖ := norm_add_le _ _
        _ ≤ ‖C‖ * ‖C ^ k - D ^ k‖ + ‖C - D‖ * ‖D ^ k‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ M * ((k : ℝ) * M ^ (k - 1) * ‖C - D‖) + ‖C - D‖ * M ^ k := by gcongr
        _ = (k : ℝ) * (M * M ^ (k - 1)) * ‖C - D‖ + M ^ k * ‖C - D‖ := by ring
        _ = ((k : ℝ) + 1) * M ^ k * ‖C - D‖ := by
            rw [← pow_succ', hk1]; ring
        _ = ((k + 1 : ℕ) : ℝ) * M ^ ((k + 1) - 1) * ‖C - D‖ := by simp

private lemma norm_list_prod_le (L : List (Matrix n n 𝕜)) :
    ‖L.prod‖ ≤ (L.map norm).prod := by
  induction L with
  | nil => exact l2_opNorm_one_le
  | cons A L ih =>
    simp only [List.prod_cons, List.map_cons]
    exact (norm_mul_le A L.prod).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg A))

private lemma list_sum_map_norm_smul (c : 𝕜) (L : List (Matrix n n 𝕜)) :
    ((L.map fun A ↦ c • A).map norm).sum = ‖c‖ * (L.map norm).sum := by
  induction L with
  | nil => simp
  | cons A L ih =>
    simp only [List.map_cons, List.sum_cons, norm_smul, mul_add]
    rw [ih]

private lemma norm_list_prod_exp_le (L : List (Matrix n n 𝕜)) :
    ‖(L.map NormedSpace.exp).prod‖ ≤ Real.exp (L.map norm).sum := by
  let +nondep : NormedAlgebra ℚ (Matrix n n 𝕜) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix n n 𝕜)
  refine (norm_list_prod_le _).trans ?_
  induction L with
  | nil => simp
  | cons X L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Real.exp_add]
    exact mul_le_mul (TauCeti.norm_exp_le_exp_norm l2_opNorm_one_le X) ih
      (List.prod_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨Y, _, rfl⟩
        exact norm_nonneg _)
      (Real.exp_pos _).le

/-- Quantitative `O(1 / N)` Lie–Trotter error bound in the `ℓ²` operator norm for a finite list
of matrices. -/
theorem norm_pow_list_prod_exp_div_sub_exp_le (L : List (Matrix n n 𝕜)) {N : ℕ} (hN : 0 < N) :
    ‖(L.map fun A ↦ NormedSpace.exp ((N : 𝕜)⁻¹ • A)).prod ^ N - NormedSpace.exp L.sum‖ ≤
      (L.map norm).sum ^ 2 / (N : ℝ) * Real.exp (L.map norm).sum := by
  -- Step 1: Set up the scaled single-step matrices `D` and `C` with `C ^ N = exp L.sum`.
  let +nondep : NormedAlgebra ℚ (Matrix n n 𝕜) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix n n 𝕜)
  have hnR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hnK : (N : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set R : ℝ := (L.map norm).sum
  set L_N : List (Matrix n n 𝕜) := L.map fun A ↦ (N : 𝕜)⁻¹ • A
  set D : Matrix n n 𝕜 := (L_N.map NormedSpace.exp).prod
  set C : Matrix n n 𝕜 := NormedSpace.exp L_N.sum
  have hD_eq : D = (L.map fun A ↦ NormedSpace.exp ((N : 𝕜)⁻¹ • A)).prod := by
    simp [D, L_N, List.map_map, Function.comp_def]
  have hLN_sum : L_N.sum = (N : 𝕜)⁻¹ • L.sum := list_sum_map_smul _ L
  have hCN : C ^ N = NormedSpace.exp L.sum := by
    rw [← exp_nsmul N L_N.sum, hLN_sum, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
      mul_inv_cancel₀ hnK, one_smul]
  -- Step 2: Bound `‖C‖`, `‖D‖`, and the single-step remainder `‖D - C‖`.
  have hLN_norm : (L_N.map norm).sum = R / (N : ℝ) := by
    rw [list_sum_map_norm_smul, norm_inv, RCLike.norm_natCast, inv_mul_eq_div]
  have hC_norm : ‖C‖ ≤ Real.exp (R / (N : ℝ)) := by
    refine (TauCeti.norm_exp_le_exp_norm l2_opNorm_one_le L_N.sum).trans
      (Real.exp_le_exp.mpr ?_)
    exact (norm_list_sum_le L_N).trans_eq hLN_norm
  have hD_norm : ‖D‖ ≤ Real.exp (R / (N : ℝ)) :=
    (norm_list_prod_exp_le L_N).trans_eq (by rw [hLN_norm])
  have hCD : ‖D - C‖ ≤ (R / (N : ℝ)) ^ 2 * Real.exp (R / (N : ℝ)) := by
    simpa [D, C, hLN_norm] using norm_list_prod_exp_sub_exp_sum_le L_N
  -- Step 3: Telescope `D ^ N - C ^ N` using `norm_pow_sub_pow_le`.
  have hpow : ‖D ^ N - C ^ N‖ ≤ (N : ℝ) * Real.exp (R / (N : ℝ)) ^ (N - 1) * ‖D - C‖ :=
    norm_pow_sub_pow_le hD_norm hC_norm N
  rw [← hD_eq, ← hCN]
  refine hpow.trans ?_
  calc (N : ℝ) * Real.exp (R / (N : ℝ)) ^ (N - 1) * ‖D - C‖
      ≤ (N : ℝ) * Real.exp (R / (N : ℝ)) ^ (N - 1) *
          ((R / (N : ℝ)) ^ 2 * Real.exp (R / (N : ℝ))) := by gcongr
    _ = (N : ℝ) * (R / (N : ℝ)) ^ 2 *
          (Real.exp (R / (N : ℝ)) ^ (N - 1) * Real.exp (R / (N : ℝ))) := by ring
    _ = (R ^ 2 / (N : ℝ)) * Real.exp R := by
        rw [← pow_succ, Nat.sub_add_cancel hN, ← Real.exp_nat_mul]
        congr 1
        · field_simp [hnR.ne']
        · congr 1
          field_simp [hnR.ne']

/-- **Matrix Lie–Trotter product formula (list form)** over any `RCLike` field `𝕜`:
`(L.map (fun A ↦ exp ((N : 𝕜)⁻¹ • A))).prod ^ N → exp L.sum` as `N → ∞`. -/
theorem tendsto_pow_list_prod_exp_div (L : List (Matrix n n 𝕜)) :
    Tendsto
      (fun N : ℕ ↦ (L.map fun A ↦ NormedSpace.exp ((N : 𝕜)⁻¹ • A)).prod ^ N)
      atTop (𝓝 (NormedSpace.exp L.sum)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ᶠ N : ℕ in atTop,
      ‖(L.map fun A ↦ NormedSpace.exp ((N : 𝕜)⁻¹ • A)).prod ^ N - NormedSpace.exp L.sum‖ ≤
        (L.map norm).sum ^ 2 / (N : ℝ) * Real.exp (L.map norm).sum := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact norm_pow_list_prod_exp_div_sub_exp_le L hN
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hle ?_
  have hinv : Tendsto (fun N : ℕ ↦ ((L.map norm).sum ^ 2 * Real.exp (L.map norm).sum) /
      (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact hinv.congr fun N ↦ by ring

/-- **Matrix Lie–Trotter product formula** over any `RCLike` field `𝕜`:
`(exp ((N : 𝕜)⁻¹ • A) * exp ((N : 𝕜)⁻¹ • B)) ^ N → exp (A + B)` as `N → ∞`. -/
theorem tendsto_pow_exp_div_mul_exp_div (A B : Matrix n n 𝕜) :
    Tendsto
      (fun N : ℕ ↦
        (NormedSpace.exp ((N : 𝕜)⁻¹ • A) * NormedSpace.exp ((N : 𝕜)⁻¹ • B)) ^ N)
      atTop (𝓝 (NormedSpace.exp (A + B))) := by
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.sum_cons, List.sum_nil, add_zero] using
    tendsto_pow_list_prod_exp_div [A, B]

end MatrixExp

end LieTrotter

/-! ### Rotfel'd–McCarthy Trace and Schatten Subadditivity Inequalities -/

section Rotfeld

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- **Rotfel'd–McCarthy trace inequality for positive definite matrices.**
For `A, B` positive definite and `p ∈ (0, 1]`,
`re Tr((A + B)^p) ≤ re Tr(A^p) + re Tr(B^p)`. -/
theorem PosDef.re_trace_add_rpow_le {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    {p : ℝ} (hp : p ∈ Set.Ioc 0 1) :
    RCLike.re ((A + B) ^ p).trace ≤ RCLike.re (A ^ p).trace + RCLike.re (B ^ p).trace := by
  rcases eq_or_lt_of_le hp.2 with rfl | hp1
  · rw [CFC.rpow_one (A + B) (hA.add hB).posSemidef.nonneg,
      CFC.rpow_one A hA.posSemidef.nonneg, CFC.rpow_one B hB.posSemidef.nonneg,
      trace_add, map_add]
  · -- Step 1: Apply Loewner antitonicity of `x ↦ x ^ (p - 1)` for `p - 1 ∈ [-1, 0]`.
    have hp_mem : p - 1 ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith [hp.1], by linarith⟩
    have hAB : (A + B).PosDef := hA.add hB
    have hleA : A ≤ A + B := le_add_of_nonneg_right hB.posSemidef.nonneg
    have hleB : B ≤ A + B := le_add_of_nonneg_left hA.posSemidef.nonneg
    have hpowA : (A + B) ^ (p - 1) ≤ A ^ (p - 1) :=
      hA.rpow_le_rpow_of_mem_Icc_neg_one_zero hp_mem hleA
    have hpowB : (A + B) ^ (p - 1) ≤ B ^ (p - 1) :=
      hB.rpow_le_rpow_of_mem_Icc_neg_one_zero hp_mem hleB
    -- Step 2: Pair `A, B ≥ 0` with `A^(p-1) - (A+B)^(p-1) ≥ 0` and `B^(p-1) - (A+B)^(p-1) ≥ 0`.
    have hdA : (A ^ (p - 1) - (A + B) ^ (p - 1)).PosSemidef := le_iff.mp hpowA
    have hdB : (B ^ (p - 1) - (A + B) ^ (p - 1)).PosSemidef := le_iff.mp hpowB
    have htrA := PosSemidef.re_trace_mul_nonneg_of_posSemidef hA.posSemidef hdA
    have htrB := PosSemidef.re_trace_mul_nonneg_of_posSemidef hB.posSemidef hdB
    have hmul_rpow : ∀ {X : Matrix n n 𝕜}, X.PosDef → X * X ^ (p - 1) = X ^ p := fun {X} hX ↦ by
      calc X * X ^ (p - 1)
          = X ^ (1 : ℝ) * X ^ (p - 1) := by rw [CFC.rpow_one X hX.posSemidef.nonneg]
        _ = X ^ (1 + (p - 1)) := (CFC.rpow_add hX.isUnit).symm
        _ = X ^ p := by ring_nf
    rw [mul_sub, hmul_rpow hA, trace_sub, map_sub] at htrA
    rw [mul_sub, hmul_rpow hB, trace_sub, map_sub] at htrB
    -- Step 3: Decompose `(A + B) ^ p = A * (A + B) ^ (p - 1) + B * (A + B) ^ (p - 1)`.
    have hsum : (A + B) ^ p =
        A * (A + B) ^ (p - 1) + B * (A + B) ^ (p - 1) := by
      rw [← add_mul, hmul_rpow hAB]
    have htr_sum : RCLike.re ((A + B) ^ p).trace =
        RCLike.re (A * (A + B) ^ (p - 1)).trace +
          RCLike.re (B * (A + B) ^ (p - 1)).trace := by
      rw [hsum, trace_add, map_add]
    linarith

private lemma re_trace_add_smul_one_rpow {X : Matrix n n 𝕜} (hX : X.PosSemidef)
    {ε : ℝ} (hε : 0 < ε) (p : ℝ) :
    RCLike.re ((X + ε • (1 : Matrix n n 𝕜)) ^ p).trace =
      ∑ i : n, (hX.isHermitian.eigenvalues i + ε) ^ p := by
  have hXε : (X + ε • (1 : Matrix n n 𝕜)).PosDef :=
    _root_.Matrix.PosDef.posSemidef_add hX (_root_.Matrix.PosDef.one.smul hε)
  let b := hX.isHermitian.eigenvectorBasis
  have h1 : (1 : Matrix n n 𝕜).toEuclideanLin = LinearMap.id := by
    rw [toEuclideanLin_eq_toLin_orthonormal, toLin_one]
  have heig (i : n) :
      (X + ε • (1 : Matrix n n 𝕜)).toEuclideanLin (b i) =
        ((hX.isHermitian.eigenvalues i + ε : ℝ) : 𝕜) • b i := by
    have hX_eig := hX.isHermitian.toEuclideanLin_eigenvectorBasis i
    have hsmul : (ε • (1 : Matrix n n 𝕜)).toEuclideanLin (b i) = (ε : 𝕜) • b i := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, h1, LinearMap.smul_apply,
        LinearMap.id_apply]
    rw [map_add, LinearMap.add_apply, hX_eig, hsmul, ← add_smul, ← map_add (algebraMap ℝ 𝕜)]
  have hcfc_eig (i : n) :
      ((X + ε • (1 : Matrix n n 𝕜)) ^ p).toEuclideanLin (b i) =
        (((hX.isHermitian.eigenvalues i + ε) ^ p : ℝ) : 𝕜) • b i := by
    rw [CFC.rpow_eq_cfc_real hXε.posSemidef.nonneg]
    exact hXε.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun x : ℝ ↦ x ^ p) (heig i)
  have htr : ((X + ε • (1 : Matrix n n 𝕜)) ^ p).trace =
      ∑ i : n, (((hX.isHermitian.eigenvalues i + ε) ^ p : ℝ) : 𝕜) := by
    rw [← trace_toLin_eq ((X + ε • (1 : Matrix n n 𝕜)) ^ p)
        (EuclideanSpace.basisFun n 𝕜).toBasis,
      ← toEuclideanLin_eq_toLin_orthonormal, LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcfc_eig i, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i i]
    simp
  rw [htr, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ RCLike.ofReal_re _

private lemma re_trace_rpow_eq_sum_eigenvalues {X : Matrix n n 𝕜} (hX : X.PosSemidef) (p : ℝ) :
    RCLike.re (X ^ p).trace = ∑ i : n, (hX.isHermitian.eigenvalues i) ^ p := by
  rw [CFC.rpow_eq_cfc_real hX.nonneg, hX.isHermitian.trace_cfc, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ RCLike.ofReal_re _

private lemma tendsto_re_trace_add_smul_one_rpow {X : Matrix n n 𝕜} (hX : X.PosSemidef)
    {p : ℝ} (hp : 0 < p) :
    Tendsto (fun ε : ℝ ↦ RCLike.re ((X + ε • (1 : Matrix n n 𝕜)) ^ p).trace)
      (𝓝[>] (0 : ℝ)) (𝓝 (RCLike.re (X ^ p).trace)) := by
  have heq : (fun ε : ℝ ↦ RCLike.re ((X + ε • (1 : Matrix n n 𝕜)) ^ p).trace) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ ∑ i : n, (hX.isHermitian.eigenvalues i + ε) ^ p := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact re_trace_add_smul_one_rpow hX hε p
  rw [tendsto_congr' heq, re_trace_rpow_eq_sum_eigenvalues hX]
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hterm (i : n) :
      Tendsto (fun ε : ℝ ↦ (hX.isHermitian.eigenvalues i + ε) ^ p)
        (𝓝[>] 0) (𝓝 ((hX.isHermitian.eigenvalues i) ^ p)) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ p) (hX.isHermitian.eigenvalues i) :=
      (Real.continuous_rpow_const hp.le).continuousAt
    have harg : Tendsto (fun ε : ℝ ↦ hX.isHermitian.eigenvalues i + ε) (𝓝[>] 0)
        (𝓝 (hX.isHermitian.eigenvalues i)) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := hX.isHermitian.eigenvalues i)).add hid
    exact hcont.tendsto.comp harg
  have hsum : ∀ s : Finset n,
      Tendsto (fun ε : ℝ ↦ ∑ i ∈ s, (hX.isHermitian.eigenvalues i + ε) ^ p)
        (𝓝[>] 0) (𝓝 (∑ i ∈ s, (hX.isHermitian.eigenvalues i) ^ p)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
    | @insert a s ha ih =>
      simpa only [Finset.sum_insert ha] using (hterm a).add ih
  exact hsum Finset.univ

/-- **Rotfel'd–McCarthy trace inequality for positive semidefinite matrices.**
For `A, B` positive semidefinite and `p ∈ (0, 1]`,
`re Tr((A + B)^p) ≤ re Tr(A^p) + re Tr(B^p)`. -/
theorem PosSemidef.re_trace_add_rpow_le {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) {p : ℝ} (hp : p ∈ Set.Ioc 0 1) :
    RCLike.re ((A + B) ^ p).trace ≤ RCLike.re (A ^ p).trace + RCLike.re (B ^ p).trace := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hL : Tendsto (fun ε : ℝ ↦ RCLike.re ((A + B + (2 * ε) • (1 : Matrix n n 𝕜)) ^ p).trace)
      (𝓝[>] (0 : ℝ)) (𝓝 (RCLike.re ((A + B) ^ p).trace)) := by
    refine (tendsto_re_trace_add_smul_one_rpow (hA.add hB) hp.1).comp ?_
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hid
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos two_pos hε
  have hR : Tendsto (fun ε : ℝ ↦
      RCLike.re ((A + ε • (1 : Matrix n n 𝕜)) ^ p).trace +
        RCLike.re ((B + ε • (1 : Matrix n n 𝕜)) ^ p).trace)
      (𝓝[>] (0 : ℝ)) (𝓝 (RCLike.re (A ^ p).trace + RCLike.re (B ^ p).trace)) :=
    (tendsto_re_trace_add_smul_one_rpow hA hp.1).add
      (tendsto_re_trace_add_smul_one_rpow hB hp.1)
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε_pos : 0 < ε := hε
  have hsum_eq : (A + ε • (1 : Matrix n n 𝕜)) + (B + ε • (1 : Matrix n n 𝕜)) =
      A + B + (2 * ε) • (1 : Matrix n n 𝕜) := by
    rw [two_mul, add_smul]; abel
  rw [← hsum_eq]
  exact PosDef.re_trace_add_rpow_le
    (_root_.Matrix.PosDef.posSemidef_add hA (_root_.Matrix.PosDef.one.smul hε_pos))
    (_root_.Matrix.PosDef.posSemidef_add hB (_root_.Matrix.PosDef.one.smul hε_pos)) hp

/-- **Rotfel'd–McCarthy trace inequality for finite sums of positive semidefinite matrices.** -/
theorem PosSemidef.re_trace_sum_rpow_le {ι : Type*} {s : Finset ι} {A : ι → Matrix n n 𝕜}
    (hA : ∀ i ∈ s, (A i).PosSemidef) {p : ℝ} (hp : p ∈ Set.Ioc 0 1) :
    RCLike.re ((∑ i ∈ s, A i) ^ p).trace ≤ ∑ i ∈ s, RCLike.re (A i ^ p).trace := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← CFC.rpow_eq_pow, CFC.zero_rpow hp.1.ne', trace_zero, map_zero,
      Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_psd : (A a).PosSemidef := hA a (Finset.mem_insert_self a s)
    have hs_psd : (∑ i ∈ s, A i).PosSemidef :=
      posSemidef_sum s fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    refine (PosSemidef.re_trace_add_rpow_le ha_psd hs_psd hp).trans ?_
    gcongr
    exact ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)

/-- For a positive semidefinite matrix `A` and `p > 0`,
`Matrix.schattenNorm p A ^ p = RCLike.re (A ^ p).trace`. -/
theorem PosSemidef.schattenNorm_rpow_eq_re_trace_rpow {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    {p : ℝ} (hp : 0 < p) :
    schattenNorm p A ^ p = RCLike.re (A ^ p).trace := by
  rw [schattenNorm_eq_re_trace_rpow, abs_of_posSemidef hA]
  have hnn : 0 ≤ RCLike.re (A ^ p).trace := by
    simpa only [map_zero] using (RCLike.le_iff_re_im.mp (posSemidef_rpow A p).trace_nonneg).1
  rw [← Real.rpow_mul hnn, one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Subadditivity of `Matrix.schattenNorm p A ^ p` for two positive semidefinite matrices
(`p ∈ (0, 1]`). -/
theorem PosSemidef.schattenNorm_add_rpow_le {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) {p : ℝ} (hp : p ∈ Set.Ioc 0 1) :
    schattenNorm p (A + B) ^ p ≤ schattenNorm p A ^ p + schattenNorm p B ^ p := by
  rw [PosSemidef.schattenNorm_rpow_eq_re_trace_rpow (hA.add hB) hp.1,
    PosSemidef.schattenNorm_rpow_eq_re_trace_rpow hA hp.1,
    PosSemidef.schattenNorm_rpow_eq_re_trace_rpow hB hp.1]
  exact PosSemidef.re_trace_add_rpow_le hA hB hp

/-- Subadditivity of `Matrix.schattenNorm p (∑ i ∈ s, A i) ^ p` for finite sums of positive
semidefinite matrices (`p ∈ (0, 1]`). -/
theorem PosSemidef.schattenNorm_sum_rpow_le {ι : Type*} {s : Finset ι} {A : ι → Matrix n n 𝕜}
    (hA : ∀ i ∈ s, (A i).PosSemidef) {p : ℝ} (hp : p ∈ Set.Ioc 0 1) :
    schattenNorm p (∑ i ∈ s, A i) ^ p ≤ ∑ i ∈ s, schattenNorm p (A i) ^ p := by
  have hsum : (∑ i ∈ s, A i).PosSemidef := posSemidef_sum s hA
  rw [PosSemidef.schattenNorm_rpow_eq_re_trace_rpow hsum hp.1]
  refine (PosSemidef.re_trace_sum_rpow_le hA hp).trans_eq ?_
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact (PosSemidef.schattenNorm_rpow_eq_re_trace_rpow (hA i hi) hp.1).symm

end Rotfeld

/-! ### Schatten Power-Hölder Bound -/

section SchattenPower

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- **Schatten power-Hölder bound for all positive exponents.** For `p > 0` and `k ≥ 1`,
`Matrix.schattenNorm p (X ^ k) ≤ Matrix.schattenNorm ((k : ℝ) * p) X ^ k`. -/
theorem schattenNorm_pow_le_of_pos {p : ℝ} (hp : 0 < p) (X : Matrix n n 𝕜) (k : ℕ) (hk : 1 ≤ k) :
    schattenNorm p (X ^ k) ≤ schattenNorm ((k : ℝ) * p) X ^ k := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hgen : ∀ j : ℕ, 1 ≤ j →
      schattenNorm ((k : ℝ) * p / (j : ℝ)) (X ^ j) ≤ schattenNorm ((k : ℝ) * p) X ^ j := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le (Nat.zero_le j) with hj0 | hj_pos
      · obtain rfl : j = 0 := hj0.symm
        simp
      · have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj_pos
        have hp' : 0 < (k : ℝ) * p / (j : ℝ) := div_pos (mul_pos hkR hp) hjR
        have hq' : 0 < (k : ℝ) * p := mul_pos hkR hp
        have hr' : 0 < (k : ℝ) * p / ((j + 1 : ℕ) : ℝ) := div_pos (mul_pos hkR hp) (by positivity)
        have hrec : 1 / ((k : ℝ) * p / ((j + 1 : ℕ) : ℝ)) =
            1 / ((k : ℝ) * p / (j : ℝ)) + 1 / ((k : ℝ) * p) := by
          push_cast
          field_simp [hkR.ne', hp.ne']
        rw [pow_succ, pow_succ]
        refine (schattenNorm_mul_le hp' hq' hr' hrec (X ^ j) X).trans ?_
        exact mul_le_mul_of_nonneg_right (ih hj_pos) (schattenNorm_nonneg _ _)
  simpa [mul_div_cancel_left₀ _ hkR.ne'] using hgen k hk

/-- **Schatten power-Hölder bound.** For `p ≥ 1` and `k ≥ 1`,
`Matrix.schattenNorm p (X ^ k) ≤ Matrix.schattenNorm ((k : ℝ) * p) X ^ k`. -/
theorem schattenNorm_pow_le {p : ℝ} (hp : 1 ≤ p) (X : Matrix n n 𝕜) (k : ℕ) (hk : 1 ≤ k) :
    schattenNorm p (X ^ k) ≤ schattenNorm ((k : ℝ) * p) X ^ k :=
  schattenNorm_pow_le_of_pos (zero_lt_one.trans_le hp) X k hk

end SchattenPower

end PaperLib.Matrix
