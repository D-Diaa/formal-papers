/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Abel's Inequality for Nonnegative Monotone Weights

This module develops discrete Abel summation by parts on finite integer intervals
`Finset.Icc A B` over arbitrary real normed vector spaces, proving Abel's inequality for
nonnegative monotone weights together with its logarithmically weighted partial-summation
corollaries. All results are proved unconditionally under standard Lean axioms.

## Main results

- `PaperLib.NumberTheory.Analytic.norm_sum_Icc_smul_le_of_monotoneOn`: sharp Abel inequality
  `‖∑ k ∈ Finset.Icc A B, w k • z k‖ ≤ (2 * w B - w A) * M` for `A ≤ B`, `0 ≤ w A`,
  `MonotoneOn w (Set.Icc A B)`, and partial-sum bounds `‖∑ k ∈ Finset.Icc A Y, z k‖ ≤ M`
  on `Finset.Icc A B`.
- `PaperLib.NumberTheory.Analytic.norm_sum_Icc_smul_le_two_mul`: simplified two-factor Abel
  inequality `‖∑ k ∈ Finset.Icc A B, w k • z k‖ ≤ 2 * w B * M`.
- `PaperLib.NumberTheory.Analytic.norm_sum_Icc_log_smul_le`: logarithmically weighted
  partial-summation bound `‖∑ k ∈ Finset.Icc 1 N, Real.log (k : ℝ) • z k‖ ≤ 2 * Real.log N * M`
  over a real normed vector space for `1 ≤ N`.
- `PaperLib.NumberTheory.Analytic.norm_sum_Icc_log_mul_le`: specialization of the logarithmic
  partial-summation bound to complex sequences `z : ℕ → ℂ`.

## References

* G. Pólya and G. Szegö, *Problems and Theorems in Analysis* (1972), Springer,
  doi:10.1007/978-1-4757-1640-5.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory* (2007),
  Cambridge University Press, Cambridge Studies in Advanced Mathematics 97,
  doi:10.1017/cbo9780511618314, ISBN 978-0-521-84903-6.
* H. Davenport, *Multiplicative Number Theory* (1980), 2nd ed., Springer, Graduate Texts in
  Mathematics 74, doi:10.1007/978-1-4757-5927-3.

## Tags

Abel summation, partial summation, Abel's inequality, analytic number theory
-/

public section

namespace PaperLib.NumberTheory.Analytic

private lemma sum_Icc_smul_eq_sub_sum_Ico {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A B : ℕ} (hAB : A ≤ B) (w : ℕ → ℝ) (z : ℕ → E) :
    ∑ k ∈ Finset.Icc A B, w k • z k =
      w B • (∑ j ∈ Finset.Icc A B, z j) -
        ∑ k ∈ Finset.Ico A B, (w (k + 1) - w k) • (∑ j ∈ Finset.Icc A k, z j) := by
  induction B, hAB using Nat.le_induction with
  | base =>
    simp
  | succ B hAB ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hAB), ih]
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hAB), Finset.sum_Ico_succ_top hAB]
    simp only [smul_add, sub_smul]
    abel

private lemma sum_Ico_sub_succ_eq_sub {A B : ℕ} (hAB : A ≤ B) (w : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico A B, (w (k + 1) - w k) = w B - w A := by
  induction B, hAB using Nat.le_induction with
  | base =>
    simp
  | succ B hAB ih =>
    rw [Finset.sum_Ico_succ_top hAB, ih]
    ring

/-- **Abel's inequality for nonnegative monotone weights** on `Finset.Icc A B` in a real normed
vector space `E`: if `A ≤ B`, `0 ≤ w A`, `w` is monotone on `Set.Icc A B`, and every partial sum
`∑ k ∈ Finset.Icc A Y, z k` (`Y ∈ Finset.Icc A B`) has norm at most `M`, then
`‖∑ k ∈ Finset.Icc A B, w k • z k‖ ≤ (2 * w B - w A) * M`. -/
theorem norm_sum_Icc_smul_le_of_monotoneOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A B : ℕ} (hAB : A ≤ B) {w : ℕ → ℝ} (hw_nn : 0 ≤ w A)
    (hw_mono : MonotoneOn w (Set.Icc A B)) (z : ℕ → E) {M : ℝ}
    (hbound : ∀ Y ∈ Finset.Icc A B, ‖∑ k ∈ Finset.Icc A Y, z k‖ ≤ M) :
    ‖∑ k ∈ Finset.Icc A B, w k • z k‖ ≤ (2 * w B - w A) * M := by
  let S : ℕ → E := fun k ↦ ∑ j ∈ Finset.Icc A k, z j
  have hwAB : w A ≤ w B :=
    hw_mono (Set.mem_Icc.mpr ⟨le_rfl, hAB⟩) (Set.mem_Icc.mpr ⟨hAB, le_rfl⟩) hAB
  have hwB_nn : 0 ≤ w B := hw_nn.trans hwAB
  have hS_B : ‖w B • S B‖ ≤ w B * M := by
    rw [norm_smul, Real.norm_of_nonneg hwB_nn]
    exact mul_le_mul_of_nonneg_left (hbound B (Finset.mem_Icc.mpr ⟨hAB, le_rfl⟩)) hwB_nn
  have hdiff_nn : ∀ k ∈ Finset.Ico A B, 0 ≤ w (k + 1) - w k := by
    intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hAk, hkB⟩
    exact sub_nonneg.mpr <|
      hw_mono (Set.mem_Icc.mpr ⟨hAk, hkB.le⟩)
        (Set.mem_Icc.mpr ⟨hAk.trans (Nat.le_succ k), hkB⟩) (Nat.le_succ k)
  have hsum_Ico : ‖∑ k ∈ Finset.Ico A B, (w (k + 1) - w k) • S k‖ ≤ (w B - w A) * M := by
    calc ‖∑ k ∈ Finset.Ico A B, (w (k + 1) - w k) • S k‖
        ≤ ∑ k ∈ Finset.Ico A B, ‖(w (k + 1) - w k) • S k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico A B, (w (k + 1) - w k) * M := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hnn := hdiff_nn k hk
          rcases Finset.mem_Ico.mp hk with ⟨hAk, hkB⟩
          rw [norm_smul, Real.norm_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left (hbound k (Finset.mem_Icc.mpr ⟨hAk, hkB.le⟩)) hnn
      _ = (∑ k ∈ Finset.Ico A B, (w (k + 1) - w k)) * M := (Finset.sum_mul _ _ _).symm
      _ = (w B - w A) * M := by rw [sum_Ico_sub_succ_eq_sub hAB w]
  calc ‖∑ k ∈ Finset.Icc A B, w k • z k‖
      = ‖w B • S B - ∑ k ∈ Finset.Ico A B, (w (k + 1) - w k) • S k‖ := by
        rw [sum_Icc_smul_eq_sub_sum_Ico hAB w z]
    _ ≤ ‖w B • S B‖ + ‖∑ k ∈ Finset.Ico A B, (w (k + 1) - w k) • S k‖ := norm_sub_le _ _
    _ ≤ w B * M + (w B - w A) * M := add_le_add hS_B hsum_Ico
    _ = (2 * w B - w A) * M := by ring

/-- Two-factor **Abel inequality for nonnegative monotone weights** on `Finset.Icc A B`: under the
same hypotheses as `PaperLib.NumberTheory.Analytic.norm_sum_Icc_smul_le_of_monotoneOn`,
`‖∑ k ∈ Finset.Icc A B, w k • z k‖ ≤ 2 * w B * M`. -/
theorem norm_sum_Icc_smul_le_two_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A B : ℕ} (hAB : A ≤ B) {w : ℕ → ℝ} (hw_nn : 0 ≤ w A)
    (hw_mono : MonotoneOn w (Set.Icc A B)) (z : ℕ → E) {M : ℝ}
    (hbound : ∀ Y ∈ Finset.Icc A B, ‖∑ k ∈ Finset.Icc A Y, z k‖ ≤ M) :
    ‖∑ k ∈ Finset.Icc A B, w k • z k‖ ≤ 2 * w B * M := by
  have hM_nn : 0 ≤ M :=
    (norm_nonneg _).trans (hbound A (Finset.mem_Icc.mpr ⟨le_rfl, hAB⟩))
  have hle := norm_sum_Icc_smul_le_of_monotoneOn hAB hw_nn hw_mono z hbound
  nlinarith

/-- Logarithmically weighted partial-summation bound on `Finset.Icc 1 N` in an arbitrary real
normed vector space `E`: if `1 ≤ N` and `‖∑ k ∈ Finset.Icc 1 Y, z k‖ ≤ M` for all
`Y ∈ Finset.Icc 1 N`, then `‖∑ k ∈ Finset.Icc 1 N, Real.log (k : ℝ) • z k‖ ≤ 2 * Real.log N * M`.
-/
theorem norm_sum_Icc_log_smul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ} (hN : 1 ≤ N) (z : ℕ → E) {M : ℝ}
    (hbound : ∀ Y ∈ Finset.Icc 1 N, ‖∑ k ∈ Finset.Icc 1 Y, z k‖ ≤ M) :
    ‖∑ k ∈ Finset.Icc 1 N, Real.log (k : ℝ) • z k‖ ≤ 2 * Real.log (N : ℝ) * M := by
  have hw_nn : (0 : ℝ) ≤ Real.log ((1 : ℕ) : ℝ) := by simp
  have hw_mono : MonotoneOn (fun k : ℕ ↦ Real.log (k : ℝ)) (Set.Icc 1 N) := by
    intro a ha b _ hab
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp ha.1
    exact Real.log_le_log ha_pos (by exact_mod_cast hab)
  exact norm_sum_Icc_smul_le_two_mul hN hw_nn hw_mono z hbound

/-- Complex specialization of `PaperLib.NumberTheory.Analytic.norm_sum_Icc_log_smul_le`: if
`1 ≤ N` and `‖∑ k ∈ Finset.Icc 1 Y, z k‖ ≤ M` for all `Y ∈ Finset.Icc 1 N`, then
`‖∑ k ∈ Finset.Icc 1 N, (Real.log (k : ℝ) : ℂ) * z k‖ ≤ 2 * Real.log (N : ℝ) * M`. -/
theorem norm_sum_Icc_log_mul_le {N : ℕ} (hN : 1 ≤ N) (z : ℕ → ℂ) {M : ℝ}
    (hbound : ∀ Y ∈ Finset.Icc 1 N, ‖∑ k ∈ Finset.Icc 1 Y, z k‖ ≤ M) :
    ‖∑ k ∈ Finset.Icc 1 N, (Real.log (k : ℝ) : ℂ) * z k‖ ≤ 2 * Real.log (N : ℝ) * M := by
  have hsmul :
      ∑ k ∈ Finset.Icc 1 N, (Real.log (k : ℝ) : ℂ) * z k =
        ∑ k ∈ Finset.Icc 1 N, Real.log (k : ℝ) • z k :=
    Finset.sum_congr rfl fun k _ ↦ (Complex.real_smul).symm
  rw [hsmul]
  exact norm_sum_Icc_log_smul_le hN z hbound

example :
    ‖∑ k ∈ Finset.Icc (1 : ℕ) 4, (k : ℝ) • ((-1 : ℝ) ^ k)‖ ≤
      (2 * (4 : ℝ) - (1 : ℝ)) * 1 := by
  have h := norm_sum_Icc_smul_le_of_monotoneOn (E := ℝ) (A := 1) (B := 4) (by norm_num)
    (w := fun k : ℕ ↦ (k : ℝ)) (by norm_num) (fun _ _ _ _ hab ↦ Nat.cast_le.mpr hab)
    (fun k ↦ (-1 : ℝ) ^ k) (M := 1) (by
      intro Y hY
      rcases Finset.mem_Icc.mp hY with ⟨h1, h4⟩
      have hcases : Y = 1 ∨ Y = 2 ∨ Y = 3 ∨ Y = 4 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> norm_num [Finset.sum_Icc_succ_top])
  simpa using h

end PaperLib.NumberTheory.Analytic
