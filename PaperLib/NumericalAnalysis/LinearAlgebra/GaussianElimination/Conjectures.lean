/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Pivoting

import Mathlib.Tactic.Positivity

/-!
# Complete-Pivoting Growth Factor Conjectures and Small-Dimensional Bounds

Canonical `Prop` formulations of the open complete-pivoting growth factor conjectures over `ℝ`,
conditional implications, and unconditional small-dimensional exact evaluations, upper bounds, and
real and complex witnesses proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Matrix.CryerCompletePivotingConjecture`: Cryer's / folklore complete-pivoting bound
  `g[CP_n(ℝ)] ≤ n` (valid for `n ≤ 4`, open for `5 ≤ n ≤ 10`, refuted for `n = 13` by
  Gould–Edelman and `n ≥ 11` by Edelman–Urschel).
* `Matrix.CompletePivotingThresholdConjecture`: Edelman–Urschel threshold conjecture
  `g[CP_n(ℝ)] > n ↔ n > 10`.
* `Matrix.CompletePivotingSuperlinearConjecture`: Edelman–Urschel superlinear growth conjecture
  `g[CP_n(ℝ)] / n → ∞`.
* `Matrix.dayPetersonMatrix`: `3 × 3` symmetric real witness attaining `9 / 4`.
* `Matrix.sylvesterHadamardFour`: `4 × 4` Sylvester Hadamard witness attaining `4`.
* `Matrix.tornheimComplexMatrix`: Tornheim's `3 × 3` complex matrix attaining `16 / (3 * √3) > 3`.

## Main results

* `Matrix.growthFactorSup_completePivotedSet_le_of_threshold`,
  `Matrix.not_cryerCompletePivotingConjecture_of_superlinear`,
  `Matrix.exists_superlinear_growthFactorSup_of_superlinear`: conditional consequences of the open
  conjectures.
* `Matrix.growthFactorSup_completePivotedSet_one`,
  `Matrix.isGreatest_growthFactor_completePivotedSet_two`,
  `Matrix.growthFactorSup_completePivotedSet_two`: exact evaluations for `n = 1, 2` over `ℝ` and
  `ℂ`.
* `Matrix.det_abs_le_four_of_abs_le_one_fin_three`,
  `Matrix.growthFactorSup_completePivotedSet_three_le`,
  `Matrix.growthFactorSup_completePivotedSet_three_lt_three`,
  `Matrix.growthFactorSup_completePivotedSet_le_of_le_three`: `3 × 3` `[-1, 1]` determinant bound
  `|det B| ≤ 4`, Tornheim–Cryer `2 * √2 < 3` bound, and unconditional `g[CP_n(ℝ)] ≤ n` for
  `n ≤ 3`.
* `Matrix.dayPetersonMatrix_mem_completePivotedSet`, `Matrix.growthFactor_dayPetersonMatrix`,
  `Matrix.nine_div_four_le_growthFactorSup_completePivotedSet_three`: `3 × 3` Day–Peterson lower
  bound `9 / 4`.
* `Matrix.sylvesterHadamardFour_mem_completePivotedSet`,
  `Matrix.growthFactor_sylvesterHadamardFour`,
  `Matrix.four_le_growthFactorSup_completePivotedSet_four`: `4 × 4` Sylvester Hadamard lower bound
  `4`.
* `Matrix.tornheimComplexMatrix_mem_completePivotedSet`,
  `Matrix.growthFactor_tornheimComplexMatrix`,
  `Matrix.three_lt_growthFactor_tornheimComplexMatrix`,
  `Matrix.three_lt_growthFactorSup_completePivotedSet_complex_three`: Tornheim's complex `3 × 3`
  obstruction `16 / (3 * √3) > 3`.

## Implementation notes

Theorem proofs remain unexposed inside a plain `public section`, with targeted `@[expose]` placed
only on the public definitions (`CryerCompletePivotingConjecture`,
`CompletePivotingThresholdConjecture`, `CompletePivotingSuperlinearConjecture`, `dayPetersonMatrix`,
`sylvesterHadamardFour`, and `tornheimComplexMatrix`). All results rely exclusively on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* C. W. Cryer, *Pivot size in Gaussian elimination*, Numer. Math. **12** (1968), 335–345,
  `doi:10.1007/bf02162514`.
* J. Day and B. Peterson, *Growth in Gaussian elimination*, Amer. Math. Monthly **95** (1988),
  489–513, `doi:10.1080/00029890.1988.11972038`.
* N. Gould, *On growth in Gaussian elimination with complete pivoting*, SIAM J. Matrix Anal. Appl.
  **12** (1991), 354–361, `doi:10.1137/0612025`.
* A. Edelman and W. Mascarenhas, *On the complete pivoting conjecture for a Hadamard matrix of
  order 12*, Linear Multilinear Algebra **38** (1995), 181–187, `doi:10.1080/03081089508818353`.
* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, 2002,
  `doi:10.1137/1.9780898718027`.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2013, `doi:10.56021/9781421407944`, ISBN 978-1-4214-0794-4.
* A. Edelman and J. C. Urschel, *Some new results on the maximum growth factor in Gaussian
  elimination*, SIAM J. Matrix Anal. Appl. **45** (2024), 967–991, `doi:10.1137/23m1571903`.

## Tags

Gaussian elimination, complete pivoting, growth factor, Cryer conjecture, Hadamard matrix
-/

public section

namespace Matrix

/-! ### Section 1: Complete-Pivoting Growth Factor Conjectures and Conditional Corollaries -/

/-- **Cryer's / folklore complete-pivoting conjecture (1965–1968)**: for every `n ≥ 1`, the
worst-case real complete-pivoting growth factor `growthFactorSup (completePivotedSet n Set.univ)`
is at most `n` (with Cryer's historical equality clause restricting equality to Hadamard matrices;
C. W. Cryer, *Pivot size in Gaussian elimination*, Numer. Math. 12 (1968), 335–345). This bound
holds unconditionally for `n ≤ 4`, remains open for `5 ≤ n ≤ 10`, and was refuted at `n = 13` by
Gould (1991) and Edelman (1992) and for all `n ≥ 11` by Edelman and Urschel (2024). -/
@[expose] def CryerCompletePivotingConjecture : Prop :=
  ∀ n : ℕ, 0 < n → growthFactorSup (completePivotedSet n (Set.univ : Set ℝ)) ≤ n

/-- Definitional unfolding of `Matrix.CryerCompletePivotingConjecture`. -/
theorem cryerCompletePivotingConjecture_def :
    CryerCompletePivotingConjecture =
      ∀ n : ℕ, 0 < n → growthFactorSup (completePivotedSet n (Set.univ : Set ℝ)) ≤ n := rfl

/-- Logical unfolding of `Matrix.CryerCompletePivotingConjecture`. -/
theorem cryerCompletePivotingConjecture_iff :
    CryerCompletePivotingConjecture ↔
      ∀ n : ℕ, 0 < n → growthFactorSup (completePivotedSet n (Set.univ : Set ℝ)) ≤ n := Iff.rfl

/-- **Edelman–Urschel threshold conjecture (2023/2024)** (open problem; A. Edelman and J. C.
Urschel, *Some new results on the maximum growth factor in Gaussian elimination*, SIAM J. Matrix
Anal. Appl. 45 (2024)): for every integer `n ≥ 1`, the real complete-pivoting growth factor
strictly exceeds `n` if and only if `n > 10`. -/
@[expose] def CompletePivotingThresholdConjecture : Prop :=
  ∀ n : ℕ, 0 < n → (n < growthFactorSup (completePivotedSet n (Set.univ : Set ℝ)) ↔ 10 < n)

/-- Definitional unfolding of `Matrix.CompletePivotingThresholdConjecture`. -/
theorem completePivotingThresholdConjecture_def :
    CompletePivotingThresholdConjecture =
      ∀ n : ℕ, 0 < n →
        (n < growthFactorSup (completePivotedSet n (Set.univ : Set ℝ)) ↔ 10 < n) := rfl

/-- Logical unfolding of `Matrix.CompletePivotingThresholdConjecture`. -/
theorem completePivotingThresholdConjecture_iff :
    CompletePivotingThresholdConjecture ↔
      ∀ n : ℕ, 0 < n →
        (n < growthFactorSup (completePivotedSet n (Set.univ : Set ℝ)) ↔ 10 < n) := Iff.rfl

/-- **Edelman–Urschel superlinear growth conjecture (2023/2024)** (open problem; A. Edelman and
J. C. Urschel, *Some new results on the maximum growth factor in Gaussian elimination*, SIAM J.
Matrix Anal. Appl. 45 (2024)): the real complete-pivoting growth factor grows superlinearly in the
dimension `n`, i.e., `growthFactorSup (completePivotedSet n Set.univ) / n → ∞` as `n → ∞`. -/
@[expose] def CompletePivotingSuperlinearConjecture : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ growthFactorSup (completePivotedSet n (Set.univ : Set ℝ)) / n)
    Filter.atTop Filter.atTop

/-- Definitional unfolding of `Matrix.CompletePivotingSuperlinearConjecture`. -/
theorem completePivotingSuperlinearConjecture_def :
    CompletePivotingSuperlinearConjecture =
      Filter.Tendsto (fun n : ℕ ↦ growthFactorSup (completePivotedSet n (Set.univ : Set ℝ)) / n)
        Filter.atTop Filter.atTop := rfl

/-- Logical unfolding of `Matrix.CompletePivotingSuperlinearConjecture`. -/
theorem completePivotingSuperlinearConjecture_iff :
    CompletePivotingSuperlinearConjecture ↔
      Filter.Tendsto (fun n : ℕ ↦ growthFactorSup (completePivotedSet n (Set.univ : Set ℝ)) / n)
        Filter.atTop Filter.atTop := Iff.rfl

/-- Conditional on `CompletePivotingThresholdConjecture`, Cryer's bound
`growthFactorSup (completePivotedSet n Set.univ) ≤ n` holds for all `1 ≤ n ≤ 10`. -/
theorem growthFactorSup_completePivotedSet_le_of_threshold
    (h : CompletePivotingThresholdConjecture) :
    ∀ n : ℕ, 0 < n → n ≤ 10 →
      growthFactorSup (completePivotedSet n (Set.univ : Set ℝ)) ≤ n := by
  intro n hn hn10
  by_contra! hlt
  exact absurd ((h n hn).mp hlt) (not_lt.mpr hn10)

/-- Conditional on `CompletePivotingSuperlinearConjecture`, `CryerCompletePivotingConjecture` is
false. -/
theorem not_cryerCompletePivotingConjecture_of_superlinear
    (h : CompletePivotingSuperlinearConjecture) : ¬ CryerCompletePivotingConjecture := by
  intro hcryer
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp h 2).exists_forall_of_atTop
  let n : ℕ := max N 1
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_max_right N 1)
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have h2 : (2 : ℝ) ≤ growthFactorSup (completePivotedSet n (Set.univ : Set ℝ)) / n :=
    hN n (le_max_left N 1)
  have hmul : 2 * (n : ℝ) ≤ growthFactorSup (completePivotedSet n (Set.univ : Set ℝ)) :=
    (le_div_iff₀ hn_real).mp h2
  have hle : growthFactorSup (completePivotedSet n (Set.univ : Set ℝ)) ≤ n := hcryer n hn_pos
  linarith

/-- Conditional on `CompletePivotingSuperlinearConjecture`, for every slope `C : ℝ`, eventually
`C * n ≤ growthFactorSup (completePivotedSet n Set.univ)`. -/
theorem exists_superlinear_growthFactorSup_of_superlinear
    (h : CompletePivotingSuperlinearConjecture) :
    ∀ C : ℝ, ∃ N : ℕ, ∀ n ≥ N,
      C * n ≤ growthFactorSup (completePivotedSet n (Set.univ : Set ℝ)) := by
  intro C
  obtain ⟨N₀, hN₀⟩ := (Filter.tendsto_atTop.mp h C).exists_forall_of_atTop
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_trans
    (le_max_right N₀ 1) hn))
  exact (le_div_iff₀ hn_pos).mp (hN₀ n (le_trans (le_max_left N₀ 1) hn))

/-! ### Section 2: Exact Evaluations for `n = 1, 2` and the `3 × 3` Determinant Bound -/

/-- Exact complete-pivoting growth factor supremum in dimension `n = 1` over an `RCLike` field
`K` (`ℝ` or `ℂ`): `growthFactorSup (completePivotedSet 1 Set.univ) = 1`. -/
theorem growthFactorSup_completePivotedSet_one {K : Type*} [RCLike K] :
    growthFactorSup (completePivotedSet 1 (Set.univ : Set K)) = 1 :=
  le_antisymm (by simpa using growthFactorSup_completePivotedSet_le (K := K) 1 Set.univ)
    (one_le_growthFactorSup_completePivotedSet (by decide : 0 < 1))

/-- Attainment of the exact worst-case complete-pivoting growth factor `2` in dimension `n = 2`
over an `RCLike` field `K` (`ℝ` or `ℂ`), witnessed by `!![1, 1; 1, -1]`. -/
theorem isGreatest_growthFactor_completePivotedSet_two {K : Type*} [RCLike K] :
    IsGreatest (growthFactor '' completePivotedSet 2 (Set.univ : Set K)) 2 := by
  let H : Matrix (Fin 2) (Fin 2) K := !![1, 1; 1, -1]
  have hH1 : geIter H 1 = !![1, 1; 1, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, geIter_succ, geStep_apply]; norm_num
  have hH_mem : H ∈ completePivotedSet 2 (Set.univ : Set K) := by
    refine ⟨by simp [H, Matrix.det_fin_two]; norm_num, fun _ _ ↦ Set.mem_univ _,
      fun k i j hik hjk ↦ ?_⟩
    fin_cases k
    · fin_cases i <;> fin_cases j <;> simp [H]
    · have hi : i = 1 := by fin_cases i <;> [exact absurd hik (by decide); rfl]
      have hj : j = 1 := by fin_cases j <;> [exact absurd hjk (by decide); rfl]
      subst hi; subst hj; exact le_rfl
  have hsup : (⨆ k : Fin 2, ‖geIter H k k k‖) = 2 := le_antisymm
    (ciSup_le fun k ↦ by fin_cases k <;> simp [H, hH1])
    (le_trans (by simp [hH1])
      (le_ciSup (Set.finite_range (fun k : Fin 2 ↦ ‖geIter H k k k‖)).bddAbove 1))
  have hH_gf : growthFactor H = 2 := by
    rw [growthFactor_eq_sup_pivots_div (by decide : 0 < 2) hH_mem, hsup]; simp [H]
  refine ⟨⟨H, hH_mem, hH_gf⟩, fun _ ⟨_, hA, hgf⟩ ↦ ?_⟩
  rw [← hgf]
  simpa using growthFactor_le_two_pow_of_mem_partialPivotedSet
    (completePivotedSet_subset_partialPivotedSet 2 Set.univ hA)

/-- Exact complete-pivoting growth factor supremum in dimension `n = 2` over an `RCLike` field
`K` (`ℝ` or `ℂ`): `growthFactorSup (completePivotedSet 2 Set.univ) = 2`. -/
theorem growthFactorSup_completePivotedSet_two {K : Type*} [RCLike K] :
    growthFactorSup (completePivotedSet 2 (Set.univ : Set K)) = 2 := by
  rw [growthFactorSup_def, (isGreatest_growthFactor_completePivotedSet_two (K := K)).csSup_eq]

private lemma det_abs_le_replace_entry (B : Matrix (Fin 3) (Fin 3) ℝ) (i₀ j₀ : Fin 3)
    (hB : |B i₀ j₀| ≤ 1) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      let B' := B.updateCol j₀ (fun i ↦ if i = i₀ then ε else B i j₀)
      |B.det| ≤ |B'.det| := by
  let col : ℝ → Fin 3 → ℝ := fun x i ↦ if i = i₀ then x else B i j₀
  let B₁ := B.updateCol j₀ (col 1)
  let B₂ := B.updateCol j₀ (col (-1))
  have hB_eq : B.updateCol j₀ (col (B i₀ j₀)) = B := by
    ext i j
    by_cases hj : j = j₀
    · subst hj; by_cases hi : i = i₀ <;> simp [col, hi]
    · simp [Matrix.updateCol_ne hj]
  let t : ℝ := (1 + B i₀ j₀) / 2
  have ht0 : 0 ≤ t := by dsimp [t]; linarith [(abs_le.mp hB).1]
  have ht1 : 0 ≤ 1 - t := by dsimp [t]; linarith [(abs_le.mp hB).2]
  have hcol_comb : col (B i₀ j₀) = t • col 1 + (1 - t) • col (-1) := by
    ext i
    by_cases hi : i = i₀
    · simp only [col, hi, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]; ring
    · simp only [col, hi, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hdet_eq : B.det = t * B₁.det + (1 - t) * B₂.det := by
    conv_lhs => rw [← hB_eq, hcol_comb]
    rw [Matrix.det_updateCol_add, Matrix.det_updateCol_smul, Matrix.det_updateCol_smul]
  have hle_max : |B.det| ≤ max |B₁.det| |B₂.det| := by
    rw [hdet_eq]
    calc |t * B₁.det + (1 - t) * B₂.det|
        ≤ |t * B₁.det| + |(1 - t) * B₂.det| := abs_add_le _ _
      _ = t * |B₁.det| + (1 - t) * |B₂.det| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg ht1]
      _ ≤ t * max |B₁.det| |B₂.det| + (1 - t) * max |B₁.det| |B₂.det| := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
      _ = max |B₁.det| |B₂.det| := by ring
  rcases le_max_iff.mp hle_max with h1 | h2
  · exact ⟨1, Or.inl rfl, h1⟩
  · exact ⟨-1, Or.inr rfl, h2⟩

private lemma updateCol_single_ne {α : Type*} (B : Matrix (Fin 3) (Fin 3) α)
    (i₀ j₀ : Fin 3) (ε : α) {p : Fin 3 × Fin 3} (hp : p ≠ (i₀, j₀)) :
    (B.updateCol j₀ (fun i ↦ if i = i₀ then ε else B i j₀)) p.1 p.2 = B p.1 p.2 := by
  by_cases hj : p.2 = j₀
  · have hi : p.1 ≠ i₀ := fun hi ↦ hp (Prod.ext hi hj)
    simp [hj, hi]
  · simp [Matrix.updateCol_ne hj]

private lemma exists_sign_matrix_det_ge (B : Matrix (Fin 3) (Fin 3) ℝ)
    (hB : ∀ i j, |B i j| ≤ 1) :
    ∀ S : Finset (Fin 3 × Fin 3), ∃ B' : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ p ∈ S, B' p.1 p.2 = 1 ∨ B' p.1 p.2 = -1) ∧
      (∀ p ∉ S, B' p.1 p.2 = B p.1 p.2) ∧
      |B.det| ≤ |B'.det| := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨B, fun _ h ↦ by simp at h, fun _ _ ↦ rfl, le_rfl⟩
  | insert a S ha ih =>
      rcases a with ⟨i₀, j₀⟩
      obtain ⟨B₁, hS₁, hout₁, hdet₁⟩ := ih
      have hB₁_ij : |B₁ i₀ j₀| ≤ 1 := by rw [hout₁ (i₀, j₀) ha]; exact hB i₀ j₀
      obtain ⟨ε, hε, hdet₂⟩ := det_abs_le_replace_entry B₁ i₀ j₀ hB₁_ij
      let B' := B₁.updateCol j₀ (fun i ↦ if i = i₀ then ε else B₁ i j₀)
      refine ⟨B', fun p hp ↦ ?_, fun p hp ↦ ?_, le_trans hdet₁ hdet₂⟩
      · rcases Finset.mem_insert.mp hp with rfl | hpS
        · simp [B', hε]
        · have hne : p ≠ (i₀, j₀) := fun h ↦ ha (h ▸ hpS)
          rw [show B' p.1 p.2 = B₁ p.1 p.2 from updateCol_single_ne B₁ i₀ j₀ ε hne]
          exact hS₁ p hpS
      · have hne : p ≠ (i₀, j₀) := fun h ↦ hp (Finset.mem_insert.mpr (Or.inl h))
        have hpS : p ∉ S := fun h ↦ hp (Finset.mem_insert.mpr (Or.inr h))
        rw [show B' p.1 p.2 = B₁ p.1 p.2 from updateCol_single_ne B₁ i₀ j₀ ε hne, hout₁ p hpS]

private lemma mul_three_sign {a b c : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) : a * b * c = 1 ∨ a * b * c = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num

private lemma neg_sign {a : ℝ} (ha : a = 1 ∨ a = -1) : -a = 1 ∨ -a = -1 := by
  rcases ha with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl (by norm_num)]

private lemma abs_sum_six_signs_le_four {t₁ t₂ t₃ t₄ t₅ t₆ : ℝ}
    (ht₁ : t₁ = 1 ∨ t₁ = -1) (ht₂ : t₂ = 1 ∨ t₂ = -1) (ht₃ : t₃ = 1 ∨ t₃ = -1)
    (ht₄ : t₄ = 1 ∨ t₄ = -1) (ht₅ : t₅ = 1 ∨ t₅ = -1) (ht₆ : t₆ = 1 ∨ t₆ = -1)
    (hprod : t₁ * t₂ * t₃ * t₄ * t₅ * t₆ = -1) :
    |t₁ + t₂ + t₃ + t₄ + t₅ + t₆| ≤ 4 := by
  rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;> rcases ht₃ with rfl | rfl <;>
    rcases ht₄ with rfl | rfl <;> rcases ht₅ with rfl | rfl <;> rcases ht₆ with rfl | rfl <;>
    first | (exfalso; norm_num at hprod; done) | norm_num

private lemma det_abs_le_four_of_sign_fin_three (B : Matrix (Fin 3) (Fin 3) ℝ)
    (hB : ∀ i j, B i j = 1 ∨ B i j = -1) : |B.det| ≤ 4 := by
  let t₁ := B 0 0 * B 1 1 * B 2 2
  let t₂ := -(B 0 0 * B 1 2 * B 2 1)
  let t₃ := -(B 0 1 * B 1 0 * B 2 2)
  let t₄ := B 0 1 * B 1 2 * B 2 0
  let t₅ := B 0 2 * B 1 0 * B 2 1
  let t₆ := -(B 0 2 * B 1 1 * B 2 0)
  have ht₁ : t₁ = 1 ∨ t₁ = -1 := mul_three_sign (hB 0 0) (hB 1 1) (hB 2 2)
  have ht₂ : t₂ = 1 ∨ t₂ = -1 := neg_sign (mul_three_sign (hB 0 0) (hB 1 2) (hB 2 1))
  have ht₃ : t₃ = 1 ∨ t₃ = -1 := neg_sign (mul_three_sign (hB 0 1) (hB 1 0) (hB 2 2))
  have ht₄ : t₄ = 1 ∨ t₄ = -1 := mul_three_sign (hB 0 1) (hB 1 2) (hB 2 0)
  have ht₅ : t₅ = 1 ∨ t₅ = -1 := mul_three_sign (hB 0 2) (hB 1 0) (hB 2 1)
  have ht₆ : t₆ = 1 ∨ t₆ = -1 := neg_sign (mul_three_sign (hB 0 2) (hB 1 1) (hB 2 0))
  have hsq : ∀ i j : Fin 3, (B i j) ^ 2 = 1 := fun i j ↦ by
    rcases hB i j with h | h <;> simp [h]
  have hprod : t₁ * t₂ * t₃ * t₄ * t₅ * t₆ = -1 := by
    have hid : t₁ * t₂ * t₃ * t₄ * t₅ * t₆ =
        -((B 0 0) ^ 2 * (B 0 1) ^ 2 * (B 0 2) ^ 2 * (B 1 0) ^ 2 * (B 1 1) ^ 2 *
          (B 1 2) ^ 2 * (B 2 0) ^ 2 * (B 2 1) ^ 2 * (B 2 2) ^ 2) := by
      simp only [t₁, t₂, t₃, t₄, t₅, t₆]; ring
    rw [hid]; simp [hsq]
  have hsum : B.det = t₁ + t₂ + t₃ + t₄ + t₅ + t₆ := by
    rw [Matrix.det_fin_three]; simp only [t₁, t₂, t₃, t₄, t₅, t₆]; ring
  rw [hsum]
  exact abs_sum_six_signs_le_four ht₁ ht₂ ht₃ ht₄ ht₅ ht₆ hprod

/-- Elementary Hadamard-extremal `3 × 3` determinant bound over `ℝ`: every `B : Matrix (Fin 3)
(Fin 3) ℝ` with `|B i j| ≤ 1` for all `i, j` satisfies `|B.det| ≤ 4`. Proved via coordinatewise
affine-linear replacement to `{-1, 1}^{3 × 3}` and product parity of the six signed monomials. -/
theorem det_abs_le_four_of_abs_le_one_fin_three (B : Matrix (Fin 3) (Fin 3) ℝ)
    (hB : ∀ i j, |B i j| ≤ 1) : |B.det| ≤ 4 := by
  obtain ⟨B', hB', _, hdet⟩ := exists_sign_matrix_det_ge B hB Finset.univ
  exact le_trans hdet
    (det_abs_le_four_of_sign_fin_three B' fun i j ↦ hB' (i, j) (Finset.mem_univ _))

/-! ### Section 3: The Real `3 × 3` Upper Bound (`≤ 2 * √2 < 3`) and Explicit Witnesses -/

/-- Unconditional `3 × 3` real complete-pivoting growth bound (Tornheim–Cryer):
`growthFactorSup (completePivotedSet 3 Set.univ) ≤ 2 * Real.sqrt 2`. -/
theorem growthFactorSup_completePivotedSet_three_le :
    growthFactorSup (completePivotedSet 3 (Set.univ : Set ℝ)) ≤ 2 * Real.sqrt 2 := by
  refine growthFactorSup_le (by positivity) fun A hA ↦ ?_
  -- Step 1: Normalize `B = (A 0 0)⁻¹ • A` so `B 0 0 = 1`, `|B i j| ≤ 1`, and `|B.det| ≤ 4`.
  have ha00 : A 0 0 ≠ 0 := hasNonzeroPivots_of_mem_completePivotedSet hA 0
  let B := (A 0 0)⁻¹ • A
  have hB : B ∈ completePivotedSet 3 (Set.univ : Set ℝ) :=
    smul_mem_completePivotedSet (inv_ne_zero ha00) (fun _ _ ↦ Set.mem_univ _) hA
  have hB00 : B 0 0 = 1 := by simp [B, ha00]
  have hB00_norm : ‖B ⟨0, by decide⟩ ⟨0, by decide⟩‖ = 1 := by
    change ‖B 0 0‖ = 1; rw [hB00, norm_one]
  have hBmax : geMaxNorm B = 1 := by
    rw [geMaxNorm_eq_norm_zero_zero (by decide : 0 < 3) hB, hB00_norm]
  have hB_le1 : ∀ i j : Fin 3, |B i j| ≤ 1 := fun i j ↦ by
    simpa [Real.norm_eq_abs, hBmax] using norm_apply_le_geMaxNorm B i j
  have hBdet : |B.det| ≤ 4 := det_abs_le_four_of_abs_le_one_fin_three B hB_le1
  -- Step 2: Bound the first pivot `p1 ≤ 2` via the leading `2 × 2` principal submatrix.
  let p1 := |geIter B 1 1 1|
  let p2 := |geIter B 2 2 2|
  have hp1_pos : 0 < p1 :=
    abs_pos.mpr (hasNonzeroPivots_of_mem_completePivotedSet hB 1)
  have hp1_le : p1 ≤ 2 := by
    let B₂ := B.submatrix (Fin.castLE (by decide : 2 ≤ 3)) (Fin.castLE (by decide : 2 ≤ 3))
    have hB₂ : B₂ ∈ completePivotedSet 2 (Set.univ : Set ℝ) :=
      submatrix_castLE_mem_completePivotedSet (by decide : 2 ≤ 3) hB
    have hgf₂ : growthFactor B₂ ≤ 2 := by
      simpa using growthFactor_le_two_pow_of_mem_partialPivotedSet
        (completePivotedSet_subset_partialPivotedSet 2 Set.univ hB₂)
    have hmax₂ : geMaxNorm B₂ = 1 := by
      rw [geMaxNorm_eq_norm_zero_zero (by decide : 0 < 2) hB₂]
      change ‖B 0 0‖ = 1; rw [hB00, norm_one]
    have hp1_le_gf : p1 ≤ geTraceMaxNorm B₂ := by
      have heq : geIter B₂ 1 1 1 = geIter B 1 1 1 := by
        rw [geIter_submatrix_castLE]; rfl
      simpa [p1, heq, Real.norm_eq_abs] using norm_geIter_le_geTraceMaxNorm B₂ 1 1 1
    rw [growthFactor_eq_div, hmax₂, div_one] at hgf₂
    exact le_trans hp1_le_gf hgf₂
  -- Step 3: Bound the second pivot `p2 ≤ 2 * p1` from the step-1 Schur update.
  have hp2_le : p2 ≤ 2 * p1 := by
    have hiter : geIter B 2 2 2 =
        geIter B 1 2 2 - geIter B 1 2 1 * geIter B 1 1 2 / geIter B 1 1 1 := by
      rw [geIter_succ, geStep_apply_of_lt (hk := (by decide : 1 < 3)) _ (by simp) (by simp)]
      rfl
    have h22 : |geIter B 1 2 2| ≤ p1 := by
      simpa [Real.norm_eq_abs] using hB.2.2 1 2 2 (by decide) (by decide)
    have h21 : |geIter B 1 2 1| ≤ p1 := by
      simpa [Real.norm_eq_abs] using hB.2.2 1 2 1 (by decide) le_rfl
    have h12 : |geIter B 1 1 2| ≤ p1 := by
      simpa [Real.norm_eq_abs] using hB.2.2 1 1 2 le_rfl (by decide)
    have hdiv : |geIter B 1 2 1 * geIter B 1 1 2 / geIter B 1 1 1| ≤ p1 := by
      rw [abs_div, abs_mul, div_le_iff₀ hp1_pos]
      simpa [sq] using mul_le_mul h21 h12 (abs_nonneg _) hp1_pos.le
    change |geIter B 2 2 2| ≤ 2 * p1
    rw [hiter]
    exact le_trans (abs_sub _ _) (by linarith)
  -- Step 4: Combine `p1 * p2 = |B.det| ≤ 4` and `p2 ≤ 2 * p1` to get `p2 ≤ 2 * √2`.
  have hprod : p1 * p2 = |B.det| := by
    rw [det_eq_prod_pivots (hasNonzeroPivots_of_mem_completePivotedSet hB), Fin.prod_univ_three]
    simp only [p1, p2, Fin.val_zero, geIter_zero, hB00, one_mul, Fin.val_one, Fin.val_two]
    rw [abs_mul]
  have hp2_sq : p2 ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
    calc p2 ^ 2 = p2 * p2 := sq p2
      _ ≤ (2 * p1) * p2 := mul_le_mul_of_nonneg_right hp2_le (abs_nonneg _)
      _ = 2 * (p1 * p2) := by ring
      _ ≤ 2 * 4 := by linarith [hBdet, hprod]
      _ = (2 * Real.sqrt 2) ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hp2_bound : p2 ≤ 2 * Real.sqrt 2 :=
    (abs_le_of_sq_le_sq' hp2_sq (by positivity)).2
  -- Step 5: Transfer the pivot bounds to `growthFactor A = growthFactor B`.
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  rw [← growthFactor_smul (inv_ne_zero ha00) A]
  change growthFactor B ≤ 2 * Real.sqrt 2
  rw [growthFactor_eq_sup_pivots_div (by decide : 0 < 3) hB, hB00_norm, div_one]
  refine ciSup_le fun k ↦ ?_
  fin_cases k
  · change |B 0 0| ≤ 2 * Real.sqrt 2; rw [hB00, abs_one]; linarith
  · change p1 ≤ 2 * Real.sqrt 2; exact le_trans hp1_le (by linarith)
  · change p2 ≤ 2 * Real.sqrt 2; exact hp2_bound

/-- Strict Cryer inequality in dimension `n = 3` over `ℝ`:
`growthFactorSup (completePivotedSet 3 Set.univ) < 3`. -/
theorem growthFactorSup_completePivotedSet_three_lt_three :
    growthFactorSup (completePivotedSet 3 (Set.univ : Set ℝ)) < 3 := by
  have hlt : 2 * Real.sqrt 2 < 3 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
  exact lt_of_le_of_lt growthFactorSup_completePivotedSet_three_le hlt

/-- Unconditional verification of Cryer's bound `g[CP_n(ℝ)] ≤ n` for all `n ≤ 3`. -/
theorem growthFactorSup_completePivotedSet_le_of_le_three {n : ℕ} (hn : n ≤ 3) :
    growthFactorSup (completePivotedSet n (Set.univ : Set ℝ)) ≤ n := by
  interval_cases n
  · refine growthFactorSup_le (by norm_num) fun A _ ↦ ?_
    have hA0 : A = 0 := Subsingleton.elim _ _
    subst hA0; simp
  · rw [growthFactorSup_completePivotedSet_one]; norm_num
  · rw [growthFactorSup_completePivotedSet_two]; norm_num
  · exact growthFactorSup_completePivotedSet_three_lt_three.le

/-- Day–Peterson `3 × 3` symmetric completely pivoted matrix over `ℝ` attaining growth factor
`9 / 4`. -/
@[expose] noncomputable def dayPetersonMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -1, -(1 / 2); -1, -(1 / 2), -1; -(1 / 2), -1, 1]

/-- Definitional unfolding of `Matrix.dayPetersonMatrix`. -/
theorem dayPetersonMatrix_def :
    dayPetersonMatrix = !![1, -1, -(1 / 2); -1, -(1 / 2), -1; -(1 / 2), -1, 1] := rfl

private lemma dayPetersonMatrix_geIter_one :
    geIter dayPetersonMatrix 1 =
      !![1, -1, -(1 / 2); -1, -(3 / 2), -(3 / 2); -(1 / 2), -(3 / 2), 3 / 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dayPetersonMatrix_def, geIter_succ, geStep_apply] <;>
    norm_num

private lemma dayPetersonMatrix_geIter_two :
    geIter dayPetersonMatrix 2 =
      !![1, -1, -(1 / 2); -1, -(3 / 2), -(3 / 2); -(1 / 2), -(3 / 2), 9 / 4] := by
  rw [geIter_succ, dayPetersonMatrix_geIter_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [geStep_apply]; norm_num

/-- `Matrix.dayPetersonMatrix` belongs to `completePivotedSet 3 Set.univ`. -/
theorem dayPetersonMatrix_mem_completePivotedSet :
    dayPetersonMatrix ∈ completePivotedSet 3 (Set.univ : Set ℝ) := by
  have hpiv : HasNonzeroPivots dayPetersonMatrix := fun k ↦ by
    fin_cases k
    · simp [dayPetersonMatrix_def]
    · simp [dayPetersonMatrix_geIter_one]
    · simp [dayPetersonMatrix_geIter_two]
  refine ⟨(isUnit_det_of_hasNonzeroPivots hpiv).ne_zero, fun _ _ ↦ Set.mem_univ _,
    fun k i j hik hjk ↦ ?_⟩
  fin_cases k
  · fin_cases i <;> fin_cases j <;> simp [dayPetersonMatrix_def] <;> norm_num
  · change ‖geIter dayPetersonMatrix 1 i j‖ ≤ ‖geIter dayPetersonMatrix 1 1 1‖
    rw [dayPetersonMatrix_geIter_one]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hik (by decide) | exact absurd hjk (by decide) | norm_num
  · have hi : i = 2 := Fin.le_antisymm (Fin.le_last i) hik
    have hj : j = 2 := Fin.le_antisymm (Fin.le_last j) hjk
    subst hi; subst hj; exact le_rfl

/-- Exact growth factor of `Matrix.dayPetersonMatrix`: `growthFactor dayPetersonMatrix = 9 / 4`. -/
theorem growthFactor_dayPetersonMatrix : growthFactor dayPetersonMatrix = 9 / 4 := by
  rw [growthFactor_eq_sup_pivots_div (by decide : 0 < 3) dayPetersonMatrix_mem_completePivotedSet]
  have h00 : ‖dayPetersonMatrix ⟨0, by decide⟩ ⟨0, by decide⟩‖ = 1 := by
    simp [dayPetersonMatrix_def]
  have hsup : (⨆ k : Fin 3, ‖geIter dayPetersonMatrix k.val k k‖) = 9 / 4 := le_antisymm
    (ciSup_le fun k ↦ by
      fin_cases k
      · simp [dayPetersonMatrix_def]; norm_num
      · simp [dayPetersonMatrix_geIter_one]; norm_num
      · simp [dayPetersonMatrix_geIter_two])
    (le_trans (by simp [dayPetersonMatrix_geIter_two])
      (le_ciSup (Set.finite_range fun k : Fin 3 ↦
        ‖geIter dayPetersonMatrix k.val k k‖).bddAbove 2))
  rw [hsup, h00, div_one]

/-- Day–Peterson `3 × 3` lower bound: `9 / 4 ≤ growthFactorSup (completePivotedSet 3 Set.univ)`. -/
theorem nine_div_four_le_growthFactorSup_completePivotedSet_three :
    (9 / 4 : ℝ) ≤ growthFactorSup (completePivotedSet 3 (Set.univ : Set ℝ)) := by
  have hbdd : BddAbove (growthFactor '' completePivotedSet 3 (Set.univ : Set ℝ)) :=
    ⟨4, fun _ ⟨_, hA, hgf⟩ ↦ hgf ▸ le_trans
      (growthFactor_le_two_pow_of_mem_partialPivotedSet
        (completePivotedSet_subset_partialPivotedSet 3 Set.univ hA)) (by norm_num)⟩
  exact growthFactor_dayPetersonMatrix ▸
    le_growthFactorSup hbdd dayPetersonMatrix_mem_completePivotedSet

/-- `4 × 4` Sylvester Hadamard matrix over `ℝ` attaining growth factor `4`. -/
@[expose] noncomputable def sylvesterHadamardFour : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1]

/-- Definitional unfolding of `Matrix.sylvesterHadamardFour`. -/
theorem sylvesterHadamardFour_def :
    sylvesterHadamardFour = !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1] := rfl

private lemma sylvesterHadamardFour_geIter_one :
    geIter sylvesterHadamardFour 1 =
      !![1, 1, 1, 1; 1, -2, 0, -2; 1, 0, -2, -2; 1, -2, -2, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sylvesterHadamardFour_def, geIter_succ, geStep_apply] <;>
    norm_num

private lemma sylvesterHadamardFour_geIter_two :
    geIter sylvesterHadamardFour 2 =
      !![1, 1, 1, 1; 1, -2, 0, -2; 1, 0, -2, -2; 1, -2, -2, 2] := by
  rw [geIter_succ, sylvesterHadamardFour_geIter_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [geStep_apply]; norm_num

private lemma sylvesterHadamardFour_geIter_three :
    geIter sylvesterHadamardFour 3 =
      !![1, 1, 1, 1; 1, -2, 0, -2; 1, 0, -2, -2; 1, -2, -2, 4] := by
  rw [geIter_succ, sylvesterHadamardFour_geIter_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [geStep_apply]; norm_num

/-- `Matrix.sylvesterHadamardFour` belongs to `completePivotedSet 4 Set.univ`. -/
theorem sylvesterHadamardFour_mem_completePivotedSet :
    sylvesterHadamardFour ∈ completePivotedSet 4 (Set.univ : Set ℝ) := by
  have hpiv : HasNonzeroPivots sylvesterHadamardFour := fun k ↦ by
    fin_cases k
    · simp [sylvesterHadamardFour_def]
    · simp [sylvesterHadamardFour_geIter_one]
    · simp [sylvesterHadamardFour_geIter_two]
    · simp [sylvesterHadamardFour_geIter_three]
  refine ⟨(isUnit_det_of_hasNonzeroPivots hpiv).ne_zero, fun _ _ ↦ Set.mem_univ _,
    fun k i j hik hjk ↦ ?_⟩
  fin_cases k
  · fin_cases i <;> fin_cases j <;> simp [sylvesterHadamardFour_def]
  · change ‖geIter sylvesterHadamardFour 1 i j‖ ≤ ‖geIter sylvesterHadamardFour 1 1 1‖
    rw [sylvesterHadamardFour_geIter_one]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hik (by decide) | exact absurd hjk (by decide) | norm_num
  · change ‖geIter sylvesterHadamardFour 2 i j‖ ≤ ‖geIter sylvesterHadamardFour 2 2 2‖
    rw [sylvesterHadamardFour_geIter_two]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hik (by decide) | exact absurd hjk (by decide) | norm_num
  · have hi : i = 3 := Fin.le_antisymm (Fin.le_last i) hik
    have hj : j = 3 := Fin.le_antisymm (Fin.le_last j) hjk
    subst hi; subst hj; exact le_rfl

/-- Exact growth factor of `Matrix.sylvesterHadamardFour`:
`growthFactor sylvesterHadamardFour = 4`. -/
theorem growthFactor_sylvesterHadamardFour : growthFactor sylvesterHadamardFour = 4 := by
  rw [growthFactor_eq_sup_pivots_div (by decide : 0 < 4)
    sylvesterHadamardFour_mem_completePivotedSet]
  have h00 : ‖sylvesterHadamardFour ⟨0, by decide⟩ ⟨0, by decide⟩‖ = 1 := by
    simp [sylvesterHadamardFour_def]
  have hsup : (⨆ k : Fin 4, ‖geIter sylvesterHadamardFour k.val k k‖) = 4 := le_antisymm
    (ciSup_le fun k ↦ by
      fin_cases k
      · simp [sylvesterHadamardFour_def]
      · simp [sylvesterHadamardFour_geIter_one]; norm_num
      · simp [sylvesterHadamardFour_geIter_two]; norm_num
      · simp [sylvesterHadamardFour_geIter_three])
    (le_trans (by simp [sylvesterHadamardFour_geIter_three])
      (le_ciSup (Set.finite_range fun k : Fin 4 ↦
        ‖geIter sylvesterHadamardFour k.val k k‖).bddAbove 3))
  rw [hsup, h00, div_one]

/-- Hadamard `4 × 4` lower bound: `4 ≤ growthFactorSup (completePivotedSet 4 Set.univ)`. -/
theorem four_le_growthFactorSup_completePivotedSet_four :
    (4 : ℝ) ≤ growthFactorSup (completePivotedSet 4 (Set.univ : Set ℝ)) := by
  have hbdd : BddAbove (growthFactor '' completePivotedSet 4 (Set.univ : Set ℝ)) :=
    ⟨8, fun _ ⟨_, hA, hgf⟩ ↦ hgf ▸ le_trans
      (growthFactor_le_two_pow_of_mem_partialPivotedSet
        (completePivotedSet_subset_partialPivotedSet 4 Set.univ hA)) (by norm_num)⟩
  exact growthFactor_sylvesterHadamardFour ▸
    le_growthFactorSup hbdd sylvesterHadamardFour_mem_completePivotedSet

/-! ### Section 4: Tornheim's Complex `3 × 3` Obstruction -/

private noncomputable def tornheimZ : ℂ :=
  (-1 + 2 * (Real.sqrt 2 : ℂ) * Complex.I) / 3

private lemma tornheimZ_re : tornheimZ.re = -1 / 3 := by
  simp [tornheimZ]

private lemma tornheimZ_im : tornheimZ.im = 2 * Real.sqrt 2 / 3 := by
  simp [tornheimZ]

private lemma tornheimZ_normSq : Complex.normSq tornheimZ = 1 := by
  rw [Complex.normSq_apply, tornheimZ_re, tornheimZ_im]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  nlinarith

private lemma norm_tornheimZ : ‖tornheimZ‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, tornheimZ_normSq, Real.sqrt_one]

private lemma tornheimZ_inv : tornheimZ⁻¹ = star tornheimZ := by
  refine inv_eq_of_mul_eq_one_right ?_
  change tornheimZ * starRingEnd ℂ tornheimZ = 1
  rw [Complex.mul_conj, tornheimZ_normSq, Complex.ofReal_one]

private lemma tornheimZ_sub_one_normSq : Complex.normSq (tornheimZ - 1) = 8 / 3 := by
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    tornheimZ_re, tornheimZ_im]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  nlinarith

private lemma norm_tornheimZ_sub_one : ‖tornheimZ - 1‖ = Real.sqrt (8 / 3) := by
  rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, tornheimZ_sub_one_normSq]

private lemma tornheimZ_sub_one_ne_zero : tornheimZ - 1 ≠ 0 := by
  intro h
  have hnorm := congrArg norm h
  rw [norm_zero, norm_tornheimZ_sub_one] at hnorm
  have hpos : (0 : ℝ) < Real.sqrt (8 / 3) := Real.sqrt_pos.mpr (by norm_num)
  linarith

private lemma norm_tornheimZ_inv_sub_one : ‖tornheimZ⁻¹ - 1‖ = Real.sqrt (8 / 3) := by
  have heq : tornheimZ⁻¹ - 1 = star (tornheimZ - 1) := by
    rw [tornheimZ_inv, star_sub, star_one]
  rw [heq, norm_star, norm_tornheimZ_sub_one]

private noncomputable def tornheimP2 : ℂ :=
  (tornheimZ - 1) - (tornheimZ⁻¹ - 1) * (tornheimZ⁻¹ - 1) / (tornheimZ - 1)

private lemma norm_tornheimP2 : ‖tornheimP2‖ = 16 / (3 * Real.sqrt 3) := by
  have hfac : tornheimP2 =
      (tornheimZ - tornheimZ⁻¹) * (tornheimZ + tornheimZ⁻¹ - 2) / (tornheimZ - 1) := by
    simp only [tornheimP2]
    rw [eq_div_iff tornheimZ_sub_one_ne_zero, sub_mul,
      div_mul_cancel₀ _ tornheimZ_sub_one_ne_zero]
    ring
  have hdiff : tornheimZ - tornheimZ⁻¹ = ((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [tornheimZ_inv, tornheimZ_re, tornheimZ_im]; ring
  have hsum : tornheimZ + tornheimZ⁻¹ - 2 = ((-8 / 3 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [tornheimZ_inv, tornheimZ_re, tornheimZ_im]; ring
  have hnorm_diff : ‖tornheimZ - tornheimZ⁻¹‖ = 4 * Real.sqrt 2 / 3 := by
    rw [hdiff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have hnorm_sum : ‖tornheimZ + tornheimZ⁻¹ - 2‖ = 8 / 3 := by
    rw [hsum, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hnorm_lhs : ‖tornheimP2‖ = (4 * Real.sqrt 2 / 3) * (8 / 3) / Real.sqrt (8 / 3) := by
    rw [hfac, norm_div, norm_mul, hnorm_diff, hnorm_sum, norm_tornheimZ_sub_one]
  rw [hnorm_lhs]
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  simp only [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8 / 3),
    Real.sq_sqrt zero_le_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- Tornheim's `3 × 3` complex completely pivoted matrix `!![1, 1, 1; 1, z, z⁻¹; 1, z⁻¹, z]` with
`z = (-1 + 2 * √2 * i) / 3`, demonstrating that Cryer's bound `g_3 ≤ 3` fails over `ℂ` since
`g(T_3) = 16 / (3 * √3) > 3`. -/
@[expose] noncomputable def tornheimComplexMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  let z : ℂ := (-1 + 2 * Real.sqrt 2 * Complex.I) / 3
  !![1, 1, 1; 1, z, z⁻¹; 1, z⁻¹, z]

/-- Definitional unfolding of `Matrix.tornheimComplexMatrix`. -/
theorem tornheimComplexMatrix_def :
    tornheimComplexMatrix =
      let z : ℂ := (-1 + 2 * Real.sqrt 2 * Complex.I) / 3
      !![1, 1, 1; 1, z, z⁻¹; 1, z⁻¹, z] := rfl

private lemma tornheimComplexMatrix_eq_z :
    tornheimComplexMatrix =
      !![1, 1, 1; 1, tornheimZ, tornheimZ⁻¹; 1, tornheimZ⁻¹, tornheimZ] := rfl

private lemma tornheimComplexMatrix_geIter_one :
    geIter tornheimComplexMatrix 1 =
      !![1, 1, 1; 1, tornheimZ - 1, tornheimZ⁻¹ - 1; 1, tornheimZ⁻¹ - 1, tornheimZ - 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tornheimComplexMatrix_eq_z, geIter_succ, geStep_apply]

private lemma tornheimComplexMatrix_geIter_two :
    geIter tornheimComplexMatrix 2 =
      !![1, 1, 1; 1, tornheimZ - 1, tornheimZ⁻¹ - 1; 1, tornheimZ⁻¹ - 1, tornheimP2] := by
  rw [geIter_succ, tornheimComplexMatrix_geIter_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [geStep_apply, tornheimP2]

/-- `Matrix.tornheimComplexMatrix` belongs to `completePivotedSet 3 Set.univ` over `ℂ`. -/
theorem tornheimComplexMatrix_mem_completePivotedSet :
    tornheimComplexMatrix ∈ completePivotedSet 3 (Set.univ : Set ℂ) := by
  have hp2_ne : tornheimP2 ≠ 0 := by
    intro h
    have hnorm := congrArg norm h
    rw [norm_zero, norm_tornheimP2] at hnorm
    have hpos : (0 : ℝ) < 16 / (3 * Real.sqrt 3) := by positivity
    linarith
  have hpiv : HasNonzeroPivots tornheimComplexMatrix := fun k ↦ by
    fin_cases k
    · simp [tornheimComplexMatrix_eq_z]
    · simp [tornheimComplexMatrix_geIter_one, tornheimZ_sub_one_ne_zero]
    · simp [tornheimComplexMatrix_geIter_two, hp2_ne]
  refine ⟨(isUnit_det_of_hasNonzeroPivots hpiv).ne_zero, fun _ _ ↦ Set.mem_univ _,
    fun k i j hik hjk ↦ ?_⟩
  fin_cases k
  · fin_cases i <;> fin_cases j <;> simp [tornheimComplexMatrix_eq_z, norm_tornheimZ]
  · change ‖geIter tornheimComplexMatrix 1 i j‖ ≤ ‖geIter tornheimComplexMatrix 1 1 1‖
    rw [tornheimComplexMatrix_geIter_one]
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hik (by decide)
      | exact absurd hjk (by decide)
      | simp [norm_tornheimZ_sub_one, norm_tornheimZ_inv_sub_one]
  · have hi : i = 2 := Fin.le_antisymm (Fin.le_last i) hik
    have hj : j = 2 := Fin.le_antisymm (Fin.le_last j) hjk
    subst hi; subst hj; exact le_rfl

/-- Exact growth factor of Tornheim's complex `3 × 3` matrix:
`growthFactor tornheimComplexMatrix = 16 / (3 * Real.sqrt 3)`. -/
theorem growthFactor_tornheimComplexMatrix :
    growthFactor tornheimComplexMatrix = 16 / (3 * Real.sqrt 3) := by
  rw [growthFactor_eq_sup_pivots_div (by decide : 0 < 3)
    tornheimComplexMatrix_mem_completePivotedSet]
  have h00 : ‖tornheimComplexMatrix ⟨0, by decide⟩ ⟨0, by decide⟩‖ = 1 := by
    simp [tornheimComplexMatrix_eq_z]
  have h1_le_p1 : 1 ≤ Real.sqrt (8 / 3) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hp1_le_p2 : Real.sqrt (8 / 3) ≤ 16 / (3 * Real.sqrt 3) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [Real.sq_sqrt (by norm_num), div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsup : (⨆ k : Fin 3, ‖geIter tornheimComplexMatrix k.val k k‖) =
      16 / (3 * Real.sqrt 3) :=
    le_antisymm
      (ciSup_le fun k ↦ by
        fin_cases k
        · change ‖tornheimComplexMatrix ⟨0, by decide⟩ ⟨0, by decide⟩‖ ≤ _
          rw [h00]; exact le_trans h1_le_p1 hp1_le_p2
        · simpa [tornheimComplexMatrix_geIter_one, norm_tornheimZ_sub_one] using hp1_le_p2
        · simp [tornheimComplexMatrix_geIter_two, norm_tornheimP2])
      (le_trans (by simp [tornheimComplexMatrix_geIter_two, norm_tornheimP2])
        (le_ciSup (Set.finite_range fun k : Fin 3 ↦
          ‖geIter tornheimComplexMatrix k.val k k‖).bddAbove 2))
  rw [hsup, h00, div_one]

/-- Tornheim's complex `3 × 3` matrix strictly exceeds Cryer's bound `3`:
`3 < growthFactor tornheimComplexMatrix`. -/
theorem three_lt_growthFactor_tornheimComplexMatrix :
    3 < growthFactor tornheimComplexMatrix := by
  rw [growthFactor_tornheimComplexMatrix, lt_div_iff₀ (by positivity)]
  have hsq : (3 * (3 * Real.sqrt 3)) ^ 2 < 16 ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 3]

/-- Over `ℂ`, Cryer's inequality fails already at `n = 3`:
`3 < growthFactorSup (completePivotedSet 3 Set.univ)`. -/
theorem three_lt_growthFactorSup_completePivotedSet_complex_three :
    3 < growthFactorSup (completePivotedSet 3 (Set.univ : Set ℂ)) := by
  have hbdd : BddAbove (growthFactor '' completePivotedSet 3 (Set.univ : Set ℂ)) :=
    ⟨4, fun _ ⟨_, hA, hgf⟩ ↦ hgf ▸ le_trans
      (growthFactor_le_two_pow_of_mem_partialPivotedSet
        (completePivotedSet_subset_partialPivotedSet 3 Set.univ hA)) (by norm_num)⟩
  exact lt_of_lt_of_le three_lt_growthFactor_tornheimComplexMatrix
    (le_growthFactorSup hbdd tornheimComplexMatrix_mem_completePivotedSet)

end Matrix
