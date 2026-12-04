module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hadamard Submatrix Discrepancy, Lindsey's Lemma, and Walsh Matrix Constructibility

This module proves Lindsey's submatrix discrepancy bound for row- and column-orthogonal real
matrices and for `Matrix.IsHadamard`, deduces non-monochromatic submatrix bounds (including the
Alon--Pudlák--Rödl--Savický `|A| = |B| > √n` lemma), constructs the `2 ^ m × 2 ^ m`
Sylvester--Walsh Hadamard matrices `PaperLib.Discrepancy.Walsh.walshMatrix m`, and certifies
deterministic multi-tape Turing machine constructibility of the flattened Boolean Walsh--Hadamard
table in time polynomial in `N` (hence time `2 ^ O(m)` at `N = 2 ^ m`) under standard Lean axioms.

## Main definitions

* `PaperLib.Discrepancy.Walsh.walshEntry`: binary inner-product parity `(-1) ^ ⟨i, j⟩₂` as a
  Boolean (`true` for `+1`, `false` for `-1`).
* `PaperLib.Discrepancy.Walsh.walshMatrix`: the `2 ^ m × 2 ^ m` real Sylvester--Walsh matrix with
  entries `if walshEntry i j then 1 else -1`.
* `PaperLib.Discrepancy.Walsh.walshTableBool`: flattened row-major `N × N` Boolean Walsh--Hadamard
  table.

## Main results

* `PaperLib.Discrepancy.Walsh.lindsey_sq_le_of_rowOrtho`,
  `PaperLib.Discrepancy.Walsh.lindsey_sq_le_of_colOrtho`,
  `PaperLib.Discrepancy.Walsh.lindsey_sq_le_of_isHadamard`: Lindsey's submatrix sum bound
  `(∑_{i ∈ A} ∑_{j ∈ B} M i j)² ≤ n · |A| · |B|`.
* `PaperLib.Discrepancy.Walsh.exists_pos_and_neg_of_isHadamard`,
  `PaperLib.Discrepancy.Walsh.exists_pos_and_neg_of_isHadamard_disjoint_sqrt_lt`: every `A × B`
  submatrix of an `n × n` real Hadamard matrix with `n < |A| · |B|` (in particular, disjoint `A, B`
  with `|A| = |B| > √n`) contains both `+1` and `-1`.
* `PaperLib.Discrepancy.Walsh.isHadamard_walshMatrix`: `(walshMatrix m).IsHadamard` for every
  `m : ℕ`.
* `PaperLib.Discrepancy.Walsh.computableInPolyTime_walshEntry`,
  `PaperLib.Discrepancy.Walsh.computableInPolyTime_walshTableBool`,
  `PaperLib.Discrepancy.Walsh.exists_computableInO_walshTableBool_two_pow`: multi-tape
  polynomial-time and `2 ^ O(m)`-time constructibility of Walsh--Hadamard matrices.

## References

* J. L. Walsh, *A closed set of normal orthogonal functions*, American Journal of Mathematics
  45(1):5--24, 1923, doi:10.2307/2387224.
* N. Alon, *Eigenvalues, geometric expanders, sorting in rounds, and Ramsey theory*, Combinatorica
  6(3):207--219, 1986, doi:10.1007/BF02579382.
* P. Frankl, V. Rödl, and R. M. Wilson, *The number of submatrices of a given type in a Hadamard
  matrix and related results*, Journal of Combinatorial Theory, Series B 44(3):317--328, 1988,
  doi:10.1016/0095-8956(88)90040-8.
* P. Pudlák, V. Rödl, and P. Savický, *Graph complexity*, Acta Informatica 25(5):515--535, 1988,
  doi:10.1007/BF00279952.
-/

public section

namespace PaperLib.Discrepancy.Walsh

open Matrix Turing.MultiTapeTM

section Lindsey

private lemma sq_sum_le_card_mul_sum_sq_real {β : Type*} (B : Finset β) (f : β → ℝ) :
    (∑ j ∈ B, f j) ^ 2 ≤ (B.card : ℝ) * ∑ j ∈ B, f j ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ a ∈ B, ∑ b ∈ B, (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (∑ a ∈ B, ∑ b ∈ B, (f a - f b) ^ 2) =
      2 * ((B.card : ℝ) * ∑ j ∈ B, f j ^ 2 - (∑ j ∈ B, f j) ^ 2) := by
    have h1 : ∀ a ∈ B, (∑ b ∈ B, (f a - f b) ^ 2) =
        (B.card : ℝ) * f a ^ 2 - 2 * f a * (∑ b ∈ B, f b) + ∑ b ∈ B, f b ^ 2 := fun a _ ↦ by
      have : ∀ b : β, (f a - f b) ^ 2 = f a ^ 2 - 2 * f a * f b + f b ^ 2 := fun _ ↦ by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : (∑ x ∈ B, 2 * f x * ∑ b ∈ B, f b) = 2 * (∑ j ∈ B, f j) ^ 2 := by
      have : ∀ x : β, 2 * f x * (∑ b ∈ B, f b) = f x * (2 * ∑ b ∈ B, f b) := fun _ ↦ by ring
      simp only [this, ← Finset.sum_mul]; ring
    rw [hmid]; ring
  linarith

/-- Lindsey's lemma for row-orthogonal real matrices: if the rows of `M : α → β → ℝ` are pairwise
orthogonal with squared `ℓ₂`-norm `Fintype.card β`, then the squared submatrix sum over `A × B` is
at most `Fintype.card β * A.card * B.card`. -/
theorem lindsey_sq_le_of_rowOrtho {α β : Type*} [DecidableEq α] [Fintype β] {M : α → β → ℝ}
    (hM : ∀ i j, ∑ k : β, M i k * M j k = if i = j then (Fintype.card β : ℝ) else 0)
    (A : Finset α) (B : Finset β) :
    (∑ i ∈ A, ∑ j ∈ B, M i j) ^ 2 ≤ (Fintype.card β : ℝ) * (A.card : ℝ) * (B.card : ℝ) := by
  calc
    (∑ i ∈ A, ∑ j ∈ B, M i j) ^ 2
      = (∑ j ∈ B, ∑ i ∈ A, M i j) ^ 2 := by rw [Finset.sum_comm]
    _ ≤ (B.card : ℝ) * ∑ j ∈ B, (∑ i ∈ A, M i j) ^ 2 :=
        sq_sum_le_card_mul_sum_sq_real B fun j ↦ ∑ i ∈ A, M i j
    _ ≤ (B.card : ℝ) * ∑ k : β, (∑ i ∈ A, M i k) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
          (Nat.cast_nonneg _)
    _ = (B.card : ℝ) * ∑ i₁ ∈ A, ∑ i₂ ∈ A, ∑ k : β, M i₁ k * M i₂ k := by
        congr 1
        calc
          ∑ k : β, (∑ i ∈ A, M i k) ^ 2
            = ∑ k : β, ∑ i₁ ∈ A, ∑ i₂ ∈ A, M i₁ k * M i₂ k :=
                Finset.sum_congr rfl fun _ _ ↦ by
                  rw [sq, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
          _ = ∑ i₁ ∈ A, ∑ i₂ ∈ A, ∑ k : β, M i₁ k * M i₂ k := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = (B.card : ℝ) * ∑ i₁ ∈ A, ∑ i₂ ∈ A,
          (if i₁ = i₂ then (Fintype.card β : ℝ) else 0) := by
        congr 1
        exact Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ hM i₁ i₂
    _ = (Fintype.card β : ℝ) * (A.card : ℝ) * (B.card : ℝ) := by
        have hinner : ∀ i₁ ∈ A, (∑ i₂ ∈ A, if i₁ = i₂ then (Fintype.card β : ℝ) else 0) =
            (Fintype.card β : ℝ) := fun i₁ hi₁ ↦ by simp [hi₁]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
        ring

/-- Lindsey's lemma for column-orthogonal real matrices. -/
theorem lindsey_sq_le_of_colOrtho {α β : Type*} [Fintype α] [DecidableEq β] {M : α → β → ℝ}
    (hM : ∀ i j, ∑ k : α, M k i * M k j = if i = j then (Fintype.card α : ℝ) else 0)
    (A : Finset α) (B : Finset β) :
    (∑ i ∈ A, ∑ j ∈ B, M i j) ^ 2 ≤ (Fintype.card α : ℝ) * (A.card : ℝ) * (B.card : ℝ) := by
  rw [Finset.sum_comm]
  simpa only [mul_right_comm] using lindsey_sq_le_of_rowOrtho (M := fun j i ↦ M i j) hM B A

private lemma rowOrtho_of_isHadamard {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.IsHadamard) (i j : n) :
    ∑ k : n, H i k * H j k = if i = j then (Fintype.card n : ℝ) else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using congr($hH.mul_conjTranspose i j)

private lemma abs_eq_one_of_isHadamard {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.IsHadamard) (i j : n) : |H i j| = 1 := by
  rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j) with h | h <;> simp [h]

/-- Lindsey's discrepancy inequality for any real Hadamard matrix `H : Matrix n n ℝ`:
`(∑_{i ∈ A} ∑_{j ∈ B} H i j)² ≤ |n| · |A| · |B|`. -/
theorem lindsey_sq_le_of_isHadamard {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.IsHadamard) (A B : Finset n) :
    (∑ i ∈ A, ∑ j ∈ B, H i j) ^ 2 ≤ (Fintype.card n : ℝ) * (A.card : ℝ) * (B.card : ℝ) :=
  lindsey_sq_le_of_rowOrtho (rowOrtho_of_isHadamard hH) A B

private lemma exists_pos_and_neg_of_sq_lt {α β : Type*} {M : α → β → ℝ}
    (habs : ∀ i j, |M i j| = 1) {A : Finset α} {B : Finset β}
    (hsq : (∑ i ∈ A, ∑ j ∈ B, M i j) ^ 2 < ((A.card : ℝ) * (B.card : ℝ)) ^ 2) :
    (∃ i ∈ A, ∃ j ∈ B, M i j = 1) ∧ (∃ i ∈ A, ∃ j ∈ B, M i j = -1) := by
  refine ⟨?_, ?_⟩
  · by_contra hno
    push Not at hno
    have hneg : ∀ i ∈ A, ∀ j ∈ B, M i j = -1 := fun i hi j hj ↦
      ((abs_eq zero_le_one).mp (habs i j)).resolve_left (hno i hi j hj)
    have hsum : ∑ i ∈ A, ∑ j ∈ B, M i j = -((A.card : ℝ) * (B.card : ℝ)) := by
      rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hneg i hi j hj]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum, neg_sq] at hsq
    exact lt_irrefl _ hsq
  · by_contra hno
    push Not at hno
    have hpos : ∀ i ∈ A, ∀ j ∈ B, M i j = 1 := fun i hi j hj ↦
      ((abs_eq zero_le_one).mp (habs i j)).resolve_right (hno i hi j hj)
    have hsum : ∑ i ∈ A, ∑ j ∈ B, M i j = (A.card : ℝ) * (B.card : ℝ) := by
      rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hpos i hi j hj]
      simp
    rw [hsum] at hsq
    exact lt_irrefl _ hsq

/-- Any `A × B` submatrix of a row-orthogonal `±1` matrix `M : α → β → ℝ` with
`Fintype.card β < A.card * B.card` contains both `+1` and `-1`. -/
theorem exists_pos_and_neg_of_rowOrtho {α β : Type*} [DecidableEq α] [Fintype β]
    {M : α → β → ℝ} (habs : ∀ i j, |M i j| = 1)
    (hM : ∀ i j, ∑ k : β, M i k * M j k = if i = j then (Fintype.card β : ℝ) else 0)
    {A : Finset α} {B : Finset β} (hAB : Fintype.card β < A.card * B.card) :
    (∃ i ∈ A, ∃ j ∈ B, M i j = 1) ∧ (∃ i ∈ A, ∃ j ∈ B, M i j = -1) := by
  have hle := lindsey_sq_le_of_rowOrtho hM A B
  have hpos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := by
    exact_mod_cast Nat.zero_lt_of_lt hAB
  have hlt_r : (Fintype.card β : ℝ) < (A.card : ℝ) * (B.card : ℝ) := by exact_mod_cast hAB
  exact exists_pos_and_neg_of_sq_lt habs (by nlinarith)

/-- Any `A × B` submatrix of a real Hadamard matrix `H : Matrix n n ℝ` with
`Fintype.card n < A.card * B.card` contains both `+1` and `-1` (without assuming `Disjoint A B` or
`A.card = B.card`). -/
theorem exists_pos_and_neg_of_isHadamard {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHadamard) {A B : Finset n}
    (hAB : Fintype.card n < A.card * B.card) :
    (∃ i ∈ A, ∃ j ∈ B, H i j = 1) ∧ (∃ i ∈ A, ∃ j ∈ B, H i j = -1) :=
  exists_pos_and_neg_of_rowOrtho (abs_eq_one_of_isHadamard hH) (rowOrtho_of_isHadamard hH) hAB

/-- **Alon--Pudlák--Rödl--Savický non-monochromatic submatrix lemma**: for any real Hadamard matrix
`H : Matrix n n ℝ` and disjoint subsets `A, B : Finset n` with `A.card = B.card` and
`√(Fintype.card n) < A.card`, the submatrix `H[A, B]` attains both `+1` and `-1`. -/
theorem exists_pos_and_neg_of_isHadamard_disjoint_sqrt_lt {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHadamard) {A B : Finset n} (hdisj : Disjoint A B)
    (hcard : A.card = B.card) (hsqrt : √(Fintype.card n : ℝ) < (A.card : ℝ)) :
    (∃ i ∈ A, ∃ j ∈ B, i ≠ j ∧ H i j = 1) ∧ (∃ i ∈ A, ∃ j ∈ B, i ≠ j ∧ H i j = -1) := by
  have hApos : 0 < (A.card : ℝ) := (Real.sqrt_nonneg _).trans_lt hsqrt
  have hsq : (Fintype.card n : ℝ) < (A.card : ℝ) ^ 2 := (Real.sqrt_lt' hApos).mp hsqrt
  have hAB : Fintype.card n < A.card * B.card := by
    have hr : (Fintype.card n : ℝ) < ((A.card * B.card : ℕ) : ℝ) := by simpa [hcard, sq] using hsq
    exact_mod_cast hr
  obtain ⟨⟨i₁, hi₁, j₁, hj₁, h1⟩, ⟨i₂, hi₂, j₂, hj₂, hm1⟩⟩ :=
    exists_pos_and_neg_of_isHadamard hH hAB
  exact ⟨⟨i₁, hi₁, j₁, hj₁, fun h ↦ Finset.disjoint_left.mp hdisj hi₁ (h ▸ hj₁), h1⟩,
    ⟨i₂, hi₂, j₂, hj₂, fun h ↦ Finset.disjoint_left.mp hdisj hi₂ (h ▸ hj₂), hm1⟩⟩

end Lindsey

section SylvesterWalsh

/-- Boolean Walsh--Hadamard entry `(-1) ^ ⟨i, j⟩₂` (`true` for `+1`, `false` for `-1`), defined by
recursive low-bit binary inner-product parity. -/
def walshEntry (i j : ℕ) : Bool :=
  if i = 0 ∨ j = 0 then true
  else xor (decide (i % 2 = 1 ∧ j % 2 = 1)) (walshEntry (i / 2) (j / 2))
termination_by i

/-- Left zero evaluation of `walshEntry`. -/
@[simp] theorem walshEntry_zero_left (j : ℕ) : walshEntry 0 j = true := by
  rw [walshEntry]; simp

/-- Right zero evaluation of `walshEntry`. -/
@[simp] theorem walshEntry_zero_right (i : ℕ) : walshEntry i 0 = true := by
  rw [walshEntry]; simp

/-- Low-bit recurrence for `walshEntry` on arbitrary natural numbers. -/
theorem walshEntry_step (i j : ℕ) :
    walshEntry i j = xor (decide (i % 2 = 1 ∧ j % 2 = 1)) (walshEntry (i / 2) (j / 2)) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · conv_lhs => rw [walshEntry]
      simp [hi.ne', hj.ne']

/-- Symmetry of `walshEntry`. -/
theorem walshEntry_symm (i j : ℕ) : walshEntry i j = walshEntry j i := by
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · rw [walshEntry_step i j, walshEntry_step j i, ih (i / 2) (Nat.div_lt_self hi (by norm_num))]
      simp only [and_comm]

/-- The `2 ^ m × 2 ^ m` real Sylvester--Walsh matrix with `(i, j)`-entry `+1` when
`walshEntry i j = true` and `-1` when `walshEntry i j = false`. -/
@[expose] def walshMatrix (m : ℕ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ :=
  Matrix.of fun i j ↦ if walshEntry i.1 j.1 then 1 else -1

/-- Entry lookup in `walshMatrix m`. -/
@[simp] theorem walshMatrix_apply (m : ℕ) (i j : Fin (2 ^ m)) :
    walshMatrix m i j = if walshEntry i.1 j.1 then 1 else -1 := rfl

private def finTwoMulEquiv (m : ℕ) : Fin 2 × Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) where
  toFun p := ⟨2 * p.2.1 + p.1.1, by have := p.1.2; have := p.2.2; rw [Nat.pow_succ']; omega⟩
  invFun k := (⟨k.1 % 2, Nat.mod_lt _ (by norm_num)⟩,
    ⟨k.1 / 2, by rw [Nat.div_lt_iff_lt_mul (by norm_num), ← Nat.pow_succ]; exact k.2⟩)
  left_inv p := by
    rcases p with ⟨a, b⟩
    have ha : a.1 < 2 := a.2
    ext <;> dsimp <;> omega
  right_inv k := by
    ext; dsimp; omega

private lemma isHadamard_walshTwo :
    (Matrix.of (fun a b : Fin 2 ↦ if a = 1 ∧ b = 1 then (-1 : ℝ) else 1)).IsHadamard := by
  let H₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ if a = 1 ∧ b = 1 then -1 else 1
  have hentry : ∀ a b : Fin 2, H₂ a b ∈ unitary ℝ := fun a b ↦ by
    rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
    dsimp [H₂]
    split_ifs <;> simp
  have hmul : H₂ * H₂ᴴ = (Fintype.card (Fin 2) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      (dsimp [H₂, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
       rw [Fin.sum_univ_two]; norm_num)
  have hcmul : H₂ᴴ * H₂ = (Fintype.card (Fin 2) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      (dsimp [H₂, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
       rw [Fin.sum_univ_two]; norm_num)
  exact ⟨hentry, hmul, hcmul⟩

/-- For every `m : ℕ`, `walshMatrix m` is a `2 ^ m × 2 ^ m` real Hadamard matrix. -/
theorem isHadamard_walshMatrix : ∀ m : ℕ, (walshMatrix m).IsHadamard
  | 0 => by
      refine ⟨fun i j ↦ ?_, ?_, ?_⟩
      · fin_cases i; fin_cases j; simp [walshMatrix]
      · ext i j; fin_cases i; fin_cases j; simp [walshMatrix, Matrix.mul_apply]
      · ext i j; fin_cases i; fin_cases j; simp [walshMatrix, Matrix.mul_apply]
  | m + 1 => by
      open scoped Kronecker in
      let H₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ if a = 1 ∧ b = 1 then -1 else 1
      have hk : (H₂ ⊗ₖ walshMatrix m).IsHadamard :=
        isHadamard_walshTwo.kronecker (isHadamard_walshMatrix m)
      have hre : (Matrix.reindex (finTwoMulEquiv m) (finTwoMulEquiv m)
          (H₂ ⊗ₖ walshMatrix m)).IsHadamard :=
        hk.reindex (finTwoMulEquiv m) (finTwoMulEquiv m)
      have heq : Matrix.reindex (finTwoMulEquiv m) (finTwoMulEquiv m)
          (H₂ ⊗ₖ walshMatrix m) = walshMatrix (m + 1) := by
        ext i j
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
          walshMatrix_apply, H₂, Matrix.of_apply]
        have hi1 : ((finTwoMulEquiv m).symm i).1 = 1 ↔ i.1 % 2 = 1 := by
          simp [finTwoMulEquiv, Fin.ext_iff]
        have hj1 : ((finTwoMulEquiv m).symm j).1 = 1 ↔ j.1 % 2 = 1 := by
          simp [finTwoMulEquiv, Fin.ext_iff]
        have hi2 : ((finTwoMulEquiv m).symm i).2.1 = i.1 / 2 := rfl
        have hj2 : ((finTwoMulEquiv m).symm j).2.1 = j.1 / 2 := rfl
        rw [walshEntry_step i.1 j.1, hi2, hj2]
        by_cases hi : i.1 % 2 = 1 <;> by_cases hj : j.1 % 2 = 1 <;>
          cases walshEntry (i.1 / 2) (j.1 / 2) <;> simp [hi, hj, hi1, hj1]
      exact heq ▸ hre

/-- Every `A × B` submatrix of `walshMatrix m` with `2 ^ m < A.card * B.card` attains both
`walshEntry = true` (`+1`) and `walshEntry = false` (`-1`). -/
theorem walshEntry_nonmonochromatic_of_card_mul_gt (m : ℕ) {A B : Finset (Fin (2 ^ m))}
    (hAB : 2 ^ m < A.card * B.card) :
    (∃ i ∈ A, ∃ j ∈ B, walshEntry i.1 j.1 = true) ∧
      (∃ i ∈ A, ∃ j ∈ B, walshEntry i.1 j.1 = false) := by
  obtain ⟨⟨i₁, hi₁, j₁, hj₁, h1⟩, ⟨i₂, hi₂, j₂, hj₂, hm1⟩⟩ :=
    exists_pos_and_neg_of_isHadamard (isHadamard_walshMatrix m) (by simpa using hAB)
  refine ⟨⟨i₁, hi₁, j₁, hj₁, ?_⟩, ⟨i₂, hi₂, j₂, hj₂, ?_⟩⟩
  · rw [walshMatrix_apply] at h1
    cases hb : walshEntry i₁.1 j₁.1
    · rw [hb] at h1; norm_num at h1
    · rfl
  · rw [walshMatrix_apply] at hm1
    cases hb : walshEntry i₂.1 j₂.1
    · rfl
    · rw [hb] at hm1; norm_num at hm1

end SylvesterWalsh

section Constructibility

private def bitsParity : List Bool → List Bool → Bool
  | [], _ => true
  | _, [] => true
  | a :: as, b :: bs => xor (a && b) (bitsParity as bs)

private lemma bits_of_pos {n : ℕ} (hn : 0 < n) :
    n.bits = decide (n % 2 = 1) :: (n / 2).bits := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 0 < m := by omega
    have hdiv : 2 * m / 2 = m := by omega
    have hmod : decide (2 * m % 2 = 1) = false := decide_eq_false (by omega)
    rw [hdiv, hmod]
    exact Nat.bit0_bits m hm.ne'
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    have hmod : decide ((2 * m + 1) % 2 = 1) = true := decide_eq_true (by omega)
    rw [hdiv, hmod]
    exact Nat.bit1_bits m

private lemma walshEntry_eq_bitsParity (i j : ℕ) :
    walshEntry i j = bitsParity i.bits j.bits := by
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have hz : (0 : ℕ).bits = [] := rfl
      rw [walshEntry_zero_left, hz, bitsParity]
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · have hz : (0 : ℕ).bits = [] := rfl
        rw [walshEntry_zero_right, hz]
        cases i.bits <;> rfl
      · rw [walshEntry_step, ih (i / 2) (Nat.div_lt_self hi (by norm_num)) (j / 2),
          bits_of_pos hi, bits_of_pos hj, bitsParity, Bool.decide_and]

private lemma bitsParity_eq_foldl (as bs : List Bool) (k : ℕ) (hk : as.length ≤ k) :
    bitsParity as bs =
      (List.range k).foldl (fun acc r ↦ xor acc (as.getD r false && bs.getD r false)) true := by
  have hgen : ∀ (m : ℕ) (xs ys : List Bool) (init : Bool), xs.length ≤ m →
      (List.range m).foldl (fun acc r ↦ xor acc (xs.getD r false && ys.getD r false)) init =
        xor init (!bitsParity xs ys) := by
    intro m
    induction m with
    | zero =>
      intro xs ys init hxs
      cases xs with
      | nil => cases init <;> rfl
      | cons _ _ => simp at hxs
    | succ m ih =>
      intro xs ys init hxs
      rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      cases xs with
      | nil =>
        have hnil : ∀ l : List ℕ, ∀ b : Bool,
            l.foldl (fun acc r ↦ xor acc (false && ys.getD (r + 1) false)) b = b := by
          intro l; induction l with
          | nil => intro b; rfl
          | cons _ t iht =>
            intro b
            have hxb : xor b false = b := by cases b <;> rfl
            rw [List.foldl_cons, Bool.false_and, hxb]
            exact iht b
        have hxi : xor init false = init := by cases init <;> rfl
        rw [List.getD_nil, Bool.false_and, hxi]
        have hstep : (List.range m).foldl
            (fun acc r ↦ xor acc ([].getD (r + 1) false && ys.getD (r + 1) false)) init = init := by
          simpa only [List.getD_nil] using hnil (List.range m) init
        rw [hstep]
        cases init <;> rfl
      | cons x xt =>
        cases ys with
        | nil =>
          have hnil : ∀ l : List ℕ, ∀ b : Bool,
              l.foldl (fun acc r ↦ xor acc (xt.getD r false && false)) b = b := by
            intro l; induction l with
            | nil => intro b; rfl
            | cons _ t iht =>
              intro b
              have hxb : xor b false = b := by cases b <;> rfl
              rw [List.foldl_cons, Bool.and_false, hxb]
              exact iht b
          have hxi : xor init false = init := by cases init <;> rfl
          rw [List.getD_nil, Bool.and_false, hxi]
          have hstep : (List.range m).foldl
              (fun acc r ↦ xor acc ((x :: xt).getD (r + 1) false && [].getD (r + 1) false)) init =
              init := by
            simpa only [List.getD_cons_succ, List.getD_nil] using hnil (List.range m) init
          rw [hstep]
          cases init <;> rfl
        | cons y yt =>
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          rw [ih xt yt (xor init (x && y)) (by simpa using hxs), bitsParity]
          cases init <;> cases x <;> cases y <;> cases bitsParity xt yt <;> rfl
  rw [hgen k as bs true hk]
  cases bitsParity as bs <;> rfl

/-- Binary inner-product parity `walshEntry` is computable in polynomial time on multi-tape Turing
machines even for binary-encoded inputs `(i, j)`. -/
@[fun_prop]
theorem computableInPolyTime_walshEntry :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ walshEntry p.1 p.2)
      (encPair encNat encNat) encBool := by
  let encIn := encPair encNat encNat
  have hbits1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1.bits) encIn encBits :=
    (ComputableInPolyTime.of_eq (encIn := encNat) (encOut := encBits) fun _ ↦ rfl).comp
      (ComputableInPolyTime.fst encNat encNat)
  have hbits2 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2.bits) encIn encBits :=
    (ComputableInPolyTime.of_eq (encIn := encNat) (encOut := encBits) fun _ ↦ rfl).comp
      (ComputableInPolyTime.snd encNat encNat)
  have hlen : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1.bits.length) encIn encUnary :=
    ComputableInPolyTime.length_bits_comp hbits1
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × Bool) × ℕ ↦
        xor q.1.2 (q.1.1.1.bits.getD q.2 false && q.1.1.2.bits.getD q.2 false))
      (encPair (encPair encIn encBool) encUnary) encBool := by
    have hq := ComputableInPolyTime.id' (encIn := encPair (encPair encIn encBool) encUnary)
    have hb1 := ComputableInPolyTime.bitsGetDWithInput (hbits1.comp hq.fst'.fst') hq.snd' false
    have hb2 := ComputableInPolyTime.bitsGetDWithInput (hbits2.comp hq.fst'.fst') hq.snd' false
    exact ComputableInPolyTime.bool_xor.comp
      (hq.fst'.snd'.prod (ComputableInPolyTime.bool_and' hb1 hb2))
  have hfold := ComputableInPolyTime.foldlWith (encA := encUnary) (encB := encBool)
    (step := fun p acc r ↦ xor acc (p.1.bits.getD r false && p.2.bits.getD r false))
    ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hlen) (ComputableInPolyTime.const true) hstep
    (B := fun _ ↦ 2) (.const 2) (fun _ _ _ ↦ by
      generalize List.foldl _ _ _ = b; cases b <;> decide)
  exact hfold.of_enc_eq fun p ↦ by
    dsimp only [Function.comp]
    rw [walshEntry_eq_bitsParity, bitsParity_eq_foldl p.1.bits p.2.bits p.1.bits.length le_rfl]

/-- Compositional `fun_prop` rule for `walshEntry` on unary-encoded indices. -/
@[fun_prop]
theorem computableInPolyTime_walshEntry_unary {α : Type} {enc : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x ↦ walshEntry (f x) (g x)) enc encBool :=
  computableInPolyTime_walshEntry.comp
    ((ComputableInPolyTime.unary_to_binary.comp hf).prod
      (ComputableInPolyTime.unary_to_binary.comp hg))

/-- Flattened row-major `N × N` Boolean Walsh--Hadamard table listing `walshEntry i j` for
`0 ≤ i, j < N`. -/
@[expose] def walshTableBool (N : ℕ) : List Bool :=
  (List.range N).flatMap fun i ↦ (List.range N).map fun j ↦ walshEntry i j

/-- Length of `walshTableBool N` is `N * N`. -/
@[simp] theorem length_walshTableBool (N : ℕ) : (walshTableBool N).length = N * N := by
  simp [walshTableBool]

/-- Indexed lookup in `walshTableBool N` at row `i < N` and column `j < N` equals
`walshEntry i j`. -/
theorem walshTableBool_getD {N i j : ℕ} (hi : i < N) (hj : j < N) :
    (walshTableBool N).getD (i * N + j) false = walshEntry i j := by
  have haux : ∀ a : ℕ, i < a →
      ((List.range a).flatMap fun r ↦ (List.range N).map fun c ↦ walshEntry r c).getD
        (i * N + j) false = walshEntry i j := by
    intro a ha
    induction a with
    | zero => omega
    | succ a ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hlen : ((List.range a).flatMap fun r ↦
          (List.range N).map fun c ↦ walshEntry r c).length = a * N := by
        simp
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ha) with hlt | heq
      · have hidx : i * N + j < a * N := by
          calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
            _ = (i + 1) * N := (Nat.succ_mul i N).symm
            _ ≤ a * N := Nat.mul_le_mul_right N hlt
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hidx),
          ← List.getD_eq_getElem?_getD]
        exact ih hlt
      · subst heq
        have hge : i * N ≤ i * N + j := Nat.le_add_right _ _
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (hlen ▸ hge), hlen,
          Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hj, Option.map_some,
          Option.getD_some]
  exact haux N hi

/-- At `N = 2 ^ m`, entry `i * 2 ^ m + j` of `walshTableBool (2 ^ m)` encodes `walshMatrix m i j`
(`true` for `+1`, `false` for `-1`). -/
theorem walshMatrix_eq_ite_walshTableBool (m : ℕ) (i j : Fin (2 ^ m)) :
    walshMatrix m i j =
      if (walshTableBool (2 ^ m)).getD (i.1 * 2 ^ m + j.1) false then 1 else -1 := by
  rw [walshTableBool_getD i.2 j.2, walshMatrix_apply]

/-- Uniform multi-tape polynomial-time constructibility of `walshTableBool`: on input `N` in unary,
a deterministic multi-tape Turing machine outputs the full flattened `N × N` Walsh--Hadamard table
in time polynomial in `N`. -/
@[fun_prop]
theorem computableInPolyTime_walshTableBool :
    ComputableInPolyTime walshTableBool encUnary encBits := by
  have hlist : ComputableInPolyTime walshTableBool encUnary (encList encBool) := by
    unfold walshTableBool
    fun_prop
  exact (bits_encList_polyTime encBool).2.comp hlist

/-- **Walsh's `2 ^ poly(m)` Hadamard construction**: on input `m` (encoded in unary), a
deterministic multi-tape Turing machine constructs the full `2 ^ m × 2 ^ m` Boolean
Walsh--Hadamard table `walshTableBool (2 ^ m)` within time and space
`C * 2 ^ (D * m) * (m + 1) ^ D` for fixed constants `C, D : ℕ`. -/
theorem exists_computableInO_walshTableBool_two_pow :
    ∃ C D : ℕ, ComputableInO (fun m : ℕ ↦ walshTableBool (2 ^ m)) encUnary encBits
      (fun m ↦ C * 2 ^ (D * m) * (m + 1) ^ D)
      (fun m ↦ C * 2 ^ (D * m) * (m + 1) ^ D) := by
  have hf : ComputableInPolyTime (fun p : ℕ × ℕ ↦ walshTableBool p.2)
      (encPair encUnary encUnary) encBits :=
    computableInPolyTime_walshTableBool.comp (ComputableInPolyTime.snd encUnary encUnary)
  obtain ⟨C, D, h⟩ := hf.exists_computableInO_pad (ComputableInPolyTime.id' (encIn := encUnary))
  refine ⟨C, D, ?_⟩
  simpa only [encUnary_apply, List.length_replicate] using h

-- Sharpness and non-vacuity sanity checks (kept private per PaperLib API hygiene).
private theorem walsh_sharpness_check :
    (let A : Finset (Fin (2 ^ 2)) := {0}
     let B : Finset (Fin (2 ^ 2)) := Finset.univ
     A.card * B.card = 2 ^ 2 ∧ ∀ i ∈ A, ∀ j ∈ B, walshMatrix 2 i j = 1) ∧
    (let A : Finset (Fin (2 ^ 2)) := {0, 1, 2}
     let B : Finset (Fin (2 ^ 2)) := {0, 1}
     (∃ i ∈ A, ∃ j ∈ B, walshMatrix 2 i j = 1) ∧
       (∃ i ∈ A, ∃ j ∈ B, walshMatrix 2 i j = -1)) := by
  refine ⟨⟨by decide, fun i hi j _ ↦ ?_⟩,
    exists_pos_and_neg_of_isHadamard (isHadamard_walshMatrix 2) (by decide)⟩
  rw [Finset.mem_singleton.mp hi, walshMatrix_apply, Fin.val_zero, walshEntry_zero_left]
  simp

end Constructibility

end PaperLib.Discrepancy.Walsh
