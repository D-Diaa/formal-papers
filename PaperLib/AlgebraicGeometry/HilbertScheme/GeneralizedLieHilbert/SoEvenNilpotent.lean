module

public import PaperLib.AlgebraicGeometry.HilbertScheme.GeneralizedLieHilbert.ClassicalNormalForm

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Type `D_n` Principal Nilpotent and Extra Centralizer Generator

This module constructs the type `D_n` (`so_{2n}`) principal nilpotent element `f` and its extra
centralizer generator `S` with respect to the anti-diagonal symmetric bilinear form `J_{2n}`,
proves that both lie in `so_{2n}` and are traceless, establishes `f * S = 0`, `S * f = 0`,
`f ^ (2 * n - 1) = 0`, and `S ^ 2 = (-1 : R) ^ (n - 1) • f ^ (2 * n - 2)` for all `n ≥ 2`,
deduces that `(f, 0)` admits no cyclic vector in `K^{2n}` over any field `K`, and provides
explicit `D_2` (`so_4`) and `D_3` (`so_6`) witnesses, all proved under standard Lean axioms.

## Main definitions

* `AlgebraicGeometry.soEvenPrincipalNilpotent`: the type `D_n` principal nilpotent `f ∈ so_{2n}(R)`.
* `AlgebraicGeometry.soEvenExtraCentralizer`: the extra centralizer generator `S ∈ so_{2n}(R)`.

## Main results

* `AlgebraicGeometry.soEvenPrincipalNilpotent_skew`,
  `AlgebraicGeometry.soEvenExtraCentralizer_skew`: `J_{2n}`-skew-symmetry of `f` and `S`.
* `AlgebraicGeometry.commute_soEvenPrincipalNilpotent_soEvenExtraCentralizer`: `f` and `S` commute
  via `f * S = S * f = 0`.
* `AlgebraicGeometry.soEvenPrincipalNilpotent_pow_eq_zero`: `f ^ (2 * n - 1) = 0` for `n ≥ 2`.
* `AlgebraicGeometry.soEvenExtraCentralizer_sq`:
  `S ^ 2 = (-1 : R) ^ (n - 1) • f ^ (2 * n - 2)` for `n ≥ 2`.
* `AlgebraicGeometry.not_hasCyclicVector_soEvenPrincipalNilpotent_zero`: `(f, 0)` admits no cyclic
  vector over any field `K` for `n ≥ 2`.
* `AlgebraicGeometry.soEven_two_witness`, `AlgebraicGeometry.soEven_three_witness`: explicit
  type `D_2` and `D_3` verification witnesses.
-/

public section

namespace AlgebraicGeometry

open scoped BigOperators Matrix

section SoEvenNilpotent

/-- The principal nilpotent element `f ∈ so_{2n}(R)` of type `D_n` (for `n ≥ 2`, and `0` for
`n < 2`). -/
def soEvenPrincipalNilpotent (n : ℕ) (R : Type*) [Ring R] :
    Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  Matrix.of fun i j ↦
    if 2 ≤ n then
      if (j.1 < n - 1 ∧ i.1 = j.1 + 1) ∨ (j.1 = n - 2 ∧ i.1 = n) then 1
      else if (n ≤ j.1 ∧ j.1 + 1 < 2 * n ∧ i.1 = j.1 + 1) ∨ (j.1 = n - 1 ∧ i.1 = n + 1) then -1
      else 0
    else 0

/-- Unfolding identity for `soEvenPrincipalNilpotent`. -/
theorem soEvenPrincipalNilpotent_def (n : ℕ) (R : Type*) [Ring R] :
    soEvenPrincipalNilpotent n R = Matrix.of fun i j ↦
      if 2 ≤ n then
        if (j.1 < n - 1 ∧ i.1 = j.1 + 1) ∨ (j.1 = n - 2 ∧ i.1 = n) then 1
        else if (n ≤ j.1 ∧ j.1 + 1 < 2 * n ∧ i.1 = j.1 + 1) ∨ (j.1 = n - 1 ∧ i.1 = n + 1) then -1
        else 0
      else 0 := by
  rfl

/-- Entrywise evaluation of `soEvenPrincipalNilpotent`. -/
@[simp]
theorem soEvenPrincipalNilpotent_apply (n : ℕ) (R : Type*) [Ring R] (i j : Fin (2 * n)) :
    soEvenPrincipalNilpotent n R i j =
      if 2 ≤ n then
        if (j.1 < n - 1 ∧ i.1 = j.1 + 1) ∨ (j.1 = n - 2 ∧ i.1 = n) then 1
        else if (n ≤ j.1 ∧ j.1 + 1 < 2 * n ∧ i.1 = j.1 + 1) ∨ (j.1 = n - 1 ∧ i.1 = n + 1) then -1
        else 0
      else 0 := by
  rfl

/-- The extra centralizer generator `S ∈ so_{2n}(R)` of `soEvenPrincipalNilpotent n R` in type
`D_n`, given by `E_{n-1, 0} - E_{n, 0} + E_{2n-1, n-1} - E_{2n-1, n}` for `n ≥ 2`. -/
def soEvenExtraCentralizer (n : ℕ) (R : Type*) [Ring R] :
    Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  Matrix.of fun i j ↦
    if 2 ≤ n then
      if (i.1 = n - 1 ∧ j.1 = 0) ∨ (i.1 = 2 * n - 1 ∧ j.1 = n - 1) then 1
      else if (i.1 = n ∧ j.1 = 0) ∨ (i.1 = 2 * n - 1 ∧ j.1 = n) then -1
      else 0
    else 0

/-- Unfolding identity for `soEvenExtraCentralizer`. -/
theorem soEvenExtraCentralizer_def (n : ℕ) (R : Type*) [Ring R] :
    soEvenExtraCentralizer n R = Matrix.of fun i j ↦
      if 2 ≤ n then
        if (i.1 = n - 1 ∧ j.1 = 0) ∨ (i.1 = 2 * n - 1 ∧ j.1 = n - 1) then 1
        else if (i.1 = n ∧ j.1 = 0) ∨ (i.1 = 2 * n - 1 ∧ j.1 = n) then -1
        else 0
      else 0 := by
  rfl

/-- Entrywise evaluation of `soEvenExtraCentralizer`. -/
@[simp]
theorem soEvenExtraCentralizer_apply (n : ℕ) (R : Type*) [Ring R] (i j : Fin (2 * n)) :
    soEvenExtraCentralizer n R i j =
      if 2 ≤ n then
        if (i.1 = n - 1 ∧ j.1 = 0) ∨ (i.1 = 2 * n - 1 ∧ j.1 = n - 1) then 1
        else if (i.1 = n ∧ j.1 = 0) ∨ (i.1 = 2 * n - 1 ∧ j.1 = n) then -1
        else 0
      else 0 := by
  rfl

private theorem soEvenPrincipalNilpotent_apply_of_ge {n : ℕ} (hn : 2 ≤ n) (R : Type*) [Ring R]
    (a b : ℕ) (ha : a < 2 * n) (hb : b < 2 * n) :
    soEvenPrincipalNilpotent n R ⟨a, ha⟩ ⟨b, hb⟩ =
      if (b < n - 1 ∧ a = b + 1) ∨ (b = n - 2 ∧ a = n) then 1
      else if (n ≤ b ∧ b + 1 < 2 * n ∧ a = b + 1) ∨ (b = n - 1 ∧ a = n + 1) then -1
      else 0 := by
  simp [soEvenPrincipalNilpotent_apply, hn]

private theorem soEvenExtraCentralizer_apply_of_ge {n : ℕ} (hn : 2 ≤ n) (R : Type*) [Ring R]
    (a b : ℕ) (ha : a < 2 * n) (hb : b < 2 * n) :
    soEvenExtraCentralizer n R ⟨a, ha⟩ ⟨b, hb⟩ =
      if (a = n - 1 ∧ b = 0) ∨ (a = 2 * n - 1 ∧ b = n - 1) then 1
      else if (a = n ∧ b = 0) ∨ (a = 2 * n - 1 ∧ b = n) then -1
      else 0 := by
  simp [soEvenExtraCentralizer_apply, hn]

private theorem soEvenPrincipalNilpotent_skew_entry {n : ℕ} (hn : 2 ≤ n) (R : Type*) [Ring R]
    (a b : ℕ) (ha : a < 2 * n) (hb : b < 2 * n) :
    soEvenPrincipalNilpotent n R ⟨2 * n - 1 - b, by omega⟩ ⟨a, ha⟩ +
      soEvenPrincipalNilpotent n R ⟨2 * n - 1 - a, by omega⟩ ⟨b, hb⟩ = 0 := by
  rw [soEvenPrincipalNilpotent_apply_of_ge hn, soEvenPrincipalNilpotent_apply_of_ge hn]
  by_cases h1 : (a < n - 1 ∧ 2 * n - 1 - b = a + 1) ∨
      (a = n - 2 ∧ 2 * n - 1 - b = n)
  · have h2 : ¬((b < n - 1 ∧ 2 * n - 1 - a = b + 1) ∨
        (b = n - 2 ∧ 2 * n - 1 - a = n)) := by omega
    have h3 : (n ≤ b ∧ b + 1 < 2 * n ∧ 2 * n - 1 - a = b + 1) ∨
        (b = n - 1 ∧ 2 * n - 1 - a = n + 1) := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
      ite_eq_left_iff.mpr (fun h ↦ absurd h3 h), add_neg_cancel]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
    by_cases h2 : (n ≤ a ∧ a + 1 < 2 * n ∧ 2 * n - 1 - b = a + 1) ∨
        (a = n - 1 ∧ 2 * n - 1 - b = n + 1)
    · have h3 : (b < n - 1 ∧ 2 * n - 1 - a = b + 1) ∨
          (b = n - 2 ∧ 2 * n - 1 - a = n) := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h3 h), neg_add_cancel]
    · have h3 : ¬((b < n - 1 ∧ 2 * n - 1 - a = b + 1) ∨
          (b = n - 2 ∧ 2 * n - 1 - a = n)) := by omega
      have h4 : ¬((n ≤ b ∧ b + 1 < 2 * n ∧ 2 * n - 1 - a = b + 1) ∨
          (b = n - 1 ∧ 2 * n - 1 - a = n + 1)) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h3),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h4), add_zero]

/-- `soEvenPrincipalNilpotent n R` is skew-symmetric with respect to `antiDiagForm (2 * n) R`, and
hence lies in `so_{2n}(R)`. -/
theorem soEvenPrincipalNilpotent_skew (n : ℕ) (R : Type*) [Ring R] :
    (soEvenPrincipalNilpotent n R)ᵀ * antiDiagForm (2 * n) R +
      antiDiagForm (2 * n) R * soEvenPrincipalNilpotent n R = 0 := by
  ext i j
  have hi : i.1 < 2 * n := i.2
  have hj : j.1 < 2 * n := j.2
  rw [Matrix.add_apply, transpose_mul_antiDiagForm_apply, antiDiagForm_mul_left_apply,
    Matrix.zero_apply]
  by_cases hn : 2 ≤ n
  · exact soEvenPrincipalNilpotent_skew_entry hn R i.1 j.1 hi hj
  · simp [soEvenPrincipalNilpotent_apply, hn]

private theorem soEvenExtraCentralizer_skew_entry {n : ℕ} (hn : 2 ≤ n) (R : Type*) [Ring R]
    (a b : ℕ) (ha : a < 2 * n) (hb : b < 2 * n) :
    soEvenExtraCentralizer n R ⟨2 * n - 1 - b, by omega⟩ ⟨a, ha⟩ +
      soEvenExtraCentralizer n R ⟨2 * n - 1 - a, by omega⟩ ⟨b, hb⟩ = 0 := by
  rw [soEvenExtraCentralizer_apply_of_ge hn, soEvenExtraCentralizer_apply_of_ge hn]
  by_cases h1 : (2 * n - 1 - b = n - 1 ∧ a = 0) ∨
      (2 * n - 1 - b = 2 * n - 1 ∧ a = n - 1)
  · have h2 : ¬((2 * n - 1 - a = n - 1 ∧ b = 0) ∨
        (2 * n - 1 - a = 2 * n - 1 ∧ b = n - 1)) := by omega
    have h3 : (2 * n - 1 - a = n ∧ b = 0) ∨
        (2 * n - 1 - a = 2 * n - 1 ∧ b = n) := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
      ite_eq_left_iff.mpr (fun h ↦ absurd h3 h), add_neg_cancel]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
    by_cases h2 : (2 * n - 1 - b = n ∧ a = 0) ∨
        (2 * n - 1 - b = 2 * n - 1 ∧ a = n)
    · have h3 : (2 * n - 1 - a = n - 1 ∧ b = 0) ∨
          (2 * n - 1 - a = 2 * n - 1 ∧ b = n - 1) := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h3 h), neg_add_cancel]
    · have h3 : ¬((2 * n - 1 - a = n - 1 ∧ b = 0) ∨
          (2 * n - 1 - a = 2 * n - 1 ∧ b = n - 1)) := by omega
      have h4 : ¬((2 * n - 1 - a = n ∧ b = 0) ∨
          (2 * n - 1 - a = 2 * n - 1 ∧ b = n)) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h3),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h4), add_zero]

/-- `soEvenExtraCentralizer n R` is skew-symmetric with respect to `antiDiagForm (2 * n) R`, and
hence lies in `so_{2n}(R)`. -/
theorem soEvenExtraCentralizer_skew (n : ℕ) (R : Type*) [Ring R] :
    (soEvenExtraCentralizer n R)ᵀ * antiDiagForm (2 * n) R +
      antiDiagForm (2 * n) R * soEvenExtraCentralizer n R = 0 := by
  ext i j
  have hi : i.1 < 2 * n := i.2
  have hj : j.1 < 2 * n := j.2
  rw [Matrix.add_apply, transpose_mul_antiDiagForm_apply, antiDiagForm_mul_left_apply,
    Matrix.zero_apply]
  by_cases hn : 2 ≤ n
  · exact soEvenExtraCentralizer_skew_entry hn R i.1 j.1 hi hj
  · simp [soEvenExtraCentralizer_apply, hn]

/-- `soEvenPrincipalNilpotent n R` is traceless. -/
@[simp]
theorem trace_soEvenPrincipalNilpotent (n : ℕ) (R : Type*) [Ring R] :
    (soEvenPrincipalNilpotent n R).trace = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Matrix.diag_apply, soEvenPrincipalNilpotent_apply]
  split_ifs <;> first | rfl | omega

/-- `soEvenExtraCentralizer n R` is traceless. -/
@[simp]
theorem trace_soEvenExtraCentralizer (n : ℕ) (R : Type*) [Ring R] :
    (soEvenExtraCentralizer n R).trace = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Matrix.diag_apply, soEvenExtraCentralizer_apply]
  split_ifs <;> first | rfl | omega

private theorem mulVec_neg_one_smul {m p : ℕ} {R : Type*} [Ring R]
    (M : Matrix (Fin m) (Fin p) R) (v : Fin p → R) :
    M *ᵥ ((-1 : R) • v) = (-1 : R) • (M *ᵥ v) := by
  rw [neg_one_smul, Matrix.mulVec_neg, neg_one_smul]

private theorem mulVec_neg_one_pow_smul {m p : ℕ} {R : Type*} [Ring R] (k : ℕ)
    (M : Matrix (Fin m) (Fin p) R) (v : Fin p → R) :
    M *ᵥ ((-1 : R) ^ k • v) = (-1 : R) ^ k • (M *ᵥ v) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', neg_one_mul, neg_smul, Matrix.mulVec_neg, ih, neg_smul]

private theorem mulVec_two_smul {m p : ℕ} {R : Type*} [Ring R]
    (M : Matrix (Fin m) (Fin p) R) (v : Fin p → R) :
    M *ᵥ ((2 : R) • v) = (2 : R) • (M *ᵥ v) := by
  rw [two_smul, Matrix.mulVec_add, two_smul]

private theorem mulVec_neg_one_pow_two_smul {m p : ℕ} {R : Type*} [Ring R] (k : ℕ)
    (M : Matrix (Fin m) (Fin p) R) (v : Fin p → R) :
    M *ᵥ (((-1 : R) ^ k * 2) • v) = ((-1 : R) ^ k * 2) • (M *ᵥ v) := by
  have h : ((-1 : R) ^ k * 2) • v = (-1 : R) ^ k • ((2 : R) • v) := mul_smul _ _ _
  rw [h, mulVec_neg_one_pow_smul, mulVec_two_smul, ← mul_smul]

private theorem ite_pos' {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a :=
  ite_eq_left_of_eq_true a b (eq_true h)

private theorem ite_neg' {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b :=
  ite_eq_right_of_eq_false a b (eq_false h)

private theorem dite_pos' {α : Sort*} {c : Prop} [Decidable c] {t : c → α} {e : ¬c → α}
    (h : c) : dite c t e = t h :=
  dite_eq_left_of_eq_true (eq_true h)

private theorem dite_neg' {α : Sort*} {c : Prop} [Decidable c] {t : c → α} {e : ¬c → α}
    (h : ¬c) : dite c t e = e h :=
  dite_eq_right_of_eq_false (eq_false h)

private theorem soEvenPrincipalNilpotent_mulVec_single {n : ℕ} (hn : 2 ≤ n) (R : Type*) [Ring R]
    (j : Fin (2 * n)) :
    soEvenPrincipalNilpotent n R *ᵥ Pi.single j 1 =
      if h1 : j.1 < n - 2 then Pi.single ⟨j.1 + 1, by omega⟩ 1
      else if j.1 = n - 2 then
        Pi.single ⟨n - 1, by omega⟩ 1 + Pi.single ⟨n, by omega⟩ 1
      else if j.1 = n - 1 ∨ j.1 = n then
        (-1 : R) • Pi.single ⟨n + 1, by omega⟩ 1
      else if h2 : n + 1 ≤ j.1 ∧ j.1 + 1 < 2 * n then
        (-1 : R) • Pi.single ⟨j.1 + 1, h2.2⟩ 1
      else 0 := by
  have hjlt : j.1 < 2 * n := j.2
  by_cases h1 : j.1 < n - 2
  · rw [dite_pos' h1]
    ext i
    have hilt : i.1 < 2 * n := i.2
    rw [Matrix.mulVec, dotProduct,
      Fintype.sum_eq_single j (fun k hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero]),
      Pi.single_eq_same, mul_one, soEvenPrincipalNilpotent_apply_of_ge hn R i.1 j.1 hilt hjlt,
      Pi.single_apply]
    by_cases hi : i = ⟨j.1 + 1, by omega⟩
    · have hiv : i.1 = j.1 + 1 := congrArg Fin.val hi
      rw [ite_pos' (Or.inl ⟨by omega, hiv⟩), ite_pos' hi]
    · have hiv : i.1 ≠ j.1 + 1 := fun h ↦ hi (Fin.ext h)
      rw [ite_neg' (by omega), ite_neg' (by omega), ite_neg' hi]
  · rw [dite_neg' h1]
    by_cases h2 : j.1 = n - 2
    · rw [ite_pos' h2]
      ext i
      have hilt : i.1 < 2 * n := i.2
      rw [Matrix.mulVec, dotProduct,
        Fintype.sum_eq_single j (fun k hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero]),
        Pi.single_eq_same, mul_one, soEvenPrincipalNilpotent_apply_of_ge hn R i.1 j.1 hilt hjlt,
        Pi.add_apply, Pi.single_apply, Pi.single_apply]
      by_cases hi1 : i = ⟨n - 1, by omega⟩
      · have hiv1 : i.1 = n - 1 := congrArg Fin.val hi1
        have hi2 : i ≠ ⟨n, by omega⟩ := fun h ↦
          absurd (congrArg Fin.val h) (by dsimp only; omega)
        rw [ite_pos' (Or.inl ⟨by omega, by omega⟩), ite_pos' hi1, ite_neg' hi2, add_zero]
      · have hiv1 : i.1 ≠ n - 1 := fun h ↦ hi1 (Fin.ext h)
        by_cases hi2 : i = ⟨n, by omega⟩
        · have hiv2 : i.1 = n := congrArg Fin.val hi2
          rw [ite_pos' (Or.inr ⟨h2, hiv2⟩), ite_neg' hi1, ite_pos' hi2, zero_add]
        · have hiv2 : i.1 ≠ n := fun h ↦ hi2 (Fin.ext h)
          rw [ite_neg' (by omega), ite_neg' (by omega), ite_neg' hi1, ite_neg' hi2, add_zero]
    · rw [ite_neg' h2]
      by_cases h3 : j.1 = n - 1 ∨ j.1 = n
      · rw [ite_pos' h3]
        ext i
        have hilt : i.1 < 2 * n := i.2
        rw [Matrix.mulVec, dotProduct,
          Fintype.sum_eq_single j (fun k hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero]),
          Pi.single_eq_same, mul_one, soEvenPrincipalNilpotent_apply_of_ge hn R i.1 j.1 hilt hjlt,
          Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        rw [ite_neg' (by omega)]
        by_cases hi : i = ⟨n + 1, by omega⟩
        · have hiv : i.1 = n + 1 := congrArg Fin.val hi
          rw [ite_pos' (by omega), ite_pos' hi, mul_one]
        · have hiv : i.1 ≠ n + 1 := fun h ↦ hi (Fin.ext h)
          rw [ite_neg' (by omega), ite_neg' hi, mul_zero]
      · rw [ite_neg' h3]
        by_cases h4 : n + 1 ≤ j.1 ∧ j.1 + 1 < 2 * n
        · rw [dite_pos' h4]
          ext i
          have hilt : i.1 < 2 * n := i.2
          rw [Matrix.mulVec, dotProduct,
            Fintype.sum_eq_single j (fun k hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero]),
            Pi.single_eq_same, mul_one, soEvenPrincipalNilpotent_apply_of_ge hn R i.1 j.1 hilt hjlt,
            Pi.smul_apply, Pi.single_apply, smul_eq_mul]
          rw [ite_neg' (by omega)]
          by_cases hi : i = ⟨j.1 + 1, h4.2⟩
          · have hiv : i.1 = j.1 + 1 := congrArg Fin.val hi
            rw [ite_pos' (Or.inl ⟨Nat.le_of_succ_le h4.1, h4.2, hiv⟩), ite_pos' hi, mul_one]
          · have hiv : i.1 ≠ j.1 + 1 := fun h ↦ hi (Fin.ext h)
            rw [ite_neg' (by omega), ite_neg' hi, mul_zero]
        · rw [dite_neg' h4]
          ext i
          have hilt : i.1 < 2 * n := i.2
          rw [Matrix.mulVec, dotProduct,
            Fintype.sum_eq_single j (fun k hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero]),
            Pi.single_eq_same, mul_one, soEvenPrincipalNilpotent_apply_of_ge hn R i.1 j.1 hilt hjlt,
            Pi.zero_apply, ite_neg' (by omega), ite_neg' (by omega)]

private theorem soEvenExtraCentralizer_mulVec_single {n : ℕ} (hn : 2 ≤ n) (R : Type*) [Ring R]
    (j : Fin (2 * n)) :
    soEvenExtraCentralizer n R *ᵥ Pi.single j 1 =
      if j.1 = 0 then Pi.single ⟨n - 1, by omega⟩ 1 - Pi.single ⟨n, by omega⟩ 1
      else if j.1 = n - 1 then Pi.single ⟨2 * n - 1, by omega⟩ 1
      else if j.1 = n then -Pi.single ⟨2 * n - 1, by omega⟩ 1
      else 0 := by
  have hjlt : j.1 < 2 * n := j.2
  by_cases hj0 : j.1 = 0
  · rw [ite_pos' hj0]
    ext i
    have hilt : i.1 < 2 * n := i.2
    rw [Matrix.mulVec, dotProduct,
      Fintype.sum_eq_single j (fun k hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero]),
      Pi.single_eq_same, mul_one, soEvenExtraCentralizer_apply_of_ge hn R i.1 j.1 hilt hjlt,
      Pi.sub_apply, Pi.single_apply, Pi.single_apply]
    by_cases hi1 : i = ⟨n - 1, by omega⟩
    · have hiv1 : i.1 = n - 1 := congrArg Fin.val hi1
      have hi2 : i ≠ ⟨n, by omega⟩ := fun h ↦
        absurd (congrArg Fin.val h) (by dsimp only; omega)
      rw [ite_pos' (Or.inl ⟨hiv1, hj0⟩), ite_pos' hi1, ite_neg' hi2, sub_zero]
    · have hiv1 : i.1 ≠ n - 1 := fun h ↦ hi1 (Fin.ext h)
      by_cases hi2 : i = ⟨n, by omega⟩
      · have hiv2 : i.1 = n := congrArg Fin.val hi2
        rw [ite_neg' (by omega), ite_pos' (Or.inl ⟨hiv2, hj0⟩), ite_neg' hi1, ite_pos' hi2,
          zero_sub]
      · have hiv2 : i.1 ≠ n := fun h ↦ hi2 (Fin.ext h)
        rw [ite_neg' (by omega), ite_neg' (by omega), ite_neg' hi1, ite_neg' hi2, sub_zero]
  · rw [ite_neg' hj0]
    by_cases hj1 : j.1 = n - 1
    · rw [ite_pos' hj1]
      ext i
      have hilt : i.1 < 2 * n := i.2
      rw [Matrix.mulVec, dotProduct,
        Fintype.sum_eq_single j (fun k hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero]),
        Pi.single_eq_same, mul_one, soEvenExtraCentralizer_apply_of_ge hn R i.1 j.1 hilt hjlt,
        Pi.single_apply]
      by_cases hi : i = ⟨2 * n - 1, by omega⟩
      · have hiv : i.1 = 2 * n - 1 := congrArg Fin.val hi
        rw [ite_pos' (Or.inr ⟨hiv, hj1⟩), ite_pos' hi]
      · have hiv : i.1 ≠ 2 * n - 1 := fun h ↦ hi (Fin.ext h)
        rw [ite_neg' (by omega), ite_neg' (by omega), ite_neg' hi]
    · rw [ite_neg' hj1]
      by_cases hj2 : j.1 = n
      · rw [ite_pos' hj2]
        ext i
        have hilt : i.1 < 2 * n := i.2
        rw [Matrix.mulVec, dotProduct,
          Fintype.sum_eq_single j (fun k hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero]),
          Pi.single_eq_same, mul_one, soEvenExtraCentralizer_apply_of_ge hn R i.1 j.1 hilt hjlt,
          Pi.neg_apply, Pi.single_apply]
        rw [ite_neg' (by omega)]
        by_cases hi : i = ⟨2 * n - 1, by omega⟩
        · have hiv : i.1 = 2 * n - 1 := congrArg Fin.val hi
          rw [ite_pos' (Or.inr ⟨hiv, hj2⟩), ite_pos' hi]
        · have hiv : i.1 ≠ 2 * n - 1 := fun h ↦ hi (Fin.ext h)
          rw [ite_neg' (by omega), ite_neg' hi, neg_zero]
      · rw [ite_neg' hj2]
        ext i
        have hilt : i.1 < 2 * n := i.2
        rw [Matrix.mulVec, dotProduct,
          Fintype.sum_eq_single j (fun k hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero]),
          Pi.single_eq_same, mul_one, soEvenExtraCentralizer_apply_of_ge hn R i.1 j.1 hilt hjlt,
          Pi.zero_apply, ite_neg' (by omega), ite_neg' (by omega)]

/-- The product `f * S` vanishes in type `D_n`. -/
theorem soEvenPrincipalNilpotent_mul_soEvenExtraCentralizer (n : ℕ) (R : Type*) [Ring R] :
    soEvenPrincipalNilpotent n R * soEvenExtraCentralizer n R = 0 := by
  by_cases hn : 2 ≤ n
  · apply Matrix.ext_of_mulVec_single
    intro j
    have hjlt : j.1 < 2 * n := j.2
    rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, soEvenExtraCentralizer_mulVec_single hn]
    by_cases hj0 : j.1 = 0
    · rw [ite_pos' hj0, Matrix.mulVec_sub,
        soEvenPrincipalNilpotent_mulVec_single hn, soEvenPrincipalNilpotent_mulVec_single hn]
      dsimp only
      rw [dite_neg' (by omega), ite_neg' (by omega), ite_pos' (Or.inl rfl),
        dite_neg' (by omega), ite_neg' (by omega), ite_pos' (Or.inr rfl), sub_self]
    · rw [ite_neg' hj0]
      by_cases hj1 : j.1 = n - 1
      · rw [ite_pos' hj1, soEvenPrincipalNilpotent_mulVec_single hn]
        dsimp only
        rw [dite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega), dite_neg' (by omega)]
      · rw [ite_neg' hj1]
        by_cases hj2 : j.1 = n
        · rw [ite_pos' hj2, Matrix.mulVec_neg, soEvenPrincipalNilpotent_mulVec_single hn]
          dsimp only
          rw [dite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega),
            dite_neg' (by omega), neg_zero]
        · rw [ite_neg' hj2, Matrix.mulVec_zero]
  · ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [soEvenPrincipalNilpotent_apply, hn]

/-- The product `S * f` vanishes in type `D_n`. -/
theorem soEvenExtraCentralizer_mul_soEvenPrincipalNilpotent (n : ℕ) (R : Type*) [Ring R] :
    soEvenExtraCentralizer n R * soEvenPrincipalNilpotent n R = 0 := by
  by_cases hn : 2 ≤ n
  · apply Matrix.ext_of_mulVec_single
    intro j
    have hjlt : j.1 < 2 * n := j.2
    rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, soEvenPrincipalNilpotent_mulVec_single hn]
    by_cases h1 : j.1 < n - 2
    · rw [dite_pos' h1, soEvenExtraCentralizer_mulVec_single hn]
      dsimp only
      rw [ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega)]
    · rw [dite_neg' h1]
      by_cases h2 : j.1 = n - 2
      · rw [ite_pos' h2, Matrix.mulVec_add,
          soEvenExtraCentralizer_mulVec_single hn, soEvenExtraCentralizer_mulVec_single hn]
        dsimp only
        rw [ite_neg' (by omega), ite_pos' rfl, ite_neg' (by omega), ite_neg' (by omega),
          ite_pos' rfl, add_neg_cancel]
      · rw [ite_neg' h2]
        by_cases h3 : j.1 = n - 1 ∨ j.1 = n
        · rw [ite_pos' h3, mulVec_neg_one_smul, soEvenExtraCentralizer_mulVec_single hn]
          dsimp only
          rw [ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega), smul_zero]
        · rw [ite_neg' h3]
          by_cases h4 : n + 1 ≤ j.1 ∧ j.1 + 1 < 2 * n
          · rw [dite_pos' h4, mulVec_neg_one_smul, soEvenExtraCentralizer_mulVec_single hn]
            dsimp only
            rw [ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega), smul_zero]
          · rw [dite_neg' h4, Matrix.mulVec_zero]
  · ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [soEvenExtraCentralizer_apply, hn]

/-- In type `D_n`, the principal nilpotent `f` and extra centralizer element `S` commute. -/
theorem commute_soEvenPrincipalNilpotent_soEvenExtraCentralizer (n : ℕ) (R : Type*) [Ring R] :
    soEvenPrincipalNilpotent n R * soEvenExtraCentralizer n R =
      soEvenExtraCentralizer n R * soEvenPrincipalNilpotent n R := by
  rw [soEvenPrincipalNilpotent_mul_soEvenExtraCentralizer,
    soEvenExtraCentralizer_mul_soEvenPrincipalNilpotent]

private theorem soEvenPrincipalNilpotent_pow_mulVec_single_zero {n : ℕ} (hn : 2 ≤ n)
    (R : Type*) [Ring R] (k : ℕ) :
    (soEvenPrincipalNilpotent n R ^ k) *ᵥ Pi.single ⟨0, by omega⟩ 1 =
      if h1 : k ≤ n - 2 then Pi.single ⟨k, by omega⟩ 1
      else if k = n - 1 then
        Pi.single ⟨n - 1, by omega⟩ 1 + Pi.single ⟨n, by omega⟩ 1
      else if h2 : n ≤ k ∧ k ≤ 2 * n - 2 then
        ((-1 : R) ^ (k - (n - 1)) * 2) • Pi.single ⟨k + 1, by omega⟩ 1
      else 0 := by
  induction k with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec, dite_pos' (by omega)]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    by_cases hk1 : k ≤ n - 2
    · rw [dite_pos' hk1, soEvenPrincipalNilpotent_mulVec_single hn]
      dsimp only
      by_cases hks : k + 1 ≤ n - 2
      · rw [dite_pos' (by omega), dite_pos' hks]
      · have hkeq : k = n - 2 := by omega
        subst hkeq
        rw [dite_neg' (by omega), ite_pos' rfl, dite_neg' (by omega), ite_pos' (by omega)]
    · rw [dite_neg' hk1]
      by_cases hk2 : k = n - 1
      · subst hk2
        rw [ite_pos' rfl, Matrix.mulVec_add,
          soEvenPrincipalNilpotent_mulVec_single hn, soEvenPrincipalNilpotent_mulVec_single hn]
        dsimp only
        rw [dite_neg' (by omega), ite_neg' (by omega), ite_pos' (Or.inl rfl),
          dite_neg' (by omega), ite_neg' (by omega), ite_pos' (Or.inr rfl),
          dite_neg' (by omega), ite_neg' (by omega), dite_pos' (by omega)]
        have hexp : n - 1 + 1 - (n - 1) = 1 := by omega
        have hidx : (⟨n - 1 + 1 + 1, by omega⟩ : Fin (2 * n)) = ⟨n + 1, by omega⟩ := by
          ext; dsimp only; omega
        rw [hexp, hidx, pow_one, mul_two, add_smul, neg_one_smul]
      · rw [ite_neg' hk2]
        by_cases hk3 : n ≤ k ∧ k ≤ 2 * n - 2
        · rw [dite_pos' hk3, mulVec_neg_one_pow_two_smul, soEvenPrincipalNilpotent_mulVec_single hn]
          dsimp only
          rw [dite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega)]
          by_cases hks3 : k + 1 ≤ 2 * n - 2
          · rw [dite_pos' (by omega), dite_neg' (by omega), ite_neg' (by omega),
              dite_pos' (by omega), smul_smul]
            have hexp : k + 1 - (n - 1) = (k - (n - 1)) + 1 := by omega
            have h2 : (2 : R) * (-1 : R) = (-1 : R) * 2 := by rw [two_mul, mul_two]
            rw [hexp, pow_succ, mul_assoc, h2, ← mul_assoc]
          · rw [dite_neg' (by omega), dite_neg' (by omega), ite_neg' (by omega),
              dite_neg' (by omega), smul_zero]
        · rw [dite_neg' hk3, dite_neg' (by omega), ite_neg' (by omega),
            dite_neg' (by omega), Matrix.mulVec_zero]

private theorem soEvenPrincipalNilpotent_pow_mulVec_single_mid {n : ℕ} (hn : 2 ≤ n)
    (R : Type*) [Ring R] (j : Fin (2 * n)) (hj : j.1 = n - 1 ∨ j.1 = n) (m : ℕ) :
    (soEvenPrincipalNilpotent n R ^ m) *ᵥ Pi.single j 1 =
      if m = 0 then Pi.single j 1
      else if h : m ≤ n - 1 then
        (-1 : R) ^ m • Pi.single ⟨n + m, by omega⟩ 1
      else 0 := by
  have hjlt : j.1 < 2 * n := j.2
  induction m with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec, ite_pos' rfl]
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, ite_neg' (Nat.succ_ne_zero m)]
    by_cases hm0 : m = 0
    · subst hm0
      rw [ite_pos' rfl, soEvenPrincipalNilpotent_mulVec_single hn,
        dite_neg' (by omega), ite_neg' (by omega), ite_pos' hj,
        dite_pos' (by omega)]
      have hidx : (⟨n + 1, by omega⟩ : Fin (2 * n)) = ⟨n + (0 + 1), by omega⟩ := rfl
      rw [pow_one, hidx]
    · rw [ite_neg' hm0]
      by_cases hm : m ≤ n - 1
      · rw [dite_pos' hm, mulVec_neg_one_pow_smul, soEvenPrincipalNilpotent_mulVec_single hn]
        dsimp only
        rw [dite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega)]
        by_cases hms : m + 1 ≤ n - 1
        · rw [dite_pos' (by omega), dite_pos' hms, smul_smul, pow_succ]
          have hidx : (⟨n + m + 1, by omega⟩ : Fin (2 * n)) = ⟨n + (m + 1), by omega⟩ := by
            ext; dsimp only; omega
          rw [hidx]
        · rw [dite_neg' (by omega), dite_neg' hms, smul_zero]
      · rw [dite_neg' hm, dite_neg' (by omega), Matrix.mulVec_zero]

private theorem soEvenPrincipalNilpotent_pow_mulVec_single_upper {n : ℕ} (hn : 2 ≤ n)
    (R : Type*) [Ring R] (j : Fin (2 * n)) (hj : n + 1 ≤ j.1) (m : ℕ) :
    (soEvenPrincipalNilpotent n R ^ m) *ᵥ Pi.single j 1 =
      if h : j.1 + m < 2 * n then
        (-1 : R) ^ m • Pi.single ⟨j.1 + m, h⟩ 1
      else 0 := by
  have hjlt : j.1 < 2 * n := j.2
  induction m with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec, dite_pos' (by omega), pow_zero, one_smul]
    have hidx : (⟨j.1 + 0, by omega⟩ : Fin (2 * n)) = j := by ext; dsimp only; omega
    rw [hidx]
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    by_cases hm : j.1 + m < 2 * n
    · rw [dite_pos' hm, mulVec_neg_one_pow_smul, soEvenPrincipalNilpotent_mulVec_single hn]
      dsimp only
      rw [dite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega)]
      by_cases hms : j.1 + (m + 1) < 2 * n
      · rw [dite_pos' (by omega), dite_pos' hms, smul_smul, pow_succ]
        have hidx : (⟨j.1 + m + 1, by omega⟩ : Fin (2 * n)) = ⟨j.1 + (m + 1), hms⟩ := by
          ext; dsimp only; omega
        rw [hidx]
      · rw [dite_neg' (by omega), dite_neg' hms, smul_zero]
    · rw [dite_neg' hm, dite_neg' (by omega), Matrix.mulVec_zero]

private theorem soEvenPrincipalNilpotent_pow_mulVec_single_eq_zero {n : ℕ} (hn : 2 ≤ n)
    (R : Type*) [Ring R] (j : Fin (2 * n)) {m : ℕ} (hm : 2 * n - 1 ≤ m + j.1)
    (hm2 : n ≤ m) :
    (soEvenPrincipalNilpotent n R ^ m) *ᵥ Pi.single j 1 = 0 := by
  have hjlt : j.1 < 2 * n := j.2
  by_cases hj0 : j.1 ≤ n - 2
  · have hstep : Pi.single j 1 =
        (soEvenPrincipalNilpotent n R ^ j.1) *ᵥ Pi.single ⟨0, by omega⟩ 1 := by
      rw [soEvenPrincipalNilpotent_pow_mulVec_single_zero hn R j.1, dite_pos' hj0]
    rw [hstep, Matrix.mulVec_mulVec, ← pow_add,
      soEvenPrincipalNilpotent_pow_mulVec_single_zero hn R (m + j.1),
      dite_neg' (by omega), ite_neg' (by omega), dite_neg' (by omega)]
  · by_cases hj1 : j.1 = n - 1 ∨ j.1 = n
    · rw [soEvenPrincipalNilpotent_pow_mulVec_single_mid hn R j hj1 m,
        ite_neg' (by omega), dite_neg' (by omega)]
    · rw [soEvenPrincipalNilpotent_pow_mulVec_single_upper hn R j (by omega) m,
        dite_neg' (by omega)]

/-- For `n ≥ 2`, the type `D_n` principal nilpotent satisfies `f ^ (2 * n - 1) = 0`. -/
theorem soEvenPrincipalNilpotent_pow_eq_zero {n : ℕ} (hn : 2 ≤ n) (R : Type*) [Ring R] :
    soEvenPrincipalNilpotent n R ^ (2 * n - 1) = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  have hjlt : j.1 < 2 * n := j.2
  rw [Matrix.zero_mulVec]
  exact soEvenPrincipalNilpotent_pow_mulVec_single_eq_zero hn R j (by omega) (by omega)

/-- For `n ≥ 2`, the extra centralizer element `S` in type `D_n` satisfies
`S ^ 2 = (-1 : R) ^ (n - 1) • f ^ (2 * n - 2)`. -/
theorem soEvenExtraCentralizer_sq {n : ℕ} (hn : 2 ≤ n) (R : Type*) [Ring R] :
    soEvenExtraCentralizer n R ^ 2 =
      (-1 : R) ^ (n - 1) • soEvenPrincipalNilpotent n R ^ (2 * n - 2) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [Matrix.smul_mulVec]
  rcases j with ⟨_ | jval, hjlt⟩
  · rw [sq, ← Matrix.mulVec_mulVec, soEvenExtraCentralizer_mulVec_single hn]
    dsimp only
    rw [ite_pos' rfl, Matrix.mulVec_sub,
      soEvenExtraCentralizer_mulVec_single hn, soEvenExtraCentralizer_mulVec_single hn]
    dsimp only
    rw [ite_neg' (by omega), ite_pos' rfl, ite_neg' (by omega), ite_neg' (by omega),
      ite_pos' rfl, sub_neg_eq_add]
    have h0 : (⟨0, hjlt⟩ : Fin (2 * n)) = ⟨0, by omega⟩ := rfl
    rw [h0, soEvenPrincipalNilpotent_pow_mulVec_single_zero hn R (2 * n - 2),
      dite_neg' (by omega), ite_neg' (by omega), dite_pos' (by omega)]
    have hexp : 2 * n - 2 - (n - 1) = n - 1 := by omega
    have hidx : (⟨2 * n - 2 + 1, by omega⟩ : Fin (2 * n)) = ⟨2 * n - 1, by omega⟩ := by
      ext; dsimp only; omega
    rw [hexp, hidx, ← two_smul R, smul_smul, ← mul_assoc, ← pow_add,
      show n - 1 + (n - 1) = 2 * (n - 1) by omega, pow_mul, neg_one_sq, one_pow, one_mul]
  · rw [sq, ← Matrix.mulVec_mulVec, soEvenExtraCentralizer_mulVec_single hn]
    dsimp only
    rw [ite_neg' (Nat.succ_ne_zero jval)]
    have hLHS : soEvenExtraCentralizer n R *ᵥ
        (if jval + 1 = n - 1 then Pi.single ⟨2 * n - 1, by omega⟩ 1
         else if jval + 1 = n then -Pi.single ⟨2 * n - 1, by omega⟩ 1
         else 0) = 0 := by
      split_ifs
      · rw [soEvenExtraCentralizer_mulVec_single hn]
        dsimp only
        rw [ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega)]
      · rw [Matrix.mulVec_neg, soEvenExtraCentralizer_mulVec_single hn]
        dsimp only
        rw [ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega), neg_zero]
      · exact Matrix.mulVec_zero _
    have hge : 2 * n - 1 ≤ 2 * n - 2 + (⟨jval + 1, hjlt⟩ : Fin (2 * n)).1 := by
      dsimp only; omega
    rw [hLHS, soEvenPrincipalNilpotent_pow_mulVec_single_eq_zero hn R ⟨jval + 1, hjlt⟩
      hge (by omega), smul_zero]

private theorem evalPairHom_zero_right_eq_sum_powers {K : Type*} [Field K] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (hcomm : Commute A 0) {d : ℕ} (hd : A ^ d = 0)
    (P : PlanePoly K) :
    ∃ c : Fin d → K, evalPairHom A 0 hcomm P = ∑ r : Fin d, c r • A ^ r.1 := by
  induction P using MvPolynomial.induction_on' with
  | monomial f a =>
    by_cases hf1 : f 1 = 0
    · rw [evalPairHom_monomial, hf1, pow_zero, Matrix.mul_one]
      by_cases hfd : f 0 < d
      · refine ⟨Pi.single ⟨f 0, hfd⟩ a, ?_⟩
        rw [Finset.sum_eq_single ⟨f 0, hfd⟩]
        · simp
        · intro r _ hr
          rw [Pi.single_eq_of_ne hr, zero_smul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · refine ⟨0, ?_⟩
        have hpow0 : A ^ f 0 = 0 := by
          rw [← Nat.sub_add_cancel (Nat.le_of_not_lt hfd), pow_add, hd, Matrix.mul_zero]
        simp [hpow0]
    · refine ⟨0, ?_⟩
      rw [evalPairHom_monomial, zero_pow hf1, Matrix.mul_zero, smul_zero]
      simp
  | add P Q ihP ihQ =>
    obtain ⟨cP, hcP⟩ := ihP
    obtain ⟨cQ, hcQ⟩ := ihQ
    refine ⟨cP + cQ, ?_⟩
    rw [map_add, hcP, hcQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [add_smul]

/-- For `n ≥ 2` over any field `K`, the type `D_n` principal nilpotent pair `(f, 0)` does NOT
admit a cyclic vector in `K^{2n}`. -/
theorem not_hasCyclicVector_soEvenPrincipalNilpotent_zero {n : ℕ} (hn : 2 ≤ n) (K : Type*)
    [Field K] (hcomm : Commute (soEvenPrincipalNilpotent n K) 0) :
    ¬ HasCyclicVector (soEvenPrincipalNilpotent n K) 0 hcomm := by
  rw [hasCyclicVector_iff]
  rintro ⟨v, hv⟩
  let f := soEvenPrincipalNilpotent n K
  let g : (Fin (2 * n - 1) → K) →ₗ[K] (Fin (2 * n) → K) :=
    { toFun := fun c ↦ ∑ r : Fin (2 * n - 1), c r • ((f ^ r.1).mulVec v)
      map_add' := fun c₁ c₂ ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by simp [add_smul]
      map_smul' := fun a c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hsurj : Function.Surjective g := by
    intro w
    obtain ⟨P, rfl⟩ := hv w
    obtain ⟨c, hc⟩ := evalPairHom_zero_right_eq_sum_powers f hcomm
      (soEvenPrincipalNilpotent_pow_eq_zero hn K) P
    refine ⟨c, ?_⟩
    dsimp [g]
    rw [hc, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun r _ ↦ by simp [Matrix.smul_mulVec]
  have hle : Module.finrank K (Fin (2 * n) → K) ≤ Module.finrank K (Fin (2 * n - 1) → K) :=
    g.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
  omega

/-- Explicit type `D_2` (`so_4`) witness verifying skew-symmetry, nilpotency `f ^ 3 = 0`,
commutativity `f * S = S * f`, the quadratic relation `S ^ 2 = -f ^ 2`, and non-cyclicity of
`(f, 0)`. -/
theorem soEven_two_witness (K : Type*) [Field K] :
    (soEvenPrincipalNilpotent 2 K)ᵀ * antiDiagForm 4 K +
      antiDiagForm 4 K * soEvenPrincipalNilpotent 2 K = 0 ∧
    (soEvenExtraCentralizer 2 K)ᵀ * antiDiagForm 4 K +
      antiDiagForm 4 K * soEvenExtraCentralizer 2 K = 0 ∧
    soEvenPrincipalNilpotent 2 K ^ 3 = 0 ∧
    soEvenPrincipalNilpotent 2 K * soEvenExtraCentralizer 2 K =
      soEvenExtraCentralizer 2 K * soEvenPrincipalNilpotent 2 K ∧
    soEvenExtraCentralizer 2 K ^ 2 = -(soEvenPrincipalNilpotent 2 K ^ 2) ∧
    ∀ hcomm : Commute (soEvenPrincipalNilpotent 2 K) 0,
      ¬ HasCyclicVector (soEvenPrincipalNilpotent 2 K) 0 hcomm := by
  refine ⟨soEvenPrincipalNilpotent_skew 2 K, soEvenExtraCentralizer_skew 2 K,
    soEvenPrincipalNilpotent_pow_eq_zero (by decide) K,
    commute_soEvenPrincipalNilpotent_soEvenExtraCentralizer 2 K, ?_,
    fun hcomm ↦ not_hasCyclicVector_soEvenPrincipalNilpotent_zero (by decide) K hcomm⟩
  simpa using soEvenExtraCentralizer_sq (by decide : 2 ≤ 2) K

/-- Explicit type `D_3` (`so_6`) witness verifying skew-symmetry, nilpotency `f ^ 5 = 0`,
commutativity `f * S = S * f`, the quadratic relation `S ^ 2 = f ^ 4`, and non-cyclicity of
`(f, 0)`. -/
theorem soEven_three_witness (K : Type*) [Field K] :
    (soEvenPrincipalNilpotent 3 K)ᵀ * antiDiagForm 6 K +
      antiDiagForm 6 K * soEvenPrincipalNilpotent 3 K = 0 ∧
    (soEvenExtraCentralizer 3 K)ᵀ * antiDiagForm 6 K +
      antiDiagForm 6 K * soEvenExtraCentralizer 3 K = 0 ∧
    soEvenPrincipalNilpotent 3 K ^ 5 = 0 ∧
    soEvenPrincipalNilpotent 3 K * soEvenExtraCentralizer 3 K =
      soEvenExtraCentralizer 3 K * soEvenPrincipalNilpotent 3 K ∧
    soEvenExtraCentralizer 3 K ^ 2 = soEvenPrincipalNilpotent 3 K ^ 4 ∧
    ∀ hcomm : Commute (soEvenPrincipalNilpotent 3 K) 0,
      ¬ HasCyclicVector (soEvenPrincipalNilpotent 3 K) 0 hcomm := by
  refine ⟨soEvenPrincipalNilpotent_skew 3 K, soEvenExtraCentralizer_skew 3 K,
    soEvenPrincipalNilpotent_pow_eq_zero (by decide) K,
    commute_soEvenPrincipalNilpotent_soEvenExtraCentralizer 3 K, ?_,
    fun hcomm ↦ not_hasCyclicVector_soEvenPrincipalNilpotent_zero (by decide) K hcomm⟩
  simpa using soEvenExtraCentralizer_sq (by decide : 2 ≤ 3) K

end SoEvenNilpotent

end AlgebraicGeometry

end
