module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Algebra.BigOperators.Fin

/-!
# Sums of Nonzero Squares and $k$-Additive Arithmetic Functions

This module develops foundational predicates and basic arithmetic properties for natural numbers
expressible as sums of $m$ nonzero squares (`Nat.IsSumNonzeroSquares` and
`Nat.sumNonzeroSquaresSet`) together with restricted $k$-additivity of arithmetic functions on a
subset $S \subseteq \mathbb{N}$ (`ArithmeticFunction.IsKAdditiveOn`).

## Main declarations

* `Nat.IsSumNonzeroSquares`, `Nat.isSumNonzeroSquares_def`, `Nat.isSumNonzeroSquares_iff`,
  `Nat.IsSumNonzeroSquares.le`, `Nat.IsSumNonzeroSquares.pos`,
  `Nat.IsSumNonzeroSquares.not_of_lt`, `Nat.isSumNonzeroSquares_zero_iff`,
  `Nat.isSumNonzeroSquares_one_iff`, `Nat.isSumNonzeroSquares_two_iff`,
  `Nat.isSumNonzeroSquares_three_iff`, `Nat.isSumNonzeroSquares_four_iff`,
  `Nat.IsSumNonzeroSquares.add`, `Nat.IsSumNonzeroSquares.succ_add_sq`,
  `Nat.IsSumNonzeroSquares.sq_add_succ`, `Nat.IsSumNonzeroSquares.mul_sq`,
  `Nat.isSumNonzeroSquares_two_mul_iff_exists_fin_sum`.
* `Nat.sumNonzeroSquaresSet`, `Nat.sumNonzeroSquaresSet_def`, `Nat.mem_sumNonzeroSquaresSet`,
  `Nat.isSumNonzeroSquares_two_two`, `Nat.isSumNonzeroSquares_five_two`,
  `Nat.isSumNonzeroSquares_eight_two`, `Nat.isSumNonzeroSquares_ten_two`,
  `Nat.isSumNonzeroSquares_thirteen_two`, `Nat.isSumNonzeroSquares_eighteen_two`,
  `Nat.isSumNonzeroSquares_twenty_two`, `Nat.isSumNonzeroSquares_thirtyTwo_two`,
  `Nat.not_isSumNonzeroSquares_one_two`, `Nat.not_isSumNonzeroSquares_three_two`.
* `ArithmeticFunction.IsKAdditiveOn`, `ArithmeticFunction.isKAdditiveOn_def`,
  `ArithmeticFunction.isKAdditiveOn_iff`, `ArithmeticFunction.IsKAdditiveOn.mono`,
  `ArithmeticFunction.isKAdditiveOn_natId`, `ArithmeticFunction.isKAdditiveOn_castId`,
  `ArithmeticFunction.isKAdditiveOn_one_of_two_le`.
-/

@[expose] public section

namespace Nat

/-! ### Sums of nonzero squares -/

/-- A natural number `n` is a sum of `m` nonzero squares if there exists a tuple `x : Fin m → ℕ`
with `0 < x i` for all `i` such that `∑ i, x i ^ 2 = n`. -/
def IsSumNonzeroSquares (n m : ℕ) : Prop :=
  ∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧ (∑ i, x i ^ 2) = n

/-- Defining formula for `Nat.IsSumNonzeroSquares`. -/
theorem isSumNonzeroSquares_def (n m : ℕ) :
    n.IsSumNonzeroSquares m = ∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧ (∑ i, x i ^ 2) = n :=
  rfl

/-- Characterization of `Nat.IsSumNonzeroSquares`. -/
@[simp, grind =]
theorem isSumNonzeroSquares_iff (n m : ℕ) :
    n.IsSumNonzeroSquares m ↔ ∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧ (∑ i, x i ^ 2) = n :=
  Iff.rfl

/-- Any sum of `m` nonzero squares is at least `m`. -/
theorem IsSumNonzeroSquares.le {n m : ℕ} (h : n.IsSumNonzeroSquares m) : m ≤ n := by
  rcases h with ⟨x, hx, rfl⟩
  calc
    m = ∑ _i : Fin m, 1 := by simp
    _ ≤ ∑ i : Fin m, x i ^ 2 := Finset.sum_le_sum fun i _ ↦ Nat.one_le_pow 2 (x i) (hx i)

/-- Any sum of `m > 0` nonzero squares is positive. -/
theorem IsSumNonzeroSquares.pos {n m : ℕ} (hm : 0 < m) (h : n.IsSumNonzeroSquares m) : 0 < n :=
  lt_of_lt_of_le hm h.le

/-- No natural number `n < m` is a sum of `m` nonzero squares. -/
theorem IsSumNonzeroSquares.not_of_lt {n m : ℕ} (hnm : n < m) : ¬ n.IsSumNonzeroSquares m :=
  fun h ↦ absurd h.le (not_le_of_gt hnm)

/-- A natural number is a sum of `0` nonzero squares if and only if it equals `0`. -/
theorem isSumNonzeroSquares_zero_iff {n : ℕ} : n.IsSumNonzeroSquares 0 ↔ n = 0 := by
  constructor
  · rintro ⟨x, _, rfl⟩
    simp
  · rintro rfl
    exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩

/-- A natural number is a sum of `1` nonzero square if and only if it is the square of a positive
natural number. -/
theorem isSumNonzeroSquares_one_iff {n : ℕ} :
    n.IsSumNonzeroSquares 1 ↔ ∃ a, 0 < a ∧ a ^ 2 = n := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x 0, hx 0, by simp⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun _ ↦ a, fun _ ↦ ha, by simp⟩

/-- A natural number is a sum of `2` nonzero squares if and only if it equals `a ^ 2 + b ^ 2` for
some positive natural numbers `a` and `b`. -/
theorem isSumNonzeroSquares_two_iff {n : ℕ} :
    n.IsSumNonzeroSquares 2 ↔ ∃ a b, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = n := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x 0, x 1, hx 0, hx 1, by simp [Fin.sum_univ_two]⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨![a, b], Fin.forall_fin_two.mpr ⟨ha, hb⟩, ?_⟩
    simp [Fin.sum_univ_two]

/-- A natural number is a sum of `3` nonzero squares if and only if it equals
`a ^ 2 + b ^ 2 + c ^ 2` for some positive natural numbers `a`, `b`, and `c`. -/
theorem isSumNonzeroSquares_three_iff {n : ℕ} :
    n.IsSumNonzeroSquares 3 ↔ ∃ a b c, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 + c ^ 2 = n := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x 0, x 1, x 2, hx 0, hx 1, hx 2, by simp [Fin.sum_univ_three]⟩
  · rintro ⟨a, b, c, ha, hb, hc, rfl⟩
    refine ⟨![a, b, c], Fin.cases ha (Fin.cases hb (Fin.cases hc finZeroElim)), ?_⟩
    simp [Fin.sum_univ_three]

/-- A natural number is a sum of `4` nonzero squares if and only if it equals
`a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2` for some positive natural numbers `a`, `b`, `c`, and `d`. -/
theorem isSumNonzeroSquares_four_iff {n : ℕ} :
    n.IsSumNonzeroSquares 4 ↔
      ∃ a b c d, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x 0, x 1, x 2, x 3, hx 0, hx 1, hx 2, hx 3, by simp [Fin.sum_univ_four]⟩
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩
    refine ⟨![a, b, c, d],
      Fin.cases ha (Fin.cases hb (Fin.cases hc (Fin.cases hd finZeroElim))), ?_⟩
    simp [Fin.sum_univ_four]

/-- Sums of nonzero squares are closed under addition, adding the counts of summands. -/
theorem IsSumNonzeroSquares.add {n₁ n₂ m₁ m₂ : ℕ}
    (h₁ : n₁.IsSumNonzeroSquares m₁) (h₂ : n₂.IsSumNonzeroSquares m₂) :
    (n₁ + n₂).IsSumNonzeroSquares (m₁ + m₂) := by
  rcases h₁ with ⟨x₁, hx₁, rfl⟩
  rcases h₂ with ⟨x₂, hx₂, rfl⟩
  refine ⟨Fin.addCases (motive := fun _ ↦ ℕ) x₁ x₂, fun i ↦ ?_, ?_⟩
  · cases i using Fin.addCases with
    | left j => simpa using hx₁ j
    | right j => simpa using hx₂ j
  · rw [Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by simp

/-- Adding a nonzero square `a ^ 2` to a sum of `m` nonzero squares yields a sum of `m + 1`
nonzero squares. -/
theorem IsSumNonzeroSquares.succ_add_sq {n m a : ℕ}
    (hn : n.IsSumNonzeroSquares m) (ha : 0 < a) :
    (n + a ^ 2).IsSumNonzeroSquares (m + 1) :=
  hn.add (isSumNonzeroSquares_one_iff.mpr ⟨a, ha, rfl⟩)

/-- Prepending a nonzero square `a ^ 2` to a sum of `m` nonzero squares yields a sum of `m + 1`
nonzero squares. -/
theorem IsSumNonzeroSquares.sq_add_succ {a n m : ℕ}
    (ha : 0 < a) (hn : n.IsSumNonzeroSquares m) :
    (a ^ 2 + n).IsSumNonzeroSquares (m + 1) :=
  add_comm n (a ^ 2) ▸ hn.succ_add_sq ha

/-- Multiplying a sum of `m` nonzero squares by a nonzero square `d ^ 2` preserves representability
as a sum of `m` nonzero squares. -/
theorem IsSumNonzeroSquares.mul_sq {d n m : ℕ} (hd : 0 < d) (hn : n.IsSumNonzeroSquares m) :
    (d ^ 2 * n).IsSumNonzeroSquares m := by
  rcases hn with ⟨x, hx, rfl⟩
  refine ⟨fun i ↦ d * x i, fun i ↦ Nat.mul_pos hd (hx i), ?_⟩
  simp_rw [mul_pow, ← Finset.mul_sum]

/-- A natural number is a sum of `2 * k` nonzero squares if and only if it is a sum of `k`
elements each of which is a sum of `2` nonzero squares. -/
theorem isSumNonzeroSquares_two_mul_iff_exists_fin_sum {n k : ℕ} :
    n.IsSumNonzeroSquares (2 * k) ↔
      ∃ A : Fin k → ℕ, (∀ i, (A i).IsSumNonzeroSquares 2) ∧ (∑ i, A i) = n := by
  induction k generalizing n with
  | zero =>
    rw [mul_zero, isSumNonzeroSquares_zero_iff]
    constructor
    · rintro rfl
      exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩
    · rintro ⟨A, _, rfl⟩
      simp
  | succ k ih =>
    rw [Nat.mul_succ]
    constructor
    · rintro ⟨x, hx, rfl⟩
      let x₁ : Fin (2 * k) → ℕ := fun i ↦ x (Fin.castAdd 2 i)
      let x₂ : Fin 2 → ℕ := fun i ↦ x (Fin.natAdd (2 * k) i)
      have h₁ : (∑ i, x₁ i ^ 2).IsSumNonzeroSquares (2 * k) :=
        ⟨x₁, fun i ↦ hx _, rfl⟩
      have h₂ : (∑ i, x₂ i ^ 2).IsSumNonzeroSquares 2 :=
        ⟨x₂, fun i ↦ hx _, rfl⟩
      obtain ⟨A', hA', hsum'⟩ := ih.mp h₁
      refine ⟨Fin.snoc A' (∑ i, x₂ i ^ 2), fun i ↦ ?_, ?_⟩
      · refine Fin.lastCases ?_ ?_ i
        · simpa using h₂
        · intro j
          simpa using hA' j
      · rw [Fin.sum_snoc, hsum', ← Fin.sum_univ_add (f := fun i ↦ x i ^ 2)]
    · rintro ⟨A, hA, rfl⟩
      rw [Fin.sum_univ_castSucc]
      have h₁ : (∑ i : Fin k, A (Fin.castSucc i)).IsSumNonzeroSquares (2 * k) :=
        ih.mpr ⟨fun i ↦ A (Fin.castSucc i), fun i ↦ hA _, rfl⟩
      exact h₁.add (hA (Fin.last k))

/-- The set of natural numbers expressible as a sum of `m` nonzero squares. -/
def sumNonzeroSquaresSet (m : ℕ) : Set ℕ :=
  {n | n.IsSumNonzeroSquares m}

/-- Defining formula for `Nat.sumNonzeroSquaresSet`. -/
theorem sumNonzeroSquaresSet_def (m : ℕ) :
    sumNonzeroSquaresSet m = {n | n.IsSumNonzeroSquares m} :=
  rfl

/-- Membership characterization for `Nat.sumNonzeroSquaresSet`. -/
@[simp, grind =]
theorem mem_sumNonzeroSquaresSet {n m : ℕ} :
    n ∈ sumNonzeroSquaresSet m ↔ n.IsSumNonzeroSquares m :=
  Iff.rfl

/-- `2 = 1 ^ 2 + 1 ^ 2` is a sum of two nonzero squares. -/
theorem isSumNonzeroSquares_two_two : IsSumNonzeroSquares 2 2 :=
  isSumNonzeroSquares_two_iff.mpr ⟨1, 1, by decide, by decide, rfl⟩

/-- `5 = 1 ^ 2 + 2 ^ 2` is a sum of two nonzero squares. -/
theorem isSumNonzeroSquares_five_two : IsSumNonzeroSquares 5 2 :=
  isSumNonzeroSquares_two_iff.mpr ⟨1, 2, by decide, by decide, rfl⟩

/-- `8 = 2 ^ 2 + 2 ^ 2` is a sum of two nonzero squares. -/
theorem isSumNonzeroSquares_eight_two : IsSumNonzeroSquares 8 2 :=
  isSumNonzeroSquares_two_iff.mpr ⟨2, 2, by decide, by decide, rfl⟩

/-- `10 = 1 ^ 2 + 3 ^ 2` is a sum of two nonzero squares. -/
theorem isSumNonzeroSquares_ten_two : IsSumNonzeroSquares 10 2 :=
  isSumNonzeroSquares_two_iff.mpr ⟨1, 3, by decide, by decide, rfl⟩

/-- `13 = 2 ^ 2 + 3 ^ 2` is a sum of two nonzero squares. -/
theorem isSumNonzeroSquares_thirteen_two : IsSumNonzeroSquares 13 2 :=
  isSumNonzeroSquares_two_iff.mpr ⟨2, 3, by decide, by decide, rfl⟩

/-- `18 = 3 ^ 2 + 3 ^ 2` is a sum of two nonzero squares. -/
theorem isSumNonzeroSquares_eighteen_two : IsSumNonzeroSquares 18 2 :=
  isSumNonzeroSquares_two_iff.mpr ⟨3, 3, by decide, by decide, rfl⟩

/-- `20 = 2 ^ 2 + 4 ^ 2` is a sum of two nonzero squares. -/
theorem isSumNonzeroSquares_twenty_two : IsSumNonzeroSquares 20 2 :=
  isSumNonzeroSquares_two_iff.mpr ⟨2, 4, by decide, by decide, rfl⟩

/-- `32 = 4 ^ 2 + 4 ^ 2` is a sum of two nonzero squares. -/
theorem isSumNonzeroSquares_thirtyTwo_two : IsSumNonzeroSquares 32 2 :=
  isSumNonzeroSquares_two_iff.mpr ⟨4, 4, by decide, by decide, rfl⟩

/-- `1` is not a sum of two nonzero squares. -/
theorem not_isSumNonzeroSquares_one_two : ¬ IsSumNonzeroSquares 1 2 :=
  IsSumNonzeroSquares.not_of_lt (by decide)

/-- `3` is not a sum of two nonzero squares. -/
theorem not_isSumNonzeroSquares_three_two : ¬ IsSumNonzeroSquares 3 2 := by
  rw [isSumNonzeroSquares_two_iff]
  rintro ⟨a, b, ha, hb, hab⟩
  have ha1 : a = 1 := by nlinarith
  have hb1 : b = 1 := by nlinarith
  subst ha1 hb1
  simp at hab

end Nat

namespace ArithmeticFunction

/-! ### Restricted $k$-additivity on a subset of $\mathbb{N}$ -/

/-- An arithmetic function `f : ArithmeticFunction R` is `k`-additive on `S : Set ℕ` if
`f (∑ i, a i) = ∑ i, f (a i)` for every `k`-tuple `a : Fin k → ℕ` with `∀ i, a i ∈ S`. -/
def IsKAdditiveOn {R : Type*} [AddCommMonoid R]
    (f : ArithmeticFunction R) (k : ℕ) (S : Set ℕ) : Prop :=
  ∀ a : Fin k → ℕ, (∀ i, a i ∈ S) → f (∑ i, a i) = ∑ i, f (a i)

/-- Defining formula for `ArithmeticFunction.IsKAdditiveOn`. -/
theorem isKAdditiveOn_def {R : Type*} [AddCommMonoid R]
    (f : ArithmeticFunction R) (k : ℕ) (S : Set ℕ) :
    f.IsKAdditiveOn k S =
      ∀ a : Fin k → ℕ, (∀ i, a i ∈ S) → f (∑ i, a i) = ∑ i, f (a i) :=
  rfl

/-- Characterization of `ArithmeticFunction.IsKAdditiveOn`. -/
@[simp, grind =]
theorem isKAdditiveOn_iff {R : Type*} [AddCommMonoid R]
    {f : ArithmeticFunction R} {k : ℕ} {S : Set ℕ} :
    f.IsKAdditiveOn k S ↔
      ∀ a : Fin k → ℕ, (∀ i, a i ∈ S) → f (∑ i, a i) = ∑ i, f (a i) :=
  Iff.rfl

/-- If `f` is `k`-additive on `T` and `S ⊆ T`, then `f` is `k`-additive on `S`. -/
theorem IsKAdditiveOn.mono {R : Type*} [AddCommMonoid R] {f : ArithmeticFunction R} {k : ℕ}
    {S T : Set ℕ} (hf : f.IsKAdditiveOn k T) (hST : S ⊆ T) : f.IsKAdditiveOn k S :=
  fun a ha ↦ hf a fun i ↦ hST (ha i)

/-- The identity arithmetic function on `ℕ` is `k`-additive on every subset `S ⊆ ℕ`. -/
theorem isKAdditiveOn_natId (k : ℕ) (S : Set ℕ) :
    (ArithmeticFunction.id : ArithmeticFunction ℕ).IsKAdditiveOn k S := by
  intro a _
  simp

/-- The coerced identity arithmetic function `(ArithmeticFunction.id : ArithmeticFunction R)` is
`k`-additive on every subset `S ⊆ ℕ`. -/
theorem isKAdditiveOn_castId {R : Type*} [AddCommMonoidWithOne R] (k : ℕ) (S : Set ℕ) :
    (ArithmeticFunction.id : ArithmeticFunction R).IsKAdditiveOn k S := by
  intro a _
  simp

/-- The Dirichlet identity `(1 : ArithmeticFunction R)` is `k`-additive on any subset `S ⊆ ℕ`
whose elements are all at least `2`. -/
theorem isKAdditiveOn_one_of_two_le {R : Type*} [AddCommMonoid R] [One R]
    {k : ℕ} {S : Set ℕ} (hS : ∀ s ∈ S, 2 ≤ s) :
    (1 : ArithmeticFunction R).IsKAdditiveOn k S := by
  intro a ha
  cases k with
  | zero => simp
  | succ m =>
    have hzero : ∀ i, (1 : ArithmeticFunction R) (a i) = 0 := fun i ↦
      ArithmeticFunction.one_apply_ne (by have := hS (a i) (ha i); omega)
    have hge : 2 ≤ ∑ i, a i := by
      have h0 : 2 ≤ a 0 := hS (a 0) (ha 0)
      have hle : a 0 ≤ ∑ i, a i :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
      omega
    rw [ArithmeticFunction.one_apply_ne (by omega), Finset.sum_eq_zero fun i _ ↦ hzero i]

end ArithmeticFunction
