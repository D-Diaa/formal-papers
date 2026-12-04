module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Associated Stirling Numbers, Diagonal Monotonicity, and Row Bounds

This module develops $2$-associated Stirling numbers of both kinds, Comtet's binomial expansion
identities for ordinary Stirling numbers, closed forms on upper diagonals and the column $k = 2$,
sharp diagonal and central monotonicity, and elementary central and row lower bounds.

## Main declarations

- `Nat.stirlingSecondAssoc2`, `Nat.stirlingFirstAssoc2`: $2$-associated Stirling numbers of both
  kinds, with complete recurrence, vanishing, positivity, and pointwise comparison
  (`Nat.stirlingSecondAssoc2_le_stirlingFirstAssoc2`) APIs.
- `Nat.stirlingSecond_eq_sum_choose_mul_stirlingSecondAssoc2`,
  `Nat.stirlingSecond_eq_sum_choose_sub_mul_stirlingSecondAssoc2`,
  `Nat.stirlingFirst_eq_sum_choose_mul_stirlingFirstAssoc2`,
  `Nat.stirlingFirst_eq_sum_choose_sub_mul_stirlingFirstAssoc2`: Comtet's binomial expansions.
- `Nat.stirlingSecondAssoc2_two_mul_mul`, `Nat.stirlingSecondAssoc2_two_mul`,
  `Nat.stirlingFirstAssoc2_two_mul_eq`, `Nat.pow_le_two_pow_mul_stirlingSecondAssoc2_two_mul`,
  `Real.div_two_pow_le_stirlingSecondAssoc2_two_mul`,
  `Real.div_two_pow_le_stirlingSecond_two_mul`, `Real.div_two_pow_le_stirlingFirst_two_mul`:
  central double-factorial closed forms and $(b / 2)^b$ lower bounds.
- `Nat.stirlingSecond_le_stirlingFirst`, `Nat.stirlingSecond_two_right`,
  `Nat.stirlingFirst_one_right_of_pos`, `Nat.stirlingSecond_sub_eq_sum`,
  `Nat.stirlingFirst_sub_eq_sum`, `Nat.stirlingSecond_sub_one_right`,
  `Nat.stirlingFirst_sub_one_right`, `Nat.stirlingSecond_sub_two_right`,
  `Nat.stirlingFirst_sub_two_right`, `Nat.stirlingSecond_sub_three_right`,
  `Nat.stirlingFirst_sub_three_right`: comparison and exact closed forms.
- `Nat.stirlingSecond_add_right_mono`, `Nat.stirlingSecond_add_right_strictMono`,
  `Nat.stirlingSecond_add_left_mono`, `Nat.stirlingSecond_add_left_strictMono`,
  `Nat.stirlingSecond_two_mul_mono`, `Nat.stirlingSecond_two_mul_strictMonoOn`,
  `Nat.stirlingFirst_add_right_mono`, `Nat.stirlingFirst_add_right_strictMono`,
  `Nat.stirlingFirst_add_left_mono`, `Nat.stirlingFirst_add_left_strictMono`,
  `Nat.stirlingFirst_add_left_strictMonoOn`, `Nat.stirlingFirst_two_mul_mono`,
  `Nat.stirlingFirst_two_mul_strictMonoOn`, `Nat.choose_two_le_stirlingSecond`,
  `Nat.choose_two_le_stirlingFirst`: sharp monotonicity and quadratic row lower bounds.
-/

@[expose] public section

open Finset

namespace Nat

/-! ### Two-associated Stirling numbers of both kinds -/

/-- The $2$-associated Stirling number of the second kind $S_2(n, k)$, counting partitions of an
$n$-element set into $k$ subsets each of cardinality at least $2$. -/
def stirlingSecondAssoc2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | 1, _ + 1 => 0
  | n + 2, k + 1 =>
    (k + 1) * stirlingSecondAssoc2 (n + 1) (k + 1) + (n + 1) * stirlingSecondAssoc2 n k

/-- Pattern-matching characterization of `Nat.stirlingSecondAssoc2`. -/
theorem stirlingSecondAssoc2_def (n k : ℕ) :
    stirlingSecondAssoc2 n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | 1, _ + 1 => 0
      | n + 2, k + 1 =>
        (k + 1) * stirlingSecondAssoc2 (n + 1) (k + 1) + (n + 1) * stirlingSecondAssoc2 n k := by
  rcases n with _ | _ | n <;> cases k <;> rfl

@[simp, grind =]
theorem stirlingSecondAssoc2_zero_zero : stirlingSecondAssoc2 0 0 = 1 := rfl

@[simp, grind =]
theorem stirlingSecondAssoc2_zero_succ (k : ℕ) : stirlingSecondAssoc2 0 (k + 1) = 0 := rfl

@[simp, grind =]
theorem stirlingSecondAssoc2_succ_zero (n : ℕ) : stirlingSecondAssoc2 (n + 1) 0 = 0 := rfl

@[simp, grind =]
theorem stirlingSecondAssoc2_one_succ (k : ℕ) : stirlingSecondAssoc2 1 (k + 1) = 0 := rfl

@[simp, grind =]
theorem stirlingSecondAssoc2_add_two_succ (n k : ℕ) :
    stirlingSecondAssoc2 (n + 2) (k + 1) =
      (k + 1) * stirlingSecondAssoc2 (n + 1) (k + 1) + (n + 1) * stirlingSecondAssoc2 n k :=
  rfl

/-- The $2$-associated Stirling number of the second kind $S_2(n, k)$ vanishes whenever
$n < 2 k$. -/
theorem stirlingSecondAssoc2_eq_zero_of_lt_two_mul :
    ∀ {n k : ℕ}, n < 2 * k → stirlingSecondAssoc2 n k = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | 1, _ + 1, _ => rfl
  | n + 2, k + 1, h => by
    rw [stirlingSecondAssoc2_add_two_succ,
      stirlingSecondAssoc2_eq_zero_of_lt_two_mul (by omega : n + 1 < 2 * (k + 1)),
      stirlingSecondAssoc2_eq_zero_of_lt_two_mul (by omega : n < 2 * k)]
    simp

/-- For $k \ge 1$ and $2 k \le n$, the $2$-associated Stirling number $S_2(n, k)$ is strictly
positive. -/
theorem stirlingSecondAssoc2_pos :
    ∀ {n k : ℕ}, 1 ≤ k → 2 * k ≤ n → 0 < stirlingSecondAssoc2 n k
  | 0, _, _, h => by omega
  | 1, _, _, h => by omega
  | _ + 2, 0, hk, _ => by omega
  | n + 2, k + 1, _, h => by
    rw [stirlingSecondAssoc2_add_two_succ]
    rcases eq_or_ne k 0 with rfl | hk0
    · cases n with
      | zero => simp
      | succ n =>
        exact Nat.add_pos_left
          (Nat.mul_pos (by omega) (stirlingSecondAssoc2_pos (by omega) (by omega))) _
    · exact Nat.add_pos_right _
        (Nat.mul_pos (by omega) (stirlingSecondAssoc2_pos (by omega) (by omega)))

private lemma pos_iff_of_vanish {f : ℕ → ℕ → ℕ} {c : ℕ} (h00 : f 0 0 = 1)
    (hs0 : ∀ n, f (n + 1) 0 = 0) (hvan : ∀ {n k}, n < c * k → f n k = 0)
    (hpos : ∀ {n k}, 1 ≤ k → c * k ≤ n → 0 < f n k) (n k : ℕ) :
    0 < f n k ↔ (n = 0 ∧ k = 0) ∨ (1 ≤ k ∧ c * k ≤ n) := by
  constructor
  · intro h
    rcases eq_or_ne k 0 with rfl | hk0
    · cases n with
      | zero => exact Or.inl ⟨rfl, rfl⟩
      | succ n => rw [hs0] at h; exact absurd h (Nat.lt_irrefl 0)
    · refine Or.inr ⟨by omega, ?_⟩
      by_contra hlt
      rw [hvan (by omega)] at h
      exact Nat.lt_irrefl 0 h
  · rintro (⟨rfl, rfl⟩ | ⟨hk, hnk⟩)
    · rw [h00]; exact Nat.zero_lt_one
    · exact hpos hk hnk

/-- Exact positivity criterion for `Nat.stirlingSecondAssoc2`: $S_2(n, k) > 0$ if and only if
either $(n, k) = (0, 0)$ or $1 \le k$ and $2 k \le n$. -/
theorem stirlingSecondAssoc2_pos_iff (n k : ℕ) :
    0 < stirlingSecondAssoc2 n k ↔ (n = 0 ∧ k = 0) ∨ (1 ≤ k ∧ 2 * k ≤ n) :=
  pos_iff_of_vanish stirlingSecondAssoc2_zero_zero stirlingSecondAssoc2_succ_zero
    stirlingSecondAssoc2_eq_zero_of_lt_two_mul stirlingSecondAssoc2_pos n k

/-- The $2$-associated Stirling number of the first kind $s_2(n, k)$, counting permutations of an
$n$-element set into $k$ disjoint cycles each of length at least $2$. -/
def stirlingFirstAssoc2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | 1, _ + 1 => 0
  | n + 2, k + 1 =>
    (n + 1) * (stirlingFirstAssoc2 (n + 1) (k + 1) + stirlingFirstAssoc2 n k)

/-- Pattern-matching characterization of `Nat.stirlingFirstAssoc2`. -/
theorem stirlingFirstAssoc2_def (n k : ℕ) :
    stirlingFirstAssoc2 n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | 1, _ + 1 => 0
      | n + 2, k + 1 =>
        (n + 1) * (stirlingFirstAssoc2 (n + 1) (k + 1) + stirlingFirstAssoc2 n k) := by
  rcases n with _ | _ | n <;> cases k <;> rfl

@[simp, grind =]
theorem stirlingFirstAssoc2_zero_zero : stirlingFirstAssoc2 0 0 = 1 := rfl

@[simp, grind =]
theorem stirlingFirstAssoc2_zero_succ (k : ℕ) : stirlingFirstAssoc2 0 (k + 1) = 0 := rfl

@[simp, grind =]
theorem stirlingFirstAssoc2_succ_zero (n : ℕ) : stirlingFirstAssoc2 (n + 1) 0 = 0 := rfl

@[simp, grind =]
theorem stirlingFirstAssoc2_one_succ (k : ℕ) : stirlingFirstAssoc2 1 (k + 1) = 0 := rfl

@[simp, grind =]
theorem stirlingFirstAssoc2_add_two_succ (n k : ℕ) :
    stirlingFirstAssoc2 (n + 2) (k + 1) =
      (n + 1) * (stirlingFirstAssoc2 (n + 1) (k + 1) + stirlingFirstAssoc2 n k) :=
  rfl

/-- The $2$-associated Stirling number of the first kind $s_2(n, k)$ vanishes whenever
$n < 2 k$. -/
theorem stirlingFirstAssoc2_eq_zero_of_lt_two_mul :
    ∀ {n k : ℕ}, n < 2 * k → stirlingFirstAssoc2 n k = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | 1, _ + 1, _ => rfl
  | n + 2, k + 1, h => by
    rw [stirlingFirstAssoc2_add_two_succ,
      stirlingFirstAssoc2_eq_zero_of_lt_two_mul (by omega : n + 1 < 2 * (k + 1)),
      stirlingFirstAssoc2_eq_zero_of_lt_two_mul (by omega : n < 2 * k)]
    simp

/-- Pointwise comparison $S_2(n, k) \le s_2(n, k)$ between $2$-associated Stirling numbers of the
second and first kinds for all $n, k \in \mathbb{N}$. -/
theorem stirlingSecondAssoc2_le_stirlingFirstAssoc2 :
    ∀ n k : ℕ, stirlingSecondAssoc2 n k ≤ stirlingFirstAssoc2 n k
  | 0, 0 => le_rfl
  | 0, _ + 1 => le_rfl
  | _ + 1, 0 => le_rfl
  | 1, _ + 1 => le_rfl
  | n + 2, k + 1 => by
    rw [stirlingSecondAssoc2_add_two_succ, stirlingFirstAssoc2_add_two_succ, mul_add]
    have ih1 := stirlingSecondAssoc2_le_stirlingFirstAssoc2 (n + 1) (k + 1)
    have ih2 := stirlingSecondAssoc2_le_stirlingFirstAssoc2 n k
    by_cases h : n + 1 < 2 * (k + 1)
    · rw [stirlingSecondAssoc2_eq_zero_of_lt_two_mul h, mul_zero, zero_add]
      exact (Nat.mul_le_mul_left (n + 1) ih2).trans (Nat.le_add_left _ _)
    · exact Nat.add_le_add
        ((Nat.mul_le_mul_right _ (by omega : k + 1 ≤ n + 1)).trans (Nat.mul_le_mul_left _ ih1))
        (Nat.mul_le_mul_left (n + 1) ih2)

/-- For $k \ge 1$ and $2 k \le n$, the $2$-associated Stirling number $s_2(n, k)$ is strictly
positive. -/
theorem stirlingFirstAssoc2_pos {n k : ℕ} (hk : 1 ≤ k) (h : 2 * k ≤ n) :
    0 < stirlingFirstAssoc2 n k :=
  lt_of_lt_of_le (stirlingSecondAssoc2_pos hk h) (stirlingSecondAssoc2_le_stirlingFirstAssoc2 n k)

/-- Exact positivity criterion for `Nat.stirlingFirstAssoc2`: $s_2(n, k) > 0$ if and only if
either $(n, k) = (0, 0)$ or $1 \le k$ and $2 k \le n$. -/
theorem stirlingFirstAssoc2_pos_iff (n k : ℕ) :
    0 < stirlingFirstAssoc2 n k ↔ (n = 0 ∧ k = 0) ∨ (1 ≤ k ∧ 2 * k ≤ n) :=
  pos_iff_of_vanish stirlingFirstAssoc2_zero_zero stirlingFirstAssoc2_succ_zero
    stirlingFirstAssoc2_eq_zero_of_lt_two_mul stirlingFirstAssoc2_pos n k

/-! ### Binomial expansion identities -/

private lemma sum_choose_succ_split (f : ℕ → ℕ → ℕ) (n k : ℕ) :
    ∑ j ∈ Finset.range (k + 2), (n + 1).choose j * f (n + 1 - j) (k + 1 - j) =
      (∑ j ∈ Finset.range (k + 2), n.choose j * f (n + 1 - j) (k + 1 - j)) +
        ∑ j ∈ Finset.range (k + 1), n.choose j * f (n - j) (k - j) := by
  rw [Finset.sum_range_succ' _ (k + 1),
    Finset.sum_range_succ' (fun j ↦ n.choose j * f (n + 1 - j) (k + 1 - j)) (k + 1)]
  simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.choose_succ_succ,
    Nat.succ_sub_succ_eq_sub, add_mul, Finset.sum_add_distrib]
  ring

private lemma assoc2_step_sum {f : ℕ → ℕ → ℕ} {c : ℕ → ℕ} {C n k : ℕ}
    (h0s : ∀ m, f 0 (m + 1) = 0) (hs0 : ∀ m, f (m + 1) 0 = 0) (h1s : ∀ m, f 1 (m + 1) = 0)
    (hrec : ∀ j ≤ k, j < n →
      f (n + 1 - j) (k + 1 - j) =
        c j * f (n - j) (k + 1 - j) + (n - j) * f (n - (j + 1)) (k + 1 - (j + 1)))
    (hlast1 : c (k + 1) * (n.choose (k + 1) * f (n - (k + 1)) 0) = 0)
    (hsum : ∀ j ≤ k + 1, j ≤ n → c j + j = C) :
    ∑ j ∈ Finset.range (k + 2), n.choose j * f (n + 1 - j) (k + 1 - j) =
      C * ∑ j ∈ Finset.range (k + 2), n.choose j * f (n - j) (k + 1 - j) := by
  have hterm : ∀ j ∈ Finset.range (k + 1),
      n.choose j * f (n + 1 - j) (k + 1 - j) =
        c j * (n.choose j * f (n - j) (k + 1 - j)) +
          (j + 1) * (n.choose (j + 1) * f (n - (j + 1)) (k + 1 - (j + 1))) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases lt_or_ge j n with hjn | hnj
    · rw [hrec j hjk hjn, mul_add]
      have habs : n.choose j * (n - j) = (j + 1) * n.choose (j + 1) := by
        have h := Nat.choose_succ_right_eq n j
        linarith
      calc
        n.choose j * (c j * f (n - j) (k + 1 - j)) +
            n.choose j * ((n - j) * f (n - (j + 1)) (k + 1 - (j + 1)))
            = c j * (n.choose j * f (n - j) (k + 1 - j)) +
                (n.choose j * (n - j)) * f (n - (j + 1)) (k + 1 - (j + 1)) := by ring
        _ = _ := by rw [habs]; ring
    · rcases eq_or_lt_of_le hnj with rfl | hlt
      · rw [show n + 1 - n = 1 by omega, show n - n = 0 by omega,
          show k + 1 - n = (k - n) + 1 by omega, h1s, h0s,
          Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
        simp
      · rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega : n < j + 1)]
        simp
  have hlast : n.choose (k + 1) * f (n + 1 - (k + 1)) (k + 1 - (k + 1)) = 0 := by
    by_cases h : n < k + 1
    · rw [Nat.choose_eq_zero_of_lt h, zero_mul]
    · rw [Nat.sub_self, show n + 1 - (k + 1) = (n - (k + 1)) + 1 by omega, hs0, mul_zero]
  rw [Finset.sum_range_succ _ (k + 1), hlast, add_zero, Finset.sum_congr rfl hterm,
    Finset.sum_add_distrib]
  have h1 :
      ∑ j ∈ Finset.range (k + 1), c j * (n.choose j * f (n - j) (k + 1 - j)) =
        ∑ j ∈ Finset.range (k + 2), c j * (n.choose j * f (n - j) (k + 1 - j)) := by
    rw [Finset.sum_range_succ _ (k + 1), Nat.sub_self, hlast1, add_zero]
  have h2 :
      ∑ j ∈ Finset.range (k + 1),
          (j + 1) * (n.choose (j + 1) * f (n - (j + 1)) (k + 1 - (j + 1))) =
        ∑ j ∈ Finset.range (k + 2), j * (n.choose j * f (n - j) (k + 1 - j)) := by
    rw [Finset.sum_range_succ' _ (k + 1), zero_mul, add_zero]
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hjn : j ≤ n
  · rw [← add_mul, hsum j hjk hjn]
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < j)]
    simp

/-- Comtet's binomial expansion of Stirling numbers of the second kind in terms of $2$-associated
Stirling numbers of the second kind:
$\genfrac{\{}{\}}{0pt}{}{n}{k} = \sum_{j=0}^{k} \binom{n}{j} S_2(n - j, k - j)$ for all
$n, k \in \mathbb{N}$. -/
theorem stirlingSecond_eq_sum_choose_mul_stirlingSecondAssoc2 (n k : ℕ) :
    stirlingSecond n k =
      ∑ j ∈ Finset.range (k + 1), n.choose j * stirlingSecondAssoc2 (n - j) (k - j) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [stirlingSecond_zero_succ]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      cases j <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [stirlingSecond_succ_succ, ih (k + 1), ih k,
        sum_choose_succ_split stirlingSecondAssoc2]
      refine congrArg (· + _) (assoc2_step_sum (c := fun j ↦ k + 1 - j) (C := k + 1) (n := n)
        (k := k) stirlingSecondAssoc2_zero_succ stirlingSecondAssoc2_succ_zero
        stirlingSecondAssoc2_one_succ (fun j hjk hjn ↦ ?_) (by simp)
        (fun j hjk _ ↦ by omega)).symm
      rw [show n + 1 - j = (n - j - 1) + 2 by omega, show k + 1 - j = (k - j) + 1 by omega,
        stirlingSecondAssoc2_add_two_succ, ← show k + 1 - j = (k - j) + 1 by omega,
        ← show n - j = (n - j - 1) + 1 by omega, ← show n - (j + 1) = n - j - 1 by omega,
        ← show k + 1 - (j + 1) = k - j by omega]

/-- Comtet's binomial expansion of unsigned Stirling numbers of the first kind in terms of
$2$-associated Stirling numbers of the first kind:
$\genfrac{[}{]}{0pt}{}{n}{k} = \sum_{j=0}^{k} \binom{n}{j} s_2(n - j, k - j)$ for all
$n, k \in \mathbb{N}$. -/
theorem stirlingFirst_eq_sum_choose_mul_stirlingFirstAssoc2 (n k : ℕ) :
    stirlingFirst n k =
      ∑ j ∈ Finset.range (k + 1), n.choose j * stirlingFirstAssoc2 (n - j) (k - j) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [stirlingFirst_zero_succ]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      cases j <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [stirlingFirst_succ_succ, ih (k + 1), ih k,
        sum_choose_succ_split stirlingFirstAssoc2]
      refine congrArg (· + _) (assoc2_step_sum (c := fun j ↦ n - j) (C := n) (n := n) (k := k)
        stirlingFirstAssoc2_zero_succ stirlingFirstAssoc2_succ_zero
        stirlingFirstAssoc2_one_succ (fun j hjk hjn ↦ ?_) ?_ (fun j _ hjn ↦ by omega)).symm
      · rw [show n + 1 - j = (n - j - 1) + 2 by omega, show k + 1 - j = (k - j) + 1 by omega,
          stirlingFirstAssoc2_add_two_succ, ← show k + 1 - j = (k - j) + 1 by omega,
          ← show n - j = (n - j - 1) + 1 by omega, ← show n - (j + 1) = n - j - 1 by omega,
          ← show k + 1 - (j + 1) = k - j by omega, mul_add]
      · rcases lt_or_ge n (k + 1) with hlt | hle
        · rw [Nat.choose_eq_zero_of_lt hlt, zero_mul, mul_zero]
        · rcases eq_or_lt_of_le hle with rfl | hgt
          · simp
          · rw [show n - (k + 1) = (n - (k + 2)) + 1 by omega,
              stirlingFirstAssoc2_succ_zero, mul_zero, mul_zero]

private lemma sum_choose_sub_of_sum_choose {S f : ℕ → ℕ → ℕ}
    (hexp : ∀ n k, S n k = ∑ j ∈ Finset.range (k + 1), n.choose j * f (n - j) (k - j))
    (hSvan : ∀ {n k}, n < k → S n k = 0) (hfvan : ∀ {n k}, n < 2 * k → f n k = 0) (n k : ℕ) :
    S n k = ∑ b ∈ Finset.range (k + 1), n.choose (k - b) * f (n - k + b) b := by
  by_cases hkn : k ≤ n
  · rw [hexp, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hbk : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    simp only [Nat.add_sub_cancel]
    rw [show n - (k - b) = n - k + b by omega, show k - (k - b) = b by omega]
  · rw [hSvan (by omega)]
    symm
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [Nat.sub_zero, Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    · rw [show n - k + b = b by omega, hfvan (by omega : b < 2 * b), mul_zero]

/-- Shifted binomial expansion of Stirling numbers of the second kind:
$\genfrac{\{}{\}}{0pt}{}{n}{k} = \sum_{b=0}^{k} \binom{n}{k - b} S_2(n - k + b, b)$ for all
$n, k \in \mathbb{N}$. -/
theorem stirlingSecond_eq_sum_choose_sub_mul_stirlingSecondAssoc2 (n k : ℕ) :
    stirlingSecond n k =
      ∑ b ∈ Finset.range (k + 1), n.choose (k - b) * stirlingSecondAssoc2 (n - k + b) b :=
  sum_choose_sub_of_sum_choose stirlingSecond_eq_sum_choose_mul_stirlingSecondAssoc2
    stirlingSecond_eq_zero_of_lt stirlingSecondAssoc2_eq_zero_of_lt_two_mul n k

/-- Shifted binomial expansion of unsigned Stirling numbers of the first kind:
$\genfrac{[}{]}{0pt}{}{n}{k} = \sum_{b=0}^{k} \binom{n}{k - b} s_2(n - k + b, b)$ for all
$n, k \in \mathbb{N}$. -/
theorem stirlingFirst_eq_sum_choose_sub_mul_stirlingFirstAssoc2 (n k : ℕ) :
    stirlingFirst n k =
      ∑ b ∈ Finset.range (k + 1), n.choose (k - b) * stirlingFirstAssoc2 (n - k + b) b :=
  sum_choose_sub_of_sum_choose stirlingFirst_eq_sum_choose_mul_stirlingFirstAssoc2
    stirlingFirst_eq_zero_of_lt stirlingFirstAssoc2_eq_zero_of_lt_two_mul n k

/-- Pointwise bound $S_2(n, k) \le \genfrac{\{}{\}}{0pt}{}{n}{k}$ for all $n, k \in \mathbb{N}$. -/
theorem stirlingSecondAssoc2_le_stirlingSecond (n k : ℕ) :
    stirlingSecondAssoc2 n k ≤ stirlingSecond n k := by
  rw [stirlingSecond_eq_sum_choose_mul_stirlingSecondAssoc2]
  simpa using Finset.single_le_sum
    (f := fun j ↦ n.choose j * stirlingSecondAssoc2 (n - j) (k - j))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos k))

/-- Pointwise bound $s_2(n, k) \le \genfrac{[}{]}{0pt}{}{n}{k}$ for all $n, k \in \mathbb{N}$. -/
theorem stirlingFirstAssoc2_le_stirlingFirst (n k : ℕ) :
    stirlingFirstAssoc2 n k ≤ stirlingFirst n k := by
  rw [stirlingFirst_eq_sum_choose_mul_stirlingFirstAssoc2]
  simpa using Finset.single_le_sum
    (f := fun j ↦ n.choose j * stirlingFirstAssoc2 (n - j) (k - j))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos k))

/-! ### Central $2$-associated values, double-factorial formula, and lower bounds -/

/-- Double-factorial recurrence $S_2(2(b + 1), b + 1) = (2 b + 1) S_2(2 b, b)$ on the central
line. -/
theorem stirlingSecondAssoc2_two_mul_succ (b : ℕ) :
    stirlingSecondAssoc2 (2 * (b + 1)) (b + 1) = (2 * b + 1) * stirlingSecondAssoc2 (2 * b) b := by
  rw [show 2 * (b + 1) = 2 * b + 2 by ring, stirlingSecondAssoc2_add_two_succ,
    stirlingSecondAssoc2_eq_zero_of_lt_two_mul (by omega : 2 * b + 1 < 2 * (b + 1))]
  simp

/-- On the central line $n = 2 b$, the $2$-associated Stirling numbers of both kinds coincide:
$s_2(2 b, b) = S_2(2 b, b)$. -/
theorem stirlingFirstAssoc2_two_mul_eq (b : ℕ) :
    stirlingFirstAssoc2 (2 * b) b = stirlingSecondAssoc2 (2 * b) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [show 2 * (b + 1) = 2 * b + 2 by ring, stirlingFirstAssoc2_add_two_succ,
      stirlingFirstAssoc2_eq_zero_of_lt_two_mul (by omega : 2 * b + 1 < 2 * (b + 1)),
      zero_add, ih, ← show 2 * (b + 1) = 2 * b + 2 by ring, stirlingSecondAssoc2_two_mul_succ]

/-- Multiplicative closed form $S_2(2 b, b) \cdot 2^b b! = (2 b)!$ for all $b \in \mathbb{N}$. -/
theorem stirlingSecondAssoc2_two_mul_mul (b : ℕ) :
    stirlingSecondAssoc2 (2 * b) b * (2 ^ b * b.factorial) = (2 * b).factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    calc
      stirlingSecondAssoc2 (2 * (b + 1)) (b + 1) * (2 ^ (b + 1) * (b + 1).factorial)
          = (2 * b + 2) * (2 * b + 1) *
              (stirlingSecondAssoc2 (2 * b) b * (2 ^ b * b.factorial)) := by
        rw [stirlingSecondAssoc2_two_mul_succ, pow_succ, Nat.factorial_succ]
        ring
      _ = (2 * b + 2) * (2 * b + 1) * (2 * b).factorial := by rw [ih]
      _ = (2 * (b + 1)).factorial := by
        rw [show 2 * (b + 1) = (2 * b + 1) + 1 by ring, Nat.factorial_succ (2 * b + 1),
          Nat.factorial_succ (2 * b)]
        ring

/-- Exact closed form $S_2(2 b, b) = (2 b)! / (2^b b!)$ for all $b \in \mathbb{N}$. -/
theorem stirlingSecondAssoc2_two_mul (b : ℕ) :
    stirlingSecondAssoc2 (2 * b) b = (2 * b).factorial / (2 ^ b * b.factorial) := by
  rw [← stirlingSecondAssoc2_two_mul_mul b,
    Nat.mul_div_cancel _ (Nat.mul_pos (pow_pos (by decide) b) (Nat.factorial_pos b))]

/-- Exact closed form $s_2(2 b, b) = (2 b)! / (2^b b!)$ for all $b \in \mathbb{N}$. -/
theorem stirlingFirstAssoc2_two_mul (b : ℕ) :
    stirlingFirstAssoc2 (2 * b) b = (2 * b).factorial / (2 ^ b * b.factorial) := by
  rw [stirlingFirstAssoc2_two_mul_eq, stirlingSecondAssoc2_two_mul]

private lemma stirlingSecondAssoc2_two_mul_le_stirlingSecond_two_mul (b : ℕ) :
    stirlingSecondAssoc2 (2 * b) b ≤ stirlingSecond (2 * b) b :=
  stirlingSecondAssoc2_le_stirlingSecond (2 * b) b

private lemma stirlingFirstAssoc2_two_mul_le_stirlingFirst_two_mul (b : ℕ) :
    stirlingFirstAssoc2 (2 * b) b ≤ stirlingFirst (2 * b) b :=
  stirlingFirstAssoc2_le_stirlingFirst (2 * b) b

private lemma pow_mul_factorial_le_factorial_add (b a : ℕ) :
    b ^ a * b.factorial ≤ (b + a).factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc, show b + (a + 1) = (b + a) + 1 by ring, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega : b ≤ b + a + 1) ih

/-- Elementary natural-number central lower bound $b^b \le 2^b S_2(2 b, b)$ for all
$b \in \mathbb{N}$. -/
theorem pow_le_two_pow_mul_stirlingSecondAssoc2_two_mul (b : ℕ) :
    b ^ b ≤ 2 ^ b * stirlingSecondAssoc2 (2 * b) b := by
  have h := pow_mul_factorial_le_factorial_add b b
  rw [← two_mul, ← stirlingSecondAssoc2_two_mul_mul b] at h
  have h' : b ^ b * b.factorial ≤ (2 ^ b * stirlingSecondAssoc2 (2 * b) b) * b.factorial := by
    linarith
  exact Nat.le_of_mul_le_mul_right h' (Nat.factorial_pos b)

end Nat

namespace Real

/-- Central lower bound $(b / 2)^b \le S_2(2 b, b)$ over $\mathbb{R}$ for all $b \in \mathbb{N}$. -/
theorem div_two_pow_le_stirlingSecondAssoc2_two_mul (b : ℕ) :
    ((b : ℝ) / 2) ^ b ≤ (Nat.stirlingSecondAssoc2 (2 * b) b : ℝ) := by
  rw [div_pow, div_le_iff₀ (by positivity)]
  have h : ((b ^ b : ℕ) : ℝ) ≤ ((2 ^ b * Nat.stirlingSecondAssoc2 (2 * b) b : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_two_pow_mul_stirlingSecondAssoc2_two_mul b
  push_cast at h
  linarith

/-- Central lower bound $(b / 2)^b \le \genfrac{\{}{\}}{0pt}{}{2 b}{b}$ over $\mathbb{R}$ for all
$b \in \mathbb{N}$. -/
theorem div_two_pow_le_stirlingSecond_two_mul (b : ℕ) :
    ((b : ℝ) / 2) ^ b ≤ (Nat.stirlingSecond (2 * b) b : ℝ) :=
  (div_two_pow_le_stirlingSecondAssoc2_two_mul b).trans
    (by exact_mod_cast Nat.stirlingSecondAssoc2_two_mul_le_stirlingSecond_two_mul b)

/-- Central lower bound $(b / 2)^b \le \genfrac{[}{]}{0pt}{}{2 b}{b}$ over $\mathbb{R}$ for all
$b \in \mathbb{N}$. -/
theorem div_two_pow_le_stirlingFirst_two_mul (b : ℕ) :
    ((b : ℝ) / 2) ^ b ≤ (Nat.stirlingFirst (2 * b) b : ℝ) := by
  refine (div_two_pow_le_stirlingSecondAssoc2_two_mul b).trans ?_
  rw [← Nat.stirlingFirstAssoc2_two_mul_eq]
  exact_mod_cast Nat.stirlingFirstAssoc2_two_mul_le_stirlingFirst_two_mul b

end Real

namespace Nat

/-! ### Exact closed forms, positivity, and comparison for ordinary Stirling numbers -/

private lemma sum_choose_sub_eq_sum_choose_add {S f : ℕ → ℕ → ℕ}
    (hexp : ∀ n k, S n k = ∑ b ∈ Finset.range (k + 1), n.choose (k - b) * f (n - k + b) b)
    (hfvan : ∀ {n k}, n < 2 * k → f n k = 0) {n d : ℕ} (hd : d ≤ n) :
    S n (n - d) = ∑ b ∈ Finset.range (d + 1), n.choose (d + b) * f (d + b) b := by
  rw [hexp]
  have h1 :
      ∑ b ∈ Finset.range (n - d + 1), n.choose (n - d - b) * f (n - (n - d) + b) b =
        ∑ b ∈ Finset.range (n - d + 1), n.choose (d + b) * f (d + b) b := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb' : b ≤ n - d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [show n - d - b = n - (d + b) by omega, Nat.choose_symm (by omega),
      show n - (n - d) + b = d + b by omega]
  rw [h1]
  have hsub1 :
      ∑ b ∈ Finset.range (n - d + 1), n.choose (d + b) * f (d + b) b =
        ∑ b ∈ Finset.range (max (n - d) d + 1), n.choose (d + b) * f (d + b) b := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun b _ hb ↦ ?_
    simp only [Finset.mem_range, not_lt] at hb
    rw [Nat.choose_eq_zero_of_lt (by omega : n < d + b), zero_mul]
  have hsub2 :
      ∑ b ∈ Finset.range (d + 1), n.choose (d + b) * f (d + b) b =
        ∑ b ∈ Finset.range (max (n - d) d + 1), n.choose (d + b) * f (d + b) b := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun b _ hb ↦ ?_
    simp only [Finset.mem_range, not_lt] at hb
    rw [hfvan (by omega : d + b < 2 * b), mul_zero]
  rw [hsub1, hsub2]

/-- Upper-diagonal expansion of Stirling numbers of the second kind: for all $d \le n$,
$\genfrac{\{}{\}}{0pt}{}{n}{n - d} = \sum_{b=0}^{d} \binom{n}{d + b} S_2(d + b, b)$. -/
theorem stirlingSecond_sub_eq_sum {n d : ℕ} (hd : d ≤ n) :
    stirlingSecond n (n - d) =
      ∑ b ∈ Finset.range (d + 1), n.choose (d + b) * stirlingSecondAssoc2 (d + b) b :=
  sum_choose_sub_eq_sum_choose_add stirlingSecond_eq_sum_choose_sub_mul_stirlingSecondAssoc2
    stirlingSecondAssoc2_eq_zero_of_lt_two_mul hd

/-- Upper-diagonal expansion of unsigned Stirling numbers of the first kind: for all $d \le n$,
$\genfrac{[}{]}{0pt}{}{n}{n - d} = \sum_{b=0}^{d} \binom{n}{d + b} s_2(d + b, b)$. -/
theorem stirlingFirst_sub_eq_sum {n d : ℕ} (hd : d ≤ n) :
    stirlingFirst n (n - d) =
      ∑ b ∈ Finset.range (d + 1), n.choose (d + b) * stirlingFirstAssoc2 (d + b) b :=
  sum_choose_sub_eq_sum_choose_add stirlingFirst_eq_sum_choose_sub_mul_stirlingFirstAssoc2
    stirlingFirstAssoc2_eq_zero_of_lt_two_mul hd

/-- Closed form $\genfrac{\{}{\}}{0pt}{}{n}{2} = 2^{n - 1} - 1$ for all $n \ge 1$. -/
theorem stirlingSecond_two_right {n : ℕ} (hn : 1 ≤ n) :
    stirlingSecond n 2 = 2 ^ (n - 1) - 1 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    cases n with
    | zero => omega
    | succ m =>
      rw [stirlingSecond_succ_succ, stirlingSecond_one_right, ih]
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      simp only [Nat.add_sub_cancel, pow_succ']
      omega

/-- Closed form $\genfrac{[}{]}{0pt}{}{n}{1} = (n - 1)!$ for all $n \ge 1$. -/
theorem stirlingFirst_one_right_of_pos {n : ℕ} (hn : 1 ≤ n) :
    stirlingFirst n 1 = (n - 1).factorial := by
  cases n with
  | zero => omega
  | succ m => simpa using stirlingFirst_one_right m

/-- First upper diagonal $\genfrac{\{}{\}}{0pt}{}{n}{n - 1} = \binom{n}{2}$ for all $n \ge 1$. -/
theorem stirlingSecond_sub_one_right {n : ℕ} (hn : 1 ≤ n) :
    stirlingSecond n (n - 1) = n.choose 2 := by
  rw [stirlingSecond_sub_eq_sum hn]; simp [Finset.sum_range_succ]

/-- First upper diagonal $\genfrac{[}{]}{0pt}{}{n}{n - 1} = \binom{n}{2}$ for all $n \ge 1$. -/
theorem stirlingFirst_sub_one_right {n : ℕ} (hn : 1 ≤ n) :
    stirlingFirst n (n - 1) = n.choose 2 := by
  rw [stirlingFirst_sub_eq_sum hn]; simp [Finset.sum_range_succ]

/-- Second upper diagonal $\genfrac{\{}{\}}{0pt}{}{n}{n - 2} = \binom{n}{3} + 3 \binom{n}{4}$ for
all $n \ge 2$. -/
theorem stirlingSecond_sub_two_right {n : ℕ} (hn : 2 ≤ n) :
    stirlingSecond n (n - 2) = n.choose 3 + 3 * n.choose 4 := by
  rw [stirlingSecond_sub_eq_sum hn]; simp [Finset.sum_range_succ]; ring

/-- Second upper diagonal $\genfrac{[}{]}{0pt}{}{n}{n - 2} = 2 \binom{n}{3} + 3 \binom{n}{4}$ for
all $n \ge 2$. -/
theorem stirlingFirst_sub_two_right {n : ℕ} (hn : 2 ≤ n) :
    stirlingFirst n (n - 2) = 2 * n.choose 3 + 3 * n.choose 4 := by
  rw [stirlingFirst_sub_eq_sum hn]; simp [Finset.sum_range_succ]; ring

/-- Third upper diagonal
$\genfrac{\{}{\}}{0pt}{}{n}{n - 3} = \binom{n}{4} + 10 \binom{n}{5} + 15 \binom{n}{6}$ for all
$n \ge 3$. -/
theorem stirlingSecond_sub_three_right {n : ℕ} (hn : 3 ≤ n) :
    stirlingSecond n (n - 3) = n.choose 4 + 10 * n.choose 5 + 15 * n.choose 6 := by
  rw [stirlingSecond_sub_eq_sum hn]; simp [Finset.sum_range_succ]; ring

/-- Third upper diagonal
$\genfrac{[}{]}{0pt}{}{n}{n - 3} = 6 \binom{n}{4} + 20 \binom{n}{5} + 15 \binom{n}{6}$ for all
$n \ge 3$. -/
theorem stirlingFirst_sub_three_right {n : ℕ} (hn : 3 ≤ n) :
    stirlingFirst n (n - 3) = 6 * n.choose 4 + 20 * n.choose 5 + 15 * n.choose 6 := by
  rw [stirlingFirst_sub_eq_sum hn]; simp [Finset.sum_range_succ]; ring

/-- Pointwise comparison $\genfrac{\{}{\}}{0pt}{}{n}{k} \le \genfrac{[}{]}{0pt}{}{n}{k}$ for all
$n, k \in \mathbb{N}$. -/
theorem stirlingSecond_le_stirlingFirst (n k : ℕ) :
    stirlingSecond n k ≤ stirlingFirst n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [stirlingSecond_succ_succ, stirlingFirst_succ_succ]
      by_cases h : n < k + 1
      · rw [stirlingSecond_eq_zero_of_lt h, mul_zero, zero_add]
        exact (ih k).trans (Nat.le_add_left _ _)
      · exact Nat.add_le_add
          ((Nat.mul_le_mul_right _ (by omega : k + 1 ≤ n)).trans
            (Nat.mul_le_mul_left n (ih (k + 1))))
          (ih k)

/-- Positivity $\genfrac{\{}{\}}{0pt}{}{n}{k} > 0$ for all $1 \le k \le n$. -/
theorem stirlingSecond_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < stirlingSecond n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · rw [stirlingSecond_self]; exact Nat.zero_lt_one
    · cases k with
      | zero => omega
      | succ j =>
        rw [stirlingSecond_succ_succ]
        exact Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos j) (ih (by omega) (by omega))) _

/-- Exact positivity criterion for `Nat.stirlingSecond`: $\genfrac{\{}{\}}{0pt}{}{n}{k} > 0$ if and
only if either $(n, k) = (0, 0)$ or $1 \le k \le n$. -/
theorem stirlingSecond_pos_iff (n k : ℕ) :
    0 < stirlingSecond n k ↔ (n = 0 ∧ k = 0) ∨ (1 ≤ k ∧ k ≤ n) := by
  simpa only [one_mul] using pos_iff_of_vanish (c := 1) stirlingSecond_zero
    stirlingSecond_succ_zero (fun h ↦ stirlingSecond_eq_zero_of_lt (by simpa using h))
    (fun hk hkn ↦ stirlingSecond_pos hk (by simpa using hkn)) n k

/-- Positivity $\genfrac{[}{]}{0pt}{}{n}{k} > 0$ for all $1 \le k \le n$. -/
theorem stirlingFirst_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < stirlingFirst n k :=
  lt_of_lt_of_le (stirlingSecond_pos hk hkn) (stirlingSecond_le_stirlingFirst n k)

/-- Exact positivity criterion for `Nat.stirlingFirst`: $\genfrac{[}{]}{0pt}{}{n}{k} > 0$ if and
only if either $(n, k) = (0, 0)$ or $1 \le k \le n$. -/
theorem stirlingFirst_pos_iff (n k : ℕ) :
    0 < stirlingFirst n k ↔ (n = 0 ∧ k = 0) ∨ (1 ≤ k ∧ k ≤ n) := by
  simpa only [one_mul] using pos_iff_of_vanish (c := 1) stirlingFirst_zero
    stirlingFirst_succ_zero (fun h ↦ stirlingFirst_eq_zero_of_lt (by simpa using h))
    (fun hk hkn ↦ stirlingFirst_pos hk (by simpa using hkn)) n k

/-! ### Diagonal and central monotonicity and row lower bounds -/

private lemma strictMonoOn_Ici_of_lt_succ {f : ℕ → ℕ} {a : ℕ}
    (hstep : ∀ n, a ≤ n → f n < f (n + 1)) : StrictMonoOn f (Set.Ici a) := by
  intro m hm n hn hmn
  clear hn
  induction n, hmn using Nat.le_induction with
  | base => exact hstep m hm
  | succ k hk ih => exact ih.trans (hstep k (hm.trans (Nat.le_of_succ_le hk)))

private lemma two_mul_mono_of {f : ℕ → ℕ → ℕ}
    (hright : ∀ j, Monotone (fun i ↦ f (i + j) i))
    (hleft : ∀ {i}, 1 ≤ i → Monotone (fun j ↦ f (i + j) i)) :
    Monotone (fun n ↦ f (2 * n) n) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  calc
    f (2 * n) n = f (n + n) n := by rw [two_mul]
    _ ≤ f ((n + 1) + n) (n + 1) := hright n (Nat.le_succ n)
    _ ≤ f ((n + 1) + (n + 1)) (n + 1) := hleft (Nat.succ_pos n) (Nat.le_succ n)
    _ = f (2 * (n + 1)) (n + 1) := by rw [two_mul]

private lemma two_mul_strictMonoOn_of {f : ℕ → ℕ → ℕ}
    (hright : ∀ {j}, 1 ≤ j → StrictMono (fun i ↦ f (i + j) i))
    (hleft : ∀ {i}, 1 ≤ i → Monotone (fun j ↦ f (i + j) i)) :
    StrictMonoOn (fun n ↦ f (2 * n) n) (Set.Ici 1) := by
  refine strictMonoOn_Ici_of_lt_succ fun n hn ↦ ?_
  calc
    f (2 * n) n = f (n + n) n := by rw [two_mul]
    _ < f ((n + 1) + n) (n + 1) := hright hn (Nat.lt_succ_self n)
    _ ≤ f ((n + 1) + (n + 1)) (n + 1) := hleft (Nat.succ_pos n) (Nat.le_succ n)
    _ = f (2 * (n + 1)) (n + 1) := by rw [two_mul]

/-- For every $j \in \mathbb{N}$, the diagonal $i \mapsto \genfrac{\{}{\}}{0pt}{}{i + j}{i}$ is
monotone increasing on $\mathbb{N}$. -/
theorem stirlingSecond_add_right_mono (j : ℕ) :
    Monotone (fun i ↦ stirlingSecond (i + j) i) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  rw [Nat.succ_add, stirlingSecond_succ_succ]
  exact Nat.le_add_left _ _

/-- For every $j \ge 1$, the diagonal sequence $i \mapsto \genfrac{\{}{\}}{0pt}{}{i + j}{i}$ is
strictly increasing on all of $\mathbb{N}$. -/
theorem stirlingSecond_add_right_strictMono {j : ℕ} (hj : 1 ≤ j) :
    StrictMono (fun i ↦ stirlingSecond (i + j) i) := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  rw [Nat.succ_add, stirlingSecond_succ_succ]
  exact Nat.lt_add_of_pos_left
    (Nat.mul_pos (Nat.succ_pos i) (stirlingSecond_pos (Nat.succ_pos i) (by omega)))

/-- For every $i \ge 1$, the column sequence $j \mapsto \genfrac{\{}{\}}{0pt}{}{i + j}{i}$ is
monotone increasing on $\mathbb{N}$. -/
theorem stirlingSecond_add_left_mono {i : ℕ} (hi : 1 ≤ i) :
    Monotone (fun j ↦ stirlingSecond (i + j) i) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  rw [← add_assoc, stirlingSecond_succ_left _ _ (by omega)]
  exact (Nat.le_mul_of_pos_left _ (by omega : 0 < i)).trans (Nat.le_add_right _ _)

/-- For every $i \ge 2$, the column sequence $j \mapsto \genfrac{\{}{\}}{0pt}{}{i + j}{i}$ is
strictly increasing on $\mathbb{N}$. -/
theorem stirlingSecond_add_left_strictMono {i : ℕ} (hi : 2 ≤ i) :
    StrictMono (fun j ↦ stirlingSecond (i + j) i) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  rw [← add_assoc, stirlingSecond_succ_left _ _ (by omega)]
  have hpos : 0 < stirlingSecond (i + j) i := stirlingSecond_pos (by omega) (by omega)
  exact lt_of_lt_of_le (by nlinarith : stirlingSecond (i + j) i < i * stirlingSecond (i + j) i)
    (Nat.le_add_right _ _)

/-- The central sequence $n \mapsto \genfrac{\{}{\}}{0pt}{}{2 n}{n}$ is monotone increasing on
$\mathbb{N}$. -/
theorem stirlingSecond_two_mul_mono : Monotone (fun n ↦ stirlingSecond (2 * n) n) :=
  two_mul_mono_of stirlingSecond_add_right_mono stirlingSecond_add_left_mono

/-- The central sequence $n \mapsto \genfrac{\{}{\}}{0pt}{}{2 n}{n}$ is strictly increasing on
$\{n \in \mathbb{N} \mid 1 \le n\}$. -/
theorem stirlingSecond_two_mul_strictMonoOn :
    StrictMonoOn (fun n ↦ stirlingSecond (2 * n) n) (Set.Ici 1) :=
  two_mul_strictMonoOn_of stirlingSecond_add_right_strictMono stirlingSecond_add_left_mono

/-- For every $j \in \mathbb{N}$, the diagonal sequence $i \mapsto \genfrac{[}{]}{0pt}{}{i + j}{i}$
is monotone increasing on $\mathbb{N}$. -/
theorem stirlingFirst_add_right_mono (j : ℕ) :
    Monotone (fun i ↦ stirlingFirst (i + j) i) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  rw [Nat.succ_add, stirlingFirst_succ_succ]
  exact Nat.le_add_left _ _

/-- For every $j \ge 1$, the diagonal sequence $i \mapsto \genfrac{[}{]}{0pt}{}{i + j}{i}$ is
strictly increasing on all of $\mathbb{N}$. -/
theorem stirlingFirst_add_right_strictMono {j : ℕ} (hj : 1 ≤ j) :
    StrictMono (fun i ↦ stirlingFirst (i + j) i) := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  rw [Nat.succ_add, stirlingFirst_succ_succ]
  exact Nat.lt_add_of_pos_left
    (Nat.mul_pos (by omega : 0 < i + j) (stirlingFirst_pos (Nat.succ_pos i) (by omega)))

/-- For every $i \ge 1$, the column sequence $j \mapsto \genfrac{[}{]}{0pt}{}{i + j}{i}$ is
monotone increasing on $\mathbb{N}$. -/
theorem stirlingFirst_add_left_mono {i : ℕ} (hi : 1 ≤ i) :
    Monotone (fun j ↦ stirlingFirst (i + j) i) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  rw [← add_assoc, stirlingFirst_succ_left _ _ (by omega)]
  exact (Nat.le_mul_of_pos_left _ (by omega : 0 < i + j)).trans (Nat.le_add_right _ _)

/-- For every $i \ge 2$, the column sequence $j \mapsto \genfrac{[}{]}{0pt}{}{i + j}{i}$ is
strictly increasing on $\mathbb{N}$. -/
theorem stirlingFirst_add_left_strictMono {i : ℕ} (hi : 2 ≤ i) :
    StrictMono (fun j ↦ stirlingFirst (i + j) i) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  rw [← add_assoc, stirlingFirst_succ_left _ _ (by omega)]
  have hpos : 0 < stirlingFirst (i + j) i := stirlingFirst_pos (by omega) (by omega)
  exact lt_of_lt_of_le (by nlinarith : stirlingFirst (i + j) i < (i + j) * stirlingFirst (i + j) i)
    (Nat.le_add_right _ _)

/-- For every $i \ge 1$, the column sequence $j \mapsto \genfrac{[}{]}{0pt}{}{i + j}{i}$ is
strictly increasing on $\{j \in \mathbb{N} \mid 1 \le j\}$. -/
theorem stirlingFirst_add_left_strictMonoOn {i : ℕ} (hi : 1 ≤ i) :
    StrictMonoOn (fun j ↦ stirlingFirst (i + j) i) (Set.Ici 1) := by
  refine strictMonoOn_Ici_of_lt_succ fun j hj ↦ ?_
  rw [← add_assoc, stirlingFirst_succ_left _ _ (by omega)]
  have hpos : 0 < stirlingFirst (i + j) i := stirlingFirst_pos (by omega) (by omega)
  exact lt_of_lt_of_le (by nlinarith : stirlingFirst (i + j) i < (i + j) * stirlingFirst (i + j) i)
    (Nat.le_add_right _ _)

/-- The central sequence $n \mapsto \genfrac{[}{]}{0pt}{}{2 n}{n}$ is monotone increasing on
$\mathbb{N}$. -/
theorem stirlingFirst_two_mul_mono : Monotone (fun n ↦ stirlingFirst (2 * n) n) :=
  two_mul_mono_of stirlingFirst_add_right_mono stirlingFirst_add_left_mono

/-- The central sequence $n \mapsto \genfrac{[}{]}{0pt}{}{2 n}{n}$ is strictly increasing on
$\{n \in \mathbb{N} \mid 1 \le n\}$. -/
theorem stirlingFirst_two_mul_strictMonoOn :
    StrictMonoOn (fun n ↦ stirlingFirst (2 * n) n) (Set.Ici 1) :=
  two_mul_strictMonoOn_of stirlingFirst_add_right_strictMono stirlingFirst_add_left_mono

/-- Quadratic row lower bound $\binom{n}{2} \le \genfrac{\{}{\}}{0pt}{}{n}{k}$ for all
$2 \le k < n$. -/
theorem choose_two_le_stirlingSecond {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    n.choose 2 ≤ stirlingSecond n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hkn) with rfl | hlt
    · rw [stirlingSecond_succ_self_left]
    · have hle_choose : n ≤ n.choose 2 := by
        rw [Nat.choose_two_right]
        have hmul : 2 * n ≤ n * (n - 1) := by
          rw [mul_comm]
          exact Nat.mul_le_mul_left n (by omega)
        omega
      have hih : n.choose 2 ≤ stirlingSecond n k := ih hk hlt
      cases k with
      | zero => omega
      | succ j =>
        rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, stirlingSecond_succ_succ]
        calc
          n + n.choose 2 ≤ n.choose 2 + n.choose 2 := Nat.add_le_add_right hle_choose _
          _ = 2 * n.choose 2 := (two_mul _).symm
          _ ≤ (j + 1) * stirlingSecond n (j + 1) := Nat.mul_le_mul (by omega) hih
          _ ≤ (j + 1) * stirlingSecond n (j + 1) + stirlingSecond n j := Nat.le_add_right _ _

/-- Quadratic row lower bound $\binom{n}{2} \le \genfrac{[}{]}{0pt}{}{n}{k}$ for all
$2 \le k < n$. -/
theorem choose_two_le_stirlingFirst {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    n.choose 2 ≤ stirlingFirst n k :=
  (choose_two_le_stirlingSecond hk hkn).trans (stirlingSecond_le_stirlingFirst n k)

/-- Non-vacuity and sharpness witness on `ℕ`: exhibits strict separation
$S_2(3, 1) = 1 < 2 = s_2(3, 1)$, central agreement $S_2(4, 2) = s_2(4, 2) = 3$, and failure of
column monotonicity at $i = 0$ and central strict monotonicity at $n = 0$. -/
theorem exists_associatedStirling_sharpness_witness :
    Nontrivial ℕ ∧
      stirlingSecondAssoc2 3 1 < stirlingFirstAssoc2 3 1 ∧
      stirlingSecondAssoc2 4 2 = 3 ∧
      stirlingFirstAssoc2 4 2 = 3 ∧
      ¬ Monotone (fun j ↦ stirlingSecond (0 + j) 0) ∧
      ¬ StrictMono (fun n ↦ stirlingSecond (2 * n) n) := by
  refine ⟨inferInstance, by decide, by decide, by decide, ?_, ?_⟩
  · intro h
    have hle := h (Nat.zero_le 1)
    revert hle
    decide
  · intro h
    have hlt := h Nat.zero_lt_one
    revert hlt
    decide

end Nat
