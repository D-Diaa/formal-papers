module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bunder's NegaFibonacci Numeration System

In Bunder's negaFibonacci numeration system, every rational integer `n : ℤ` admits a unique
canonical representation without a sign bit as a finite binary expansion
$$n = \sum_{j = 0}^{t - 1} d_j (-1)^j F_{j + 1}$$
where $F_1 = 1, F_2 = 1, F_3 = 2, F_4 = 3, \dots$ are the Fibonacci numbers (`Nat.fib (j + 1)`),
digits $d_j \in \{\mathrm{false}, \mathrm{true}\}$ satisfy the Zeckendorf non-adjacency condition
$\neg (d_j \land d_{j + 1})$ for all $j$, and no trailing `false` digits occur
($d_{t - 1} = \mathrm{true}$ for $n \neq 0$, and the empty list for $n = 0$). All results are
proved under standard Lean axioms.

## Main definitions

* `PaperLib.Int.negaFibTerm`, `PaperLib.Int.negaFibValAux`, `PaperLib.Int.negaFibVal`,
  `PaperLib.Int.negaFibWordVal`: little-endian and most-significant-digit-first negaFibonacci
  evaluation maps.
* `PaperLib.Int.NoAdjTrue`, `PaperLib.Int.IsCanonicalNegaFib`: Zeckendorf non-adjacency and
  canonical negaFibonacci predicates with `Decidable` instances.
* `PaperLib.Int.negaFibDigits`, `PaperLib.Int.negaFibWord`: constructive canonical little-endian
  and most-significant-digit-first negaFibonacci expansions for all integers.
* `PaperLib.Int.negaFibLSB`: least significant bit of the canonical negaFibonacci expansion.

## Main results

* `PaperLib.Int.negaFibVal_le_fib`, `PaperLib.Int.one_sub_fib_le_negaFibVal`,
  `PaperLib.Int.pos_interval_of_isCanonicalNegaFib_odd`,
  `PaperLib.Int.neg_interval_of_isCanonicalNegaFib_even`: tight extremal bounds and disjoint
  odd/even interval partitions.
* `PaperLib.Int.exists_isCanonicalNegaFib_val`, `PaperLib.Int.isCanonicalNegaFib_negaFibDigits`,
  `PaperLib.Int.negaFibVal_negaFibDigits`, `PaperLib.Int.eq_negaFibDigits_of_isCanonicalNegaFib`,
  `PaperLib.Int.NoAdjTrue.replicate_false_append`,
  `PaperLib.Int.exists_replicate_false_append_negaFibWord`,
  `PaperLib.Int.noAdjTrue_and_negaFibWordVal_eq_iff`: Bunder's existence and uniqueness theorem
  (and `↔` characterization up to leading zeros).
* `PaperLib.Int.negaFibLSB_sub_one_of_true`, `PaperLib.Int.negaFibLSB_add_one_of_true`: adjacent
  unit-bit exclusion laws on the least significant bit.
* `PaperLib.Int.negaFibWord_fib_odd`, `PaperLib.Int.negaFibWord_fib_even`,
  `PaperLib.Int.isFib_negaFibWord_iff`: regular-word characterization of Fibonacci numbers via
  `1(00)^k` and `(10)^k 1`.
* `PaperLib.Int.floor_mul_one_sub_inv_goldenRatio_eq`,
  `PaperLib.Int.floor_mul_one_sub_inv_goldenRatio_of_pos`: exact Sturmian floor identity
  connecting negaFibonacci expansions with multiplication by
  $\gamma = (3 - \sqrt{5}) / 2 = 1 - \varphi^{-1}$.

## References

* M. W. Bunder, *Zeckendorf Representations Using Negative Fibonacci Numbers*,
  The Fibonacci Quarterly **30** (1992), doi:10.1080/00150517.1992.12429361.
* Jean-Paul Allouche and Jeffrey Shallit, *Automatic Sequences*, Cambridge University Press
  (2003), doi:10.1017/cbo9780511546563.
-/

public section

namespace PaperLib.Int

/-! ### 1. NegaFibonacci Basis Terms and Word Evaluation -/

section NegaFibEval

/-- Place value `(-1 : ℤ) ^ j * Nat.fib (j + 1)` at 0-based index `j : ℕ` in the negaFibonacci
numeration system (`+1, -1, +2, -3, +5, -8, ...`). -/
@[expose] def negaFibTerm (j : ℕ) : ℤ :=
  (-1 : ℤ) ^ j * (Nat.fib (j + 1) : ℤ)

theorem negaFibTerm_def (j : ℕ) :
    negaFibTerm j = (-1 : ℤ) ^ j * (Nat.fib (j + 1) : ℤ) :=
  rfl

@[simp, grind =]
theorem negaFibTerm_zero : negaFibTerm 0 = 1 := by
  simp [negaFibTerm]

@[simp, grind =]
theorem negaFibTerm_one : negaFibTerm 1 = -1 := by
  simp [negaFibTerm]

/-- Even-index evaluation `negaFibTerm (2 * k) = Nat.fib (2 * k + 1)`. -/
@[simp]
theorem negaFibTerm_two_mul (k : ℕ) :
    negaFibTerm (2 * k) = (Nat.fib (2 * k + 1) : ℤ) := by
  simp [negaFibTerm, pow_mul]

/-- Odd-index evaluation `negaFibTerm (2 * k + 1) = -(Nat.fib (2 * k + 2) : ℤ)`. -/
@[simp]
theorem negaFibTerm_two_mul_add_one (k : ℕ) :
    negaFibTerm (2 * k + 1) = -(Nat.fib (2 * k + 2) : ℤ) := by
  simp [negaFibTerm, pow_succ, pow_mul]

/-- Fundamental alternating Fibonacci recurrence:
`negaFibTerm j = negaFibTerm (j + 1) + negaFibTerm (j + 2)`. -/
theorem negaFibTerm_eq_add_succ (j : ℕ) :
    negaFibTerm j = negaFibTerm (j + 1) + negaFibTerm (j + 2) := by
  rw [negaFibTerm_def, negaFibTerm_def, negaFibTerm_def]
  have hfib : (Nat.fib (j + 3) : ℤ) = (Nat.fib (j + 1) : ℤ) + (Nat.fib (j + 2) : ℤ) := by
    exact_mod_cast Nat.fib_add_two (n := j + 1)
  rw [show j + 1 + 1 = j + 2 from rfl, show j + 2 + 1 = j + 3 from rfl, hfib,
    pow_succ, pow_succ, pow_succ]
  ring

/-- Shifted little-endian negaFibonacci evaluation starting at place index `j : ℕ`. -/
@[expose] def negaFibValAux : ℕ → List Bool → ℤ
  | _, [] => 0
  | j, false :: ds => negaFibValAux (j + 1) ds
  | j, true :: ds => negaFibTerm j + negaFibValAux (j + 1) ds

@[simp, grind =]
theorem negaFibValAux_nil (j : ℕ) : negaFibValAux j [] = 0 :=
  rfl

@[simp, grind =]
theorem negaFibValAux_false_cons (j : ℕ) (ds : List Bool) :
    negaFibValAux j (false :: ds) = negaFibValAux (j + 1) ds :=
  rfl

@[simp, grind =]
theorem negaFibValAux_true_cons (j : ℕ) (ds : List Bool) :
    negaFibValAux j (true :: ds) = negaFibTerm j + negaFibValAux (j + 1) ds :=
  rfl

@[simp]
theorem negaFibValAux_cons (j : ℕ) (b : Bool) (ds : List Bool) :
    negaFibValAux j (b :: ds) = (if b then negaFibTerm j else 0) + negaFibValAux (j + 1) ds := by
  cases b <;> simp

@[simp]
theorem negaFibValAux_append (j : ℕ) (ds₁ ds₂ : List Bool) :
    negaFibValAux j (ds₁ ++ ds₂) =
      negaFibValAux j ds₁ + negaFibValAux (j + ds₁.length) ds₂ := by
  induction ds₁ generalizing j with
  | nil => simp
  | cons b ds₁ ih =>
    simp only [List.cons_append, List.length_cons, negaFibValAux_cons, ih]
    rw [show j + (ds₁.length + 1) = j + 1 + ds₁.length by omega]
    ring

@[simp]
theorem negaFibValAux_replicate_false (j m : ℕ) :
    negaFibValAux j (List.replicate m false) = 0 := by
  induction m generalizing j with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih]

/-- Little-endian negaFibonacci evaluation of a binary digit list `ds : List Bool`:
`PaperLib.Int.negaFibVal ds = ∑ j, if ds[j] then (-1)^j * F_{j+1} else 0`. -/
@[expose] def negaFibVal (ds : List Bool) : ℤ :=
  negaFibValAux 0 ds

theorem negaFibVal_def (ds : List Bool) : negaFibVal ds = negaFibValAux 0 ds :=
  rfl

@[simp, grind =]
theorem negaFibVal_nil : negaFibVal [] = 0 :=
  rfl

@[simp]
theorem negaFibVal_append (ds₁ ds₂ : List Bool) :
    negaFibVal (ds₁ ++ ds₂) = negaFibVal ds₁ + negaFibValAux ds₁.length ds₂ := by
  simp [negaFibVal_def]

theorem negaFibVal_append_false (ds : List Bool) :
    negaFibVal (ds ++ [false]) = negaFibVal ds := by
  simp

theorem negaFibVal_append_true (ds : List Bool) :
    negaFibVal (ds ++ [true]) = negaFibVal ds + negaFibTerm ds.length := by
  simp

theorem negaFibVal_append_replicate_false (ds : List Bool) (m : ℕ) :
    negaFibVal (ds ++ List.replicate m false) = negaFibVal ds := by
  simp

@[simp]
theorem negaFibVal_replicate_false (m : ℕ) :
    negaFibVal (List.replicate m false) = 0 := by
  simp [negaFibVal_def]

/-- Most-significant-digit-first negaFibonacci evaluation of `w : List Bool`. -/
@[expose] def negaFibWordVal (w : List Bool) : ℤ :=
  negaFibVal w.reverse

theorem negaFibWordVal_def (w : List Bool) : negaFibWordVal w = negaFibVal w.reverse :=
  rfl

@[simp, grind =]
theorem negaFibWordVal_nil : negaFibWordVal [] = 0 :=
  rfl

@[simp]
theorem negaFibWordVal_false_cons (w : List Bool) :
    negaFibWordVal (false :: w) = negaFibWordVal w := by
  simp [negaFibWordVal_def]

@[simp]
theorem negaFibWordVal_true_cons (w : List Bool) :
    negaFibWordVal (true :: w) = negaFibWordVal w + negaFibTerm w.length := by
  simp [negaFibWordVal_def]

@[simp]
theorem negaFibWordVal_replicate_false_append (m : ℕ) (w : List Bool) :
    negaFibWordVal (List.replicate m false ++ w) = negaFibWordVal w := by
  simp [negaFibWordVal_def]

end NegaFibEval

/-! ### 2. Zeckendorf Non-Adjacency and Tight Interval Bounds -/

section CanonicalBounds

/-- Zeckendorf non-adjacency predicate on a binary digit list `ds : List Bool`: no two adjacent
entries equal `true`. -/
inductive NoAdjTrue : List Bool → Prop
  | nil : NoAdjTrue []
  | single (b : Bool) : NoAdjTrue [b]
  | cons_false {b : Bool} {ds : List Bool} : NoAdjTrue (b :: ds) → NoAdjTrue (false :: b :: ds)
  | cons_true_false {ds : List Bool} : NoAdjTrue ds → NoAdjTrue (true :: false :: ds)

theorem noAdjTrue_iff_forall {ds : List Bool} :
    NoAdjTrue ds ↔ ∀ i : ℕ, (hi : i + 1 < ds.length) → ¬ (ds[i] = true ∧ ds[i + 1] = true) := by
  constructor
  · intro h
    induction h with
    | nil =>
      intro i hi
      simp at hi
    | single _ =>
      intro i hi
      simp at hi
    | @cons_false b ds' _ ih =>
      intro i hi
      rcases i with _ | i
      · simp
      · have hi' : i + 1 < (b :: ds').length := by
          simp only [List.length_cons] at hi ⊢
          omega
        have h1 : (false :: b :: ds')[i + 1] = (b :: ds')[i] := rfl
        have h2 : (false :: b :: ds')[i + 1 + 1] = (b :: ds')[i + 1] := rfl
        rw [h1, h2]
        exact ih i hi'
    | @cons_true_false ds' _ ih =>
      intro i hi
      rcases i with _ | _ | i
      · simp
      · simp
      · have hi' : i + 1 < ds'.length := by
          simp only [List.length_cons] at hi ⊢
          omega
        have h1 : (true :: false :: ds')[i + 2] = ds'[i] := rfl
        have h2 : (true :: false :: ds')[i + 2 + 1] = ds'[i + 1] := rfl
        rw [h1, h2]
        exact ih i hi'
  · intro h
    match ds with
    | [] => exact NoAdjTrue.nil
    | [b] => exact NoAdjTrue.single b
    | false :: b :: ds' =>
      refine NoAdjTrue.cons_false ((noAdjTrue_iff_forall).mpr fun i hi ↦ ?_)
      have hi' : (i + 1) + 1 < (false :: b :: ds').length := by
        simp only [List.length_cons] at hi ⊢
        omega
      have h1 : (false :: b :: ds')[i + 1] = (b :: ds')[i] := rfl
      have h2 : (false :: b :: ds')[i + 1 + 1] = (b :: ds')[i + 1] := rfl
      rw [← h1, ← h2]
      exact h (i + 1) hi'
    | true :: true :: _ =>
      exfalso
      exact h 0 (by simp) ⟨rfl, rfl⟩
    | true :: false :: ds' =>
      refine NoAdjTrue.cons_true_false ((noAdjTrue_iff_forall).mpr fun i hi ↦ ?_)
      have hi' : (i + 2) + 1 < (true :: false :: ds').length := by
        simp only [List.length_cons] at hi ⊢
        omega
      have h1 : (true :: false :: ds')[i + 2] = ds'[i] := rfl
      have h2 : (true :: false :: ds')[i + 2 + 1] = ds'[i + 1] := rfl
      rw [← h1, ← h2]
      exact h (i + 2) hi'

/-- Decidability of `PaperLib.Int.NoAdjTrue`. -/
instance instDecidablePredNoAdjTrue (ds : List Bool) : Decidable (NoAdjTrue ds) :=
  decidable_of_iff
    (∀ i : Fin ds.length,
      (hi : i.val + 1 < ds.length) → ¬ (ds[i.val] = true ∧ ds[i.val + 1] = true))
    (by
      rw [noAdjTrue_iff_forall]
      refine ⟨fun h i hi ↦ h ⟨i, by omega⟩ hi, fun h i hi ↦ h i.val hi⟩)

theorem NoAdjTrue.of_cons {b : Bool} {ds : List Bool} (h : NoAdjTrue (b :: ds)) : NoAdjTrue ds := by
  cases h with
  | single => exact NoAdjTrue.nil
  | cons_false h' => exact h'
  | cons_true_false h' =>
    cases h' with
    | nil => exact NoAdjTrue.single false
    | single b' => exact NoAdjTrue.cons_false (NoAdjTrue.single b')
    | cons_false h'' => exact NoAdjTrue.cons_false (NoAdjTrue.cons_false h'')
    | cons_true_false h'' => exact NoAdjTrue.cons_false (NoAdjTrue.cons_true_false h'')

private lemma noAdjTrue_false_cons {ds : List Bool} (h : NoAdjTrue ds) :
    NoAdjTrue (false :: ds) := by
  cases h with
  | nil => exact NoAdjTrue.single false
  | single b => exact NoAdjTrue.cons_false (NoAdjTrue.single b)
  | cons_false h' => exact NoAdjTrue.cons_false (NoAdjTrue.cons_false h')
  | cons_true_false h' => exact NoAdjTrue.cons_false (NoAdjTrue.cons_true_false h')

/-- Prepending `m` `false` digits preserves `PaperLib.Int.NoAdjTrue`. -/
theorem NoAdjTrue.replicate_false_append (m : ℕ) {ds : List Bool} (h : NoAdjTrue ds) :
    NoAdjTrue (List.replicate m false ++ ds) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    exact noAdjTrue_false_cons ih

theorem noAdjTrue_reverse_iff {ds : List Bool} : NoAdjTrue ds.reverse ↔ NoAdjTrue ds := by
  have hrev : ∀ {l : List Bool}, NoAdjTrue l → NoAdjTrue l.reverse := by
    intro l hl
    rw [noAdjTrue_iff_forall] at hl ⊢
    intro i hi
    have hidx1 : l.length - 1 - (i + 1) + 1 < l.length := by simp at hi; omega
    have hidx2 : l.length - 1 - (i + 1) + 1 = l.length - 1 - i := by simp at hi; omega
    have hbad := hl (l.length - 1 - (i + 1)) hidx1
    simp only [List.getElem_reverse]
    rintro ⟨h1, h2⟩
    have h1' : l[l.length - 1 - (i + 1) + 1] = true := by
      simpa only [hidx2] using h1
    exact hbad ⟨h2, h1'⟩
  exact ⟨fun h ↦ by simpa using hrev h, hrev⟩

/-- Canonical little-endian negaFibonacci digit representation: no two adjacent `true` entries and
no trailing `false` (`ds = []` or the most significant entry `ds.getLast` is `true`). -/
@[expose] def IsCanonicalNegaFib (ds : List Bool) : Prop :=
  NoAdjTrue ds ∧ (∀ h : ds ≠ [], ds.getLast h = true)

theorem isCanonicalNegaFib_def (ds : List Bool) :
    IsCanonicalNegaFib ds = (NoAdjTrue ds ∧ (∀ h : ds ≠ [], ds.getLast h = true)) :=
  rfl

/-- Decidability of `PaperLib.Int.IsCanonicalNegaFib`. -/
instance instDecidablePredIsCanonicalNegaFib (ds : List Bool) :
    Decidable (IsCanonicalNegaFib ds) :=
  decidable_of_iff (NoAdjTrue ds ∧ (∀ h : ds ≠ [], ds.getLast h = true)) Iff.rfl

@[simp]
theorem isCanonicalNegaFib_nil : IsCanonicalNegaFib [] :=
  ⟨NoAdjTrue.nil, fun h ↦ absurd rfl h⟩

@[simp]
theorem isCanonicalNegaFib_singleton_true : IsCanonicalNegaFib [true] :=
  ⟨NoAdjTrue.single true, fun _ ↦ rfl⟩

theorem not_isCanonicalNegaFib_singleton_false : ¬ IsCanonicalNegaFib [false] := by
  rintro ⟨_, h⟩
  have := h (by decide)
  simp at this

theorem isCanonicalNegaFib_cons_iff {b : Bool} {ds : List Bool} (hne : ds ≠ []) :
    IsCanonicalNegaFib (b :: ds) ↔ NoAdjTrue (b :: ds) ∧ IsCanonicalNegaFib ds := by
  refine ⟨fun ⟨hadj, hlast⟩ ↦ ⟨hadj, hadj.of_cons, fun _ ↦ ?_⟩,
    fun ⟨hadj, _, hlast⟩ ↦ ⟨hadj, fun _ ↦ ?_⟩⟩
  · simpa [List.getLast_cons hne] using hlast (List.cons_ne_nil b ds)
  · rw [List.getLast_cons hne]
    exact hlast hne

private def negaFibUpperAux : ℕ → ℕ → ℤ
  | _, 0 => 0
  | j, 1 => max 0 (negaFibTerm j)
  | j, L + 2 => max (negaFibUpperAux (j + 1) (L + 1)) (negaFibTerm j + negaFibUpperAux (j + 2) L)

private def negaFibLowerAux : ℕ → ℕ → ℤ
  | _, 0 => 0
  | j, 1 => min 0 (negaFibTerm j)
  | j, L + 2 => min (negaFibLowerAux (j + 1) (L + 1)) (negaFibTerm j + negaFibLowerAux (j + 2) L)

private lemma negaFibValAux_le_upper_and_lower_le (ds : List Bool) (h : NoAdjTrue ds) (j : ℕ) :
    negaFibLowerAux j ds.length ≤ negaFibValAux j ds ∧
      negaFibValAux j ds ≤ negaFibUpperAux j ds.length := by
  induction h generalizing j with
  | nil => simp [negaFibLowerAux, negaFibUpperAux]
  | single b =>
    cases b <;> simp [negaFibLowerAux, negaFibUpperAux]
  | @cons_false b ds' _ ih =>
    obtain ⟨hlo, hhi⟩ := ih (j + 1)
    rw [List.length_cons] at hlo hhi
    rw [List.length_cons, List.length_cons, negaFibValAux_false_cons]
    exact ⟨le_trans (min_le_left _ _) hlo, le_trans hhi (le_max_left _ _)⟩
  | @cons_true_false ds' _ ih =>
    obtain ⟨hlo, hhi⟩ := ih (j + 2)
    rw [List.length_cons, List.length_cons, negaFibValAux_true_cons, negaFibValAux_false_cons]
    exact ⟨le_trans (min_le_right _ _) (by linarith),
      le_trans (by linarith) (le_max_right _ _)⟩

private lemma negaFibUpperAux_eq (j L : ℕ) :
    (j % 2 = 0 →
      negaFibUpperAux j L =
        (Nat.fib (j + 2 * ((L + 1) / 2)) : ℤ) - (Nat.fib j : ℤ)) ∧
    (j % 2 = 1 →
      negaFibUpperAux j L =
        (Nat.fib (j + 1 + 2 * (L / 2)) : ℤ) - (Nat.fib (j + 1) : ℤ)) := by
  induction L using Nat.strong_induction_on generalizing j with
  | ind L ih =>
    match L with
    | 0 =>
      simp [negaFibUpperAux]
    | 1 =>
      constructor
      · intro hj
        have hfib : (Nat.fib (j + 2) : ℤ) = (Nat.fib j : ℤ) + (Nat.fib (j + 1) : ℤ) := by
          exact_mod_cast Nat.fib_add_two (n := j)
        have hpow : (-1 : ℤ) ^ j = 1 := by
          obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
          simp [pow_mul]
        have hterm : negaFibTerm j = (Nat.fib (j + 1) : ℤ) := by
          rw [negaFibTerm_def, hpow, one_mul]
        rw [show (1 + 1) / 2 = 1 by decide, mul_one]
        simp only [negaFibUpperAux, hterm]
        omega
      · intro hj
        have hpow : (-1 : ℤ) ^ j = -1 := by
          obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
          simp [pow_succ, pow_mul]
        have hterm : negaFibTerm j = -(Nat.fib (j + 1) : ℤ) := by
          rw [negaFibTerm_def, hpow]
          ring
        rw [show (1 : ℕ) / 2 = 0 by decide, mul_zero, add_zero]
        simp only [negaFibUpperAux, hterm]
        omega
    | k + 2 =>
      constructor
      · intro hj
        have hk1_odd : (j + 1) % 2 = 1 := by omega
        have hk2_even : (j + 2) % 2 = 0 := by omega
        have h1 := (ih (k + 1) (by omega) (j + 1)).2 hk1_odd
        have h2 := (ih k (by omega) (j + 2)).1 hk2_even
        have hpow : (-1 : ℤ) ^ j = 1 := by
          obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
          simp [pow_mul]
        have hterm : negaFibTerm j = (Nat.fib (j + 1) : ℤ) := by
          rw [negaFibTerm_def, hpow, one_mul]
        have hfib_j : (Nat.fib (j + 2) : ℤ) = (Nat.fib j : ℤ) + (Nat.fib (j + 1) : ℤ) := by
          exact_mod_cast Nat.fib_add_two (n := j)
        have hdiv : (k + 2 + 1) / 2 = (k + 1) / 2 + 1 := by omega
        have _ : (0 : ℤ) ≤ (Nat.fib (j + 1) : ℤ) := _root_.Int.natCast_nonneg _
        rw [negaFibUpperAux, h1, h2, hterm]
        rw [show j + 1 + 1 + 2 * ((k + 1) / 2) = j + 2 + 2 * ((k + 1) / 2) by omega,
          show j + 1 + 1 = j + 2 by omega, hdiv]
        rw [show j + 2 * ((k + 1) / 2 + 1) = j + 2 + 2 * ((k + 1) / 2) by omega]
        rw [max_eq_right (by linarith)]
        linarith
      · intro hj
        have hk1_even : (j + 1) % 2 = 0 := by omega
        have hk2_odd : (j + 2) % 2 = 1 := by omega
        have h1 := (ih (k + 1) (by omega) (j + 1)).1 hk1_even
        have h2 := (ih k (by omega) (j + 2)).2 hk2_odd
        have hpow : (-1 : ℤ) ^ j = -1 := by
          obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
          simp [pow_succ, pow_mul]
        have hterm : negaFibTerm j = -(Nat.fib (j + 1) : ℤ) := by
          rw [negaFibTerm_def, hpow]
          ring
        have _ : (Nat.fib (j + 3) : ℤ) = (Nat.fib (j + 1) : ℤ) + (Nat.fib (j + 2) : ℤ) := by
          exact_mod_cast Nat.fib_add_two (n := j + 1)
        have hdiv1 : (k + 1 + 1) / 2 = (k + 2) / 2 := by omega
        have hdiv3 : j + 1 + 2 * ((k + 2) / 2) = j + 3 + 2 * (k / 2) := by omega
        have _ : (Nat.fib (j + 2) : ℤ) ≤ (Nat.fib (j + 3) : ℤ) := by
          exact_mod_cast Nat.fib_mono (by omega)
        have _ : (Nat.fib (j + 3) : ℤ) ≤ (Nat.fib (j + 3 + 2 * (k / 2)) : ℤ) := by
          exact_mod_cast Nat.fib_mono (by omega)
        rw [negaFibUpperAux, h1, h2, hterm]
        rw [hdiv1, show j + 2 + 1 = j + 3 by omega, hdiv3]
        rw [max_eq_left (by linarith)]

private lemma negaFibLowerAux_eq (j L : ℕ) :
    (j % 2 = 0 →
      negaFibLowerAux j L =
        (Nat.fib (j + 1) : ℤ) - (Nat.fib (j + 1 + 2 * (L / 2)) : ℤ)) ∧
    (j % 2 = 1 →
      negaFibLowerAux j L =
        (Nat.fib j : ℤ) - (Nat.fib (j + 2 * ((L + 1) / 2)) : ℤ)) := by
  induction L using Nat.strong_induction_on generalizing j with
  | ind L ih =>
    match L with
    | 0 =>
      simp [negaFibLowerAux]
    | 1 =>
      constructor
      · intro hj
        have hpow : (-1 : ℤ) ^ j = 1 := by
          obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
          simp [pow_mul]
        have hterm : negaFibTerm j = (Nat.fib (j + 1) : ℤ) := by
          rw [negaFibTerm_def, hpow, one_mul]
        rw [show (1 : ℕ) / 2 = 0 by decide, mul_zero, add_zero]
        simp only [negaFibLowerAux, hterm]
        omega
      · intro hj
        have hfib : (Nat.fib (j + 2) : ℤ) = (Nat.fib j : ℤ) + (Nat.fib (j + 1) : ℤ) := by
          exact_mod_cast Nat.fib_add_two (n := j)
        have hpow : (-1 : ℤ) ^ j = -1 := by
          obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
          simp [pow_succ, pow_mul]
        have hterm : negaFibTerm j = -(Nat.fib (j + 1) : ℤ) := by
          rw [negaFibTerm_def, hpow]
          ring
        rw [show (1 + 1) / 2 = 1 by decide, mul_one]
        simp only [negaFibLowerAux, hterm]
        omega
    | k + 2 =>
      constructor
      · intro hj
        have hk1_odd : (j + 1) % 2 = 1 := by omega
        have hk2_even : (j + 2) % 2 = 0 := by omega
        have h1 := (ih (k + 1) (by omega) (j + 1)).2 hk1_odd
        have h2 := (ih k (by omega) (j + 2)).1 hk2_even
        have hpow : (-1 : ℤ) ^ j = 1 := by
          obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
          simp [pow_mul]
        have hterm : negaFibTerm j = (Nat.fib (j + 1) : ℤ) := by
          rw [negaFibTerm_def, hpow, one_mul]
        have _ : (Nat.fib (j + 3) : ℤ) = (Nat.fib (j + 1) : ℤ) + (Nat.fib (j + 2) : ℤ) := by
          exact_mod_cast Nat.fib_add_two (n := j + 1)
        have hdiv1 : (k + 1 + 1) / 2 = (k + 2) / 2 := by omega
        have hdiv3 : j + 1 + 2 * ((k + 2) / 2) = j + 3 + 2 * (k / 2) := by omega
        have _ : (Nat.fib (j + 2) : ℤ) ≤ (Nat.fib (j + 3) : ℤ) := by
          exact_mod_cast Nat.fib_mono (by omega)
        have _ : (Nat.fib (j + 3) : ℤ) ≤ (Nat.fib (j + 3 + 2 * (k / 2)) : ℤ) := by
          exact_mod_cast Nat.fib_mono (by omega)
        rw [negaFibLowerAux, h1, h2, hterm]
        rw [hdiv1, show j + 2 + 1 = j + 3 by omega, hdiv3]
        rw [min_eq_left (by linarith)]
      · intro hj
        have hk1_even : (j + 1) % 2 = 0 := by omega
        have hk2_odd : (j + 2) % 2 = 1 := by omega
        have h1 := (ih (k + 1) (by omega) (j + 1)).1 hk1_even
        have h2 := (ih k (by omega) (j + 2)).2 hk2_odd
        have hpow : (-1 : ℤ) ^ j = -1 := by
          obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
          simp [pow_succ, pow_mul]
        have hterm : negaFibTerm j = -(Nat.fib (j + 1) : ℤ) := by
          rw [negaFibTerm_def, hpow]
          ring
        have hfib_j : (Nat.fib (j + 2) : ℤ) = (Nat.fib j : ℤ) + (Nat.fib (j + 1) : ℤ) := by
          exact_mod_cast Nat.fib_add_two (n := j)
        have hdiv : (k + 2 + 1) / 2 = (k + 1) / 2 + 1 := by omega
        have _ : (0 : ℤ) ≤ (Nat.fib (j + 1) : ℤ) := _root_.Int.natCast_nonneg _
        rw [negaFibLowerAux, h1, h2, hterm]
        rw [show j + 1 + 1 + 2 * ((k + 1) / 2) = j + 2 + 2 * ((k + 1) / 2) by omega,
          show j + 1 + 1 = j + 2 by omega, hdiv]
        rw [show j + 2 * ((k + 1) / 2 + 1) = j + 2 + 2 * ((k + 1) / 2) by omega]
        rw [min_eq_right (by linarith)]
        linarith

/-- Tight upper bound for any Zeckendorf-valid negaFibonacci digit list `ds`:
`negaFibVal ds ≤ Nat.fib (2 * ((ds.length + 1) / 2))`. -/
theorem negaFibVal_le_fib {ds : List Bool} (h : NoAdjTrue ds) :
    negaFibVal ds ≤ (Nat.fib (2 * ((ds.length + 1) / 2)) : ℤ) := by
  have hhi := (negaFibValAux_le_upper_and_lower_le ds h 0).2
  have heq := (negaFibUpperAux_eq 0 ds.length).1 rfl
  rw [negaFibVal_def]
  simp only [Nat.fib_zero, Nat.cast_zero, sub_zero, zero_add] at heq
  omega

/-- Tight lower bound for any Zeckendorf-valid negaFibonacci digit list `ds`:
`1 - Nat.fib (1 + 2 * (ds.length / 2)) ≤ negaFibVal ds`. -/
theorem one_sub_fib_le_negaFibVal {ds : List Bool} (h : NoAdjTrue ds) :
    1 - (Nat.fib (1 + 2 * (ds.length / 2)) : ℤ) ≤ negaFibVal ds := by
  have hlo := (negaFibValAux_le_upper_and_lower_le ds h 0).1
  have heq := (negaFibLowerAux_eq 0 ds.length).1 rfl
  rw [negaFibVal_def]
  simp only [Nat.fib_one, Nat.cast_one, zero_add] at heq
  omega

/-- Tight interval of an odd-length canonical negaFibonacci list (`ds.length = 2 * k + 1`):
`Nat.fib (2 * k) + 1 ≤ negaFibVal ds ≤ Nat.fib (2 * k + 2)`. -/
theorem pos_interval_of_isCanonicalNegaFib_odd {ds : List Bool} {k : ℕ}
    (hcan : IsCanonicalNegaFib ds) (hlen : ds.length = 2 * k + 1) :
    (Nat.fib (2 * k) : ℤ) + 1 ≤ negaFibVal ds ∧ negaFibVal ds ≤ (Nat.fib (2 * k + 2) : ℤ) := by
  rcases hcan with ⟨hadj, hlast⟩
  have hne : ds ≠ [] := by intro h; simp [h] at hlen
  obtain ⟨ds', rfl⟩ : ∃ ds' : List Bool, ds = ds' ++ [true] := by
    refine ⟨ds.dropLast, ?_⟩
    have hdl := (List.dropLast_append_getLast hne).symm
    rw [hlast hne] at hdl
    exact hdl
  have hlen' : ds'.length = 2 * k := by simp at hlen; omega
  have htail_eq : ∃ ds'' : List Bool, ds' = ds'' ++ [false] ∨ k = 0 := by
    cases k with
    | zero => exact ⟨[], Or.inr rfl⟩
    | succ k' =>
      have hne' : ds' ≠ [] := by intro h; simp [h] at hlen'
      obtain ⟨u, b, rfl⟩ := List.eq_nil_or_concat ds' |>.resolve_left hne'
      rw [List.concat_eq_append] at hlen' hadj ⊢
      have hb : b = false := by
        by_contra hb_ne
        have hb_t : b = true := Bool.eq_true_of_not_eq_false hb_ne
        subst hb_t
        have hforall := noAdjTrue_iff_forall.mp hadj
        have hbad := hforall u.length (by simp)
        simp at hbad
      subst hb
      exact ⟨u, Or.inl rfl⟩
  have hval : negaFibVal (ds' ++ [true]) = negaFibVal ds' + (Nat.fib (2 * k + 1) : ℤ) := by
    rw [negaFibVal_append_true, hlen', negaFibTerm_two_mul]
  have hhi_all : negaFibVal (ds' ++ [true]) ≤ (Nat.fib (2 * k + 2) : ℤ) := by
    have h1 := negaFibVal_le_fib hadj
    rwa [hlen, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
      show 2 * (k + 1) = 2 * k + 2 by omega] at h1
  refine ⟨?_, hhi_all⟩
  rcases htail_eq with ⟨u, rfl | hk0⟩
  · have hlen_u : u.length = 2 * k - 1 := by simp at hlen'; omega
    have hadj_u : NoAdjTrue u := by
      have hrev := noAdjTrue_reverse_iff.mpr hadj
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append] at hrev
      exact noAdjTrue_reverse_iff.mp hrev.of_cons.of_cons
    have hlo_u := one_sub_fib_le_negaFibVal hadj_u
    rw [hlen_u, show (2 * k - 1) / 2 = k - 1 by omega] at hlo_u
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this
      simp at hlen'
    have hfib_sum : (Nat.fib (1 + 2 * (k - 1)) : ℤ) + (Nat.fib (2 * k) : ℤ) =
        (Nat.fib (2 * k + 1) : ℤ) := by
      have hk1 : 1 + 2 * (k - 1) = 2 * k - 1 := by omega
      have hk2 : 2 * k = (2 * k - 1) + 1 := by omega
      have hk3 : 2 * k + 1 = (2 * k - 1) + 2 := by omega
      rw [hk1, hk3]
      conv_lhs => rhs; rw [hk2]
      exact_mod_cast (Nat.fib_add_two (n := 2 * k - 1)).symm
    rw [hval, negaFibVal_append_false]
    linarith
  · subst hk0
    have : ds' = [] := List.length_eq_zero_iff.mp hlen'
    subst this
    simp [negaFibVal]

/-- Tight interval of an even-length canonical negaFibonacci list (`ds.length = 2 * k + 2`):
`1 - Nat.fib (2 * k + 3) ≤ negaFibVal ds ≤ -Nat.fib (2 * k + 1)`. -/
theorem neg_interval_of_isCanonicalNegaFib_even {ds : List Bool} {k : ℕ}
    (hcan : IsCanonicalNegaFib ds) (hlen : ds.length = 2 * k + 2) :
    1 - (Nat.fib (2 * k + 3) : ℤ) ≤ negaFibVal ds ∧
      negaFibVal ds ≤ -(Nat.fib (2 * k + 1) : ℤ) := by
  rcases hcan with ⟨hadj, hlast⟩
  have hne : ds ≠ [] := by intro h; simp [h] at hlen
  obtain ⟨ds', rfl⟩ : ∃ ds' : List Bool, ds = ds' ++ [true] := by
    refine ⟨ds.dropLast, ?_⟩
    have hdl := (List.dropLast_append_getLast hne).symm
    rw [hlast hne] at hdl
    exact hdl
  have hlen' : ds'.length = 2 * k + 1 := by simp at hlen; omega
  obtain ⟨u, b, hu⟩ := List.eq_nil_or_concat ds' |>.resolve_left (by intro h; simp [h] at hlen')
  rw [List.concat_eq_append] at hu
  subst hu
  have hb : b = false := by
    by_contra hb_ne
    have hb_t : b = true := Bool.eq_true_of_not_eq_false hb_ne
    subst hb_t
    have hforall := noAdjTrue_iff_forall.mp hadj
    have hbad := hforall u.length (by simp)
    simp at hbad
  subst hb
  have hlen_u : u.length = 2 * k := by simp at hlen'; omega
  have hadj_u : NoAdjTrue u := by
    have hrev := noAdjTrue_reverse_iff.mpr hadj
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append] at hrev
    exact noAdjTrue_reverse_iff.mp hrev.of_cons.of_cons
  have hlo_all : 1 - (Nat.fib (2 * k + 3) : ℤ) ≤ negaFibVal ((u ++ [false]) ++ [true]) := by
    have h1 := one_sub_fib_le_negaFibVal hadj
    rwa [hlen, show (2 * k + 2) / 2 = k + 1 by omega,
      show 1 + 2 * (k + 1) = 2 * k + 3 by omega] at h1
  refine ⟨hlo_all, ?_⟩
  have hhi_u := negaFibVal_le_fib hadj_u
  rw [hlen_u, show (2 * k + 1) / 2 = k by omega] at hhi_u
  have hval : negaFibVal ((u ++ [false]) ++ [true]) =
      negaFibVal u - (Nat.fib (2 * k + 2) : ℤ) := by
    rw [negaFibVal_append_true, hlen', negaFibVal_append_false, negaFibTerm_two_mul_add_one]
    ring
  have hfib_sum : (Nat.fib (2 * k) : ℤ) + (Nat.fib (2 * k + 1) : ℤ) =
      (Nat.fib (2 * k + 2) : ℤ) := by
    exact_mod_cast (Nat.fib_add_two (n := 2 * k)).symm
  rw [hval]
  linarith

end CanonicalBounds

/-! ### 3. Bunder's NegaFibonacci Representation: Existence and Uniqueness -/

section BunderAlgorithm

private lemma interval_partition_even_odd_pos (n : ℤ) (hn : 0 < n) :
    ∃ k : ℕ, (Nat.fib (2 * k) : ℤ) < n ∧ n ≤ (Nat.fib (2 * k + 2) : ℤ) := by
  have hex : ∃ k : ℕ, n ≤ (Nat.fib (2 * k + 2) : ℤ) := by
    have hle : n.toNat ≤ Nat.fib (2 * n.toNat + 2) := by
      have hk : ∀ m : ℕ, m ≤ Nat.fib (2 * m + 2) := by
        intro m
        induction m with
        | zero => decide
        | succ m ih =>
          have h1 : Nat.fib (2 * m + 2) < Nat.fib (2 * m + 4) := by
            have hfib : Nat.fib (2 * m + 4) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) := by
              rw [show 2 * m + 4 = 2 * m + 2 + 2 by omega]
              exact Nat.fib_add_two
            have hpos : 0 < Nat.fib (2 * m + 3) := Nat.fib_pos.mpr (by omega)
            omega
          rw [show 2 * (m + 1) + 2 = 2 * m + 4 by omega]
          omega
      exact hk n.toNat
    refine ⟨n.toNat, ?_⟩
    have hto : (n.toNat : ℤ) = n := _root_.Int.toNat_of_nonneg hn.le
    exact hto ▸ _root_.Int.ofNat_le.mpr hle
  classical
  cases hk : Nat.find hex with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · simpa using hn
    · have := Nat.find_spec hex
      rwa [hk] at this
  | succ k' =>
    refine ⟨k' + 1, ?_, ?_⟩
    · have hnot : ¬ n ≤ (Nat.fib (2 * k' + 2) : ℤ) := Nat.find_min hex (m := k') (by omega)
      rw [show 2 * (k' + 1) = 2 * k' + 2 by omega]
      exact lt_of_not_ge hnot
    · have := Nat.find_spec hex
      rwa [hk] at this

private lemma interval_partition_neg (n : ℤ) (hn : n < 0) :
    ∃ k : ℕ, 1 - (Nat.fib (2 * k + 3) : ℤ) ≤ n ∧ n ≤ -(Nat.fib (2 * k + 1) : ℤ) := by
  have hex : ∃ k : ℕ, 1 - (Nat.fib (2 * k + 3) : ℤ) ≤ n := by
    have hle : (-n).toNat < Nat.fib (2 * (-n).toNat + 3) := by
      have hk : ∀ m : ℕ, m + 1 ≤ Nat.fib (2 * m + 3) := by
        intro m
        induction m with
        | zero => decide
        | succ m ih =>
          have h1 : Nat.fib (2 * m + 3) + 1 ≤ Nat.fib (2 * m + 5) := by
            have hpos : 0 < Nat.fib (2 * m + 4) := Nat.fib_pos.mpr (by omega)
            have hfib : Nat.fib (2 * m + 5) = Nat.fib (2 * m + 3) + Nat.fib (2 * m + 4) :=
              Nat.fib_add_two (n := 2 * m + 3)
            omega
          rw [show 2 * (m + 1) + 3 = 2 * m + 5 by omega]
          omega
      exact hk (-n).toNat
    refine ⟨(-n).toNat, ?_⟩
    have hto : ((-n).toNat : ℤ) = -n := _root_.Int.toNat_of_nonneg (by omega)
    omega
  classical
  cases hk : Nat.find hex with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · have := Nat.find_spec hex
      rwa [hk] at this
    · simpa using (by omega : n ≤ -1)
  | succ k' =>
    refine ⟨k' + 1, ?_, ?_⟩
    · have := Nat.find_spec hex
      rwa [hk] at this
    · have hnot : ¬ 1 - (Nat.fib (2 * k' + 3) : ℤ) ≤ n := Nat.find_min hex (m := k') (by omega)
      rw [show 2 * (k' + 1) + 1 = 2 * k' + 3 by omega]
      omega

private lemma negaFibDigitsAux_measure_pos (n : ℤ) (_hn : 0 < n) {k : ℕ}
    (hlo : (Nat.fib (2 * k) : ℤ) < n) (hhi : n ≤ (Nat.fib (2 * k + 2) : ℤ)) :
    (n - (Nat.fib (2 * k + 1) : ℤ)).natAbs < n.natAbs := by
  cases k with
  | zero =>
    simp only [mul_zero, Nat.fib_zero, Nat.cast_zero, zero_add, Nat.fib_two, Nat.cast_one,
      Nat.fib_one] at hlo hhi ⊢
    omega
  | succ k' =>
    have hk_fib : (Nat.fib (2 * (k' + 1) + 2) : ℤ) =
        (Nat.fib (2 * k' + 2) : ℤ) + (Nat.fib (2 * k' + 3) : ℤ) := by
      exact_mod_cast (by
        rw [show 2 * (k' + 1) + 2 = 2 * k' + 2 + 2 by omega]
        exact Nat.fib_add_two :
          Nat.fib (2 * (k' + 1) + 2) = Nat.fib (2 * k' + 2) + Nat.fib (2 * k' + 3))
    have hk_fib1 : (Nat.fib (2 * (k' + 1) + 1) : ℤ) =
        (Nat.fib (2 * k' + 1) : ℤ) + (Nat.fib (2 * k' + 2) : ℤ) := by
      exact_mod_cast (by
        rw [show 2 * (k' + 1) + 1 = 2 * k' + 1 + 2 by omega]
        exact Nat.fib_add_two :
          Nat.fib (2 * (k' + 1) + 1) = Nat.fib (2 * k' + 1) + Nat.fib (2 * k' + 2))
    have hpos : (0 : ℤ) < (Nat.fib (2 * k' + 2) : ℤ) :=
      Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
    have hle1 : (Nat.fib (2 * k' + 1) : ℤ) ≤ (Nat.fib (2 * k' + 2) : ℤ) := by
      exact_mod_cast Nat.fib_mono (by omega)
    rw [show 2 * (k' + 1) = 2 * k' + 2 by omega] at hlo
    rw [show 2 * (k' + 1) + 1 = 2 * k' + 3 by omega] at hk_fib1 ⊢
    rw [hk_fib] at hhi
    omega

private lemma negaFibDigitsAux_measure_neg (n : ℤ) (_hn : n < 0) {k : ℕ}
    (hlo : 1 - (Nat.fib (2 * k + 3) : ℤ) ≤ n) (hhi : n ≤ -(Nat.fib (2 * k + 1) : ℤ)) :
    (n + (Nat.fib (2 * k + 2) : ℤ)).natAbs < n.natAbs := by
  cases k with
  | zero =>
    have h1 : Nat.fib 1 = 1 := rfl
    have h2 : Nat.fib 2 = 1 := rfl
    have h3 : Nat.fib 3 = 2 := rfl
    simp only [mul_zero, zero_add, h1, h2, h3] at hlo hhi ⊢
    omega
  | succ k' =>
    have hk_fib2 : (Nat.fib (2 * (k' + 1) + 2) : ℤ) =
        (Nat.fib (2 * k' + 2) : ℤ) + (Nat.fib (2 * k' + 3) : ℤ) := by
      exact_mod_cast (by
        rw [show 2 * (k' + 1) + 2 = 2 * k' + 2 + 2 by omega]
        exact Nat.fib_add_two :
          Nat.fib (2 * (k' + 1) + 2) = Nat.fib (2 * k' + 2) + Nat.fib (2 * k' + 3))
    have hk_fib1 : (Nat.fib (2 * (k' + 1) + 1) : ℤ) =
        (Nat.fib (2 * k' + 1) : ℤ) + (Nat.fib (2 * k' + 2) : ℤ) := by
      exact_mod_cast (by
        rw [show 2 * (k' + 1) + 1 = 2 * k' + 1 + 2 by omega]
        exact Nat.fib_add_two :
          Nat.fib (2 * (k' + 1) + 1) = Nat.fib (2 * k' + 1) + Nat.fib (2 * k' + 2))
    have hk_fib3 : (Nat.fib (2 * (k' + 1) + 3) : ℤ) =
        (Nat.fib (2 * k' + 3) : ℤ) + (Nat.fib (2 * (k' + 1) + 2) : ℤ) := by
      exact_mod_cast (by
        rw [show 2 * (k' + 1) + 3 = 2 * k' + 3 + 2 by omega,
          show 2 * (k' + 1) + 2 = 2 * k' + 3 + 1 by omega]
        exact Nat.fib_add_two :
          Nat.fib (2 * (k' + 1) + 3) = Nat.fib (2 * k' + 3) + Nat.fib (2 * (k' + 1) + 2))
    have hpos1 : (0 : ℤ) < (Nat.fib (2 * k' + 1) : ℤ) :=
      Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
    have hpos2 : (0 : ℤ) < (Nat.fib (2 * k' + 2) : ℤ) :=
      Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
    rw [show 2 * (k' + 1) + 1 = 2 * k' + 3 by omega] at hhi hk_fib1
    omega

private lemma isCanonicalNegaFib_pad_false_true {u : List Bool} (hu : NoAdjTrue u) (m : ℕ) :
    IsCanonicalNegaFib (u ++ List.replicate m false ++ [false, true]) := by
  refine ⟨noAdjTrue_reverse_iff.mp ?_, fun _ ↦ by simp⟩
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.reverse_replicate]
  refine NoAdjTrue.cons_true_false ?_
  induction m with
  | zero => simpa using noAdjTrue_reverse_iff.mpr hu
  | succ p ihp =>
    rw [List.replicate_succ, List.cons_append]
    cases p with
    | zero =>
      cases hrev : u.reverse with
      | nil => exact NoAdjTrue.single false
      | cons b t =>
        refine NoAdjTrue.cons_false ?_
        rwa [← hrev]
    | succ p' => exact NoAdjTrue.cons_false ihp

/-- Existence of a canonical little-endian negaFibonacci representation for every integer `n`. -/
theorem exists_isCanonicalNegaFib_val (n : ℤ) :
    ∃ ds : List Bool, IsCanonicalNegaFib ds ∧ negaFibVal ds = n := by
  suffices h : ∀ (m : ℕ) (n : ℤ), n.natAbs ≤ m →
      ∃ ds : List Bool, IsCanonicalNegaFib ds ∧ negaFibVal ds = n from
    h n.natAbs n le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro n hm
    rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨[], isCanonicalNegaFib_nil, negaFibVal_nil⟩
    · rcases lt_trichotomy n 0 with hn_neg | h_abs | hn_pos
      · obtain ⟨k, hlo, hhi⟩ := interval_partition_neg n hn_neg
        set r : ℤ := n + (Nat.fib (2 * k + 2) : ℤ)
        have hr_lt : r.natAbs < n.natAbs := negaFibDigitsAux_measure_neg n hn_neg hlo hhi
        obtain ⟨u, hu_can, hu_val⟩ := ih r.natAbs (by omega) r le_rfl
        have hr_lo : 1 - (Nat.fib (2 * k + 1) : ℤ) ≤ r := by
          have hfib : (Nat.fib (2 * k + 3) : ℤ) =
              (Nat.fib (2 * k + 1) : ℤ) + (Nat.fib (2 * k + 2) : ℤ) := by
            exact_mod_cast Nat.fib_add_two (n := 2 * k + 1)
          omega
        have hr_hi : r ≤ (Nat.fib (2 * k) : ℤ) := by
          have hfib : (Nat.fib (2 * k + 2) : ℤ) =
              (Nat.fib (2 * k) : ℤ) + (Nat.fib (2 * k + 1) : ℤ) := by
            exact_mod_cast Nat.fib_add_two (n := 2 * k)
          omega
        have hu_len_lt : u.length ≤ 2 * k := by
          by_contra! hlen
          rcases Nat.even_or_odd' u.length with ⟨m', hm' | hm'⟩
          · rcases m' with _ | m'
            · omega
            · have hlo_u :=
                (neg_interval_of_isCanonicalNegaFib_even (k := m') hu_can (by omega)).2
              have hmono : Nat.fib (2 * k + 1) ≤ Nat.fib (2 * m' + 1) := Nat.fib_mono (by omega)
              rw [hu_val] at hlo_u
              omega
          · have hlo_u := (pos_interval_of_isCanonicalNegaFib_odd hu_can hm').1
            have hmono : Nat.fib (2 * k) ≤ Nat.fib (2 * m') := Nat.fib_mono (by omega)
            rw [hu_val] at hlo_u
            omega
        let ds := u ++ List.replicate (2 * k - u.length) false ++ [false, true]
        have hlen_ds : (u ++ List.replicate (2 * k - u.length) false).length = 2 * k := by
          simp; omega
        refine ⟨ds, isCanonicalNegaFib_pad_false_true hu_can.1 _, ?_⟩
        dsimp only [ds]
        rw [negaFibVal_append, hlen_ds]
        simp [hu_val, r]
      · exact (hn0 h_abs).elim
      · obtain ⟨k, hlo, hhi⟩ := interval_partition_even_odd_pos n hn_pos
        cases k with
        | zero =>
          have h0 : Nat.fib 0 = 0 := rfl
          have h2 : Nat.fib 2 = 1 := rfl
          simp only [mul_zero, zero_add, h0, h2, Nat.cast_zero, Nat.cast_one] at hlo hhi
          obtain rfl : n = 1 := by omega
          exact ⟨[true], isCanonicalNegaFib_singleton_true, rfl⟩
        | succ k' =>
          rw [show 2 * (k' + 1) = 2 * k' + 2 by omega] at hlo
          rw [show 2 * (k' + 1) + 2 = 2 * k' + 4 by omega] at hhi
          set r : ℤ := n - (Nat.fib (2 * k' + 3) : ℤ)
          have hr_lt : r.natAbs < n.natAbs := by
            have h := negaFibDigitsAux_measure_pos n hn_pos (k := k' + 1)
              (by simpa [show 2 * (k' + 1) = 2 * k' + 2 by omega] using hlo)
              (by simpa [show 2 * (k' + 1) + 2 = 2 * k' + 4 by omega] using hhi)
            simpa [show 2 * (k' + 1) + 1 = 2 * k' + 3 by omega] using h
          obtain ⟨u, hu_can, hu_val⟩ := ih r.natAbs (by omega) r le_rfl
          have hr_lo : 1 - (Nat.fib (2 * k' + 1) : ℤ) ≤ r := by
            have hfib : (Nat.fib (2 * k' + 3) : ℤ) =
                (Nat.fib (2 * k' + 1) : ℤ) + (Nat.fib (2 * k' + 2) : ℤ) := by
              exact_mod_cast Nat.fib_add_two (n := 2 * k' + 1)
            omega
          have hr_hi : r ≤ (Nat.fib (2 * k' + 2) : ℤ) := by
            have hfib : (Nat.fib (2 * k' + 4) : ℤ) =
                (Nat.fib (2 * k' + 2) : ℤ) + (Nat.fib (2 * k' + 3) : ℤ) := by
              exact_mod_cast Nat.fib_add_two (n := 2 * k' + 2)
            omega
          have hu_len_lt : u.length ≤ 2 * k' + 1 := by
            by_contra! hlen
            rcases Nat.even_or_odd' u.length with ⟨m', hm' | hm'⟩
            · rcases m' with _ | m'
              · omega
              · have hhi_u :=
                  (neg_interval_of_isCanonicalNegaFib_even (k := m') hu_can (by omega)).2
                have hmono : Nat.fib (2 * k' + 1) ≤ Nat.fib (2 * m' + 1) :=
                  Nat.fib_mono (by omega)
                rw [hu_val] at hhi_u
                omega
            · have hlo_u := (pos_interval_of_isCanonicalNegaFib_odd hu_can hm').1
              have hmono : Nat.fib (2 * k' + 2) ≤ Nat.fib (2 * m') := Nat.fib_mono (by omega)
              rw [hu_val] at hlo_u
              omega
          let ds := u ++ List.replicate (2 * k' + 1 - u.length) false ++ [false, true]
          have hlen_ds : (u ++ List.replicate (2 * k' + 1 - u.length) false).length = 2 * k' + 1 :=
            by simp; omega
          refine ⟨ds, isCanonicalNegaFib_pad_false_true hu_can.1 _, ?_⟩
          dsimp only [ds]
          rw [negaFibVal_append, hlen_ds]
          simp only [negaFibValAux_false_cons, negaFibValAux_true_cons, negaFibValAux_nil,
            add_zero, show (2 * k' + 1 + 1) = 2 * (k' + 1) by omega, negaFibTerm_two_mul]
          rw [negaFibVal_append_replicate_false, hu_val,
            show 2 * (k' + 1) + 1 = 2 * k' + 3 by omega]
          dsimp only [r]
          ring

private lemma negaFibVal_ne_zero_of_isCanonicalNegaFib {w : List Bool}
    (hw : IsCanonicalNegaFib w) (hne : w ≠ []) : negaFibVal w ≠ 0 := by
  intro hval
  have hw_len : 1 ≤ w.length := List.length_pos_of_ne_nil hne
  rcases Nat.even_or_odd' w.length with ⟨k, hk | hk⟩
  · rcases k with _ | k
    · omega
    · have hhi := (neg_interval_of_isCanonicalNegaFib_even (k := k) hw (by omega)).2
      have hpos : (Nat.fib (2 * k + 1) : ℤ) ≥ 1 := by
        exact_mod_cast Nat.fib_pos.mpr (by omega)
      omega
  · have hlo := (pos_interval_of_isCanonicalNegaFib_odd hw hk).1
    linarith [_root_.Int.natCast_nonneg (Nat.fib (2 * k))]

private lemma strip_trailing_false_of_noAdjTrue :
    ∀ l : List Bool, NoAdjTrue l →
      (∀ d ∈ l, d = false) ∨
        ∃ (m : ℕ) (w₀ : List Bool),
          l = w₀ ++ List.replicate m false ∧ IsCanonicalNegaFib w₀ := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _; exact Or.inl fun _ h ↦ by cases h
  | append_singleton w b ih =>
    intro hwb
    cases b with
    | true =>
      refine Or.inr ⟨0, w ++ [true], by simp, ⟨hwb, fun _ ↦ by simp⟩⟩
    | false =>
      have hw : NoAdjTrue w := by
        have hrev := noAdjTrue_reverse_iff.mpr hwb
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append] at hrev
        exact noAdjTrue_reverse_iff.mp hrev.of_cons
      rcases ih hw with hall | ⟨m, w₀, hw_eq, hcan⟩
      · refine Or.inl fun d hd ↦ ?_
        simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact hall d hd
        · rfl
      · refine Or.inr ⟨m + 1, w₀, ?_, hcan⟩
        rw [hw_eq, List.append_assoc, List.replicate_succ']

private lemma strip_trailing_false_of_append_true {w : List Bool}
    (hw : IsCanonicalNegaFib (w ++ [true])) :
    ∃ (m : ℕ) (w₀ : List Bool),
      w = w₀ ++ List.replicate m false ∧ IsCanonicalNegaFib w₀ := by
  have hcan_w : NoAdjTrue w := by
    have hrev := noAdjTrue_reverse_iff.mpr hw.1
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append] at hrev
    exact noAdjTrue_reverse_iff.mp hrev.of_cons
  rcases strip_trailing_false_of_noAdjTrue w hcan_w with hall | hex
  · refine ⟨w.length, [], ?_, isCanonicalNegaFib_nil⟩
    rw [List.nil_append]
    exact List.eq_replicate_iff.mpr ⟨rfl, hall⟩
  · exact hex

/-- Uniqueness of canonical little-endian negaFibonacci representations: any two canonical
digit lists evaluating to the same integer are identical. -/
theorem eq_of_isCanonicalNegaFib_of_val_eq {ds₁ ds₂ : List Bool}
    (h1 : IsCanonicalNegaFib ds₁) (h2 : IsCanonicalNegaFib ds₂)
    (hval : negaFibVal ds₁ = negaFibVal ds₂) : ds₁ = ds₂ := by
  have hmain : ∀ m : ℕ, ∀ u v : List Bool, u.length + v.length ≤ m →
      IsCanonicalNegaFib u → IsCanonicalNegaFib v → negaFibVal u = negaFibVal v → u = v := by
    intro m
    induction m with
    | zero =>
      intro u v hlen _ _ _
      have hu : u = [] := List.length_eq_zero_iff.mp (by omega)
      have hv : v = [] := List.length_eq_zero_iff.mp (by omega)
      subst hu; subst hv; rfl
    | succ m ih =>
      intro u v hlen hu hv huv
      by_cases hu_nil : u = []
      · subst hu_nil
        by_contra hv_ne
        exact negaFibVal_ne_zero_of_isCanonicalNegaFib hv (Ne.symm hv_ne) huv.symm
      · by_cases hv_nil : v = []
        · subst hv_nil
          exact absurd huv (negaFibVal_ne_zero_of_isCanonicalNegaFib hu hu_nil)
        · have hlen_eq : u.length = v.length := by
            by_contra hne_len
            have hlt_or : u.length < v.length ∨ v.length < u.length := lt_or_gt_of_ne hne_len
            have hdisj : ∀ a b : List Bool, IsCanonicalNegaFib a → IsCanonicalNegaFib b →
                a ≠ [] → a.length < b.length → negaFibVal a ≠ negaFibVal b := by
              intro a b ha hb ha_ne hab hveq
              rcases Nat.even_or_odd' a.length with ⟨k₁, hk₁ | hk₁⟩
              · rcases k₁ with _ | k₁
                · exact ha_ne (List.length_eq_zero_iff.mp hk₁)
                · have ha_int := neg_interval_of_isCanonicalNegaFib_even (k := k₁) ha (by omega)
                  rcases Nat.even_or_odd' b.length with ⟨k₂, hk₂ | hk₂⟩
                  · rcases k₂ with _ | k₂
                    · omega
                    · have hb_int :=
                        neg_interval_of_isCanonicalNegaFib_even (k := k₂) hb (by omega)
                      have hmono : Nat.fib (2 * k₁ + 3) ≤ Nat.fib (2 * k₂ + 1) :=
                        Nat.fib_mono (by omega)
                      omega
                  · have hb_int := pos_interval_of_isCanonicalNegaFib_odd hb hk₂
                    have _ : (Nat.fib (2 * k₁ + 1) : ℤ) ≥ 1 := by
                      exact_mod_cast Nat.fib_pos.mpr (by omega)
                    linarith [_root_.Int.natCast_nonneg (Nat.fib (2 * k₂))]
              · have ha_int := pos_interval_of_isCanonicalNegaFib_odd ha hk₁
                rcases Nat.even_or_odd' b.length with ⟨k₂, hk₂ | hk₂⟩
                · rcases k₂ with _ | k₂
                  · omega
                  · have hb_int := neg_interval_of_isCanonicalNegaFib_even (k := k₂) hb (by omega)
                    have _ : (Nat.fib (2 * k₂ + 1) : ℤ) ≥ 1 := by
                      exact_mod_cast Nat.fib_pos.mpr (by omega)
                    linarith [_root_.Int.natCast_nonneg (Nat.fib (2 * k₁))]
                · have hb_int := pos_interval_of_isCanonicalNegaFib_odd hb hk₂
                  have hmono : Nat.fib (2 * k₁ + 2) ≤ Nat.fib (2 * k₂) :=
                    Nat.fib_mono (by omega)
                  omega
            rcases hlt_or with hlt | hlt
            · exact hdisj u v hu hv hu_nil hlt huv
            · exact hdisj v u hv hu hv_nil hlt huv.symm
          obtain ⟨u', rfl⟩ : ∃ u', u = u' ++ [true] := ⟨u.dropLast, by
            have hdl := (List.dropLast_append_getLast hu_nil).symm
            rw [hu.2 hu_nil] at hdl
            exact hdl⟩
          obtain ⟨v', rfl⟩ : ∃ v', v = v' ++ [true] := ⟨v.dropLast, by
            have hdl := (List.dropLast_append_getLast hv_nil).symm
            rw [hv.2 hv_nil] at hdl
            exact hdl⟩
          have hu'v'_len : u'.length = v'.length := by simp at hlen_eq; omega
          have hval' : negaFibVal u' = negaFibVal v' := by
            rw [negaFibVal_append_true, negaFibVal_append_true, hu'v'_len] at huv
            omega
          obtain ⟨m₁, u₀, hu'_eq, hu₀_can⟩ := strip_trailing_false_of_append_true hu
          obtain ⟨m₂, v₀, hv'_eq, hv₀_can⟩ := strip_trailing_false_of_append_true hv
          have hu₀_val : negaFibVal u₀ = negaFibVal u' := by
            rw [hu'_eq, negaFibVal_append_replicate_false]
          have hv₀_val : negaFibVal v₀ = negaFibVal v' := by
            rw [hv'_eq, negaFibVal_append_replicate_false]
          have hu₀v₀_len : u₀.length + v₀.length ≤ m := by
            have hu_len : u₀.length ≤ u'.length := by
              rw [hu'_eq, List.length_append, List.length_replicate]; omega
            have hv_len : v₀.length ≤ v'.length := by
              rw [hv'_eq, List.length_append, List.length_replicate]; omega
            simp only [List.length_append, List.length_singleton] at hlen
            omega
          have hu₀_eq_v₀ : u₀ = v₀ :=
            ih u₀ v₀ hu₀v₀_len hu₀_can hv₀_can (hu₀_val.trans (hval'.trans hv₀_val.symm))
          subst hu₀_eq_v₀
          have hm12 : m₁ = m₂ := by
            have h1 := congrArg List.length hu'_eq
            have h2 := congrArg List.length hv'_eq
            simp only [List.length_append, List.length_replicate] at h1 h2
            omega
          subst hm12
          rw [hu'_eq, hv'_eq]
  exact hmain (ds₁.length + ds₂.length) ds₁ ds₂ le_rfl h1 h2 hval

/-- Canonical little-endian negaFibonacci digit list `Int.negaFibDigits n : List Bool` of
`n : ℤ`. -/
@[expose] noncomputable def negaFibDigits (n : ℤ) : List Bool :=
  Classical.choose (exists_isCanonicalNegaFib_val n)

theorem negaFibDigits_def (n : ℤ) :
    negaFibDigits n = Classical.choose (exists_isCanonicalNegaFib_val n) :=
  rfl

/-- Canonical validity of `Int.negaFibDigits n`. -/
theorem isCanonicalNegaFib_negaFibDigits (n : ℤ) : IsCanonicalNegaFib (negaFibDigits n) :=
  (Classical.choose_spec (exists_isCanonicalNegaFib_val n)).1

/-- Evaluation of `Int.negaFibDigits n` recovers `n`. -/
@[simp, grind =]
theorem negaFibVal_negaFibDigits (n : ℤ) : negaFibVal (negaFibDigits n) = n :=
  (Classical.choose_spec (exists_isCanonicalNegaFib_val n)).2

/-- Uniqueness of canonical little-endian negaFibonacci representations (`Bunder's theorem`). -/
theorem eq_negaFibDigits_of_isCanonicalNegaFib {ds : List Bool} {n : ℤ}
    (hcan : IsCanonicalNegaFib ds) (hval : negaFibVal ds = n) :
    ds = negaFibDigits n :=
  eq_of_isCanonicalNegaFib_of_val_eq hcan (isCanonicalNegaFib_negaFibDigits n)
    (hval.trans (negaFibVal_negaFibDigits n).symm)

@[simp]
theorem negaFibDigits_zero : negaFibDigits 0 = [] :=
  (eq_negaFibDigits_of_isCanonicalNegaFib isCanonicalNegaFib_nil negaFibVal_nil).symm

@[simp]
theorem negaFibDigits_eq_nil_iff {n : ℤ} : negaFibDigits n = [] ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ negaFibDigits_zero⟩
  have := negaFibVal_negaFibDigits n
  rw [h, negaFibVal_nil] at this
  exact this.symm

@[simp]
theorem negaFibDigits_one : negaFibDigits 1 = [true] :=
  (eq_negaFibDigits_of_isCanonicalNegaFib isCanonicalNegaFib_singleton_true rfl).symm

@[simp]
theorem negaFibDigits_neg_one : negaFibDigits (-1) = [false, true] :=
  (eq_negaFibDigits_of_isCanonicalNegaFib
    ⟨NoAdjTrue.cons_false (NoAdjTrue.single true), fun _ ↦ rfl⟩
    (by simp [negaFibVal])).symm

/-- Canonical most-significant-digit-first negaFibonacci word `(n)_{-F} : List Bool`. -/
@[expose] noncomputable def negaFibWord (n : ℤ) : List Bool :=
  (negaFibDigits n).reverse

theorem negaFibWord_def (n : ℤ) : negaFibWord n = (negaFibDigits n).reverse :=
  rfl

@[simp, grind =]
theorem negaFibWord_zero : negaFibWord 0 = [] := by
  simp [negaFibWord_def]

@[simp]
theorem negaFibWord_eq_nil_iff {n : ℤ} : negaFibWord n = [] ↔ n = 0 := by
  simp [negaFibWord_def]

@[simp, grind =]
theorem negaFibWordVal_negaFibWord (n : ℤ) : negaFibWordVal (negaFibWord n) = n := by
  simp [negaFibWord_def, negaFibWordVal_def]

theorem noAdjTrue_negaFibWord (n : ℤ) : NoAdjTrue (negaFibWord n) :=
  noAdjTrue_reverse_iff.mpr (isCanonicalNegaFib_negaFibDigits n).1

theorem headOption_negaFibWord_ne_some_false {n : ℤ} (hn : n ≠ 0) :
    (negaFibWord n).head? ≠ some false := by
  rw [negaFibWord_def, List.head?_reverse,
    List.getLast?_eq_some_getLast ((negaFibDigits_eq_nil_iff).not.mpr hn),
    (isCanonicalNegaFib_negaFibDigits n).2 ((negaFibDigits_eq_nil_iff).not.mpr hn)]
  decide

/-- Every MSD word `w : List Bool` without adjacent `true` entries evaluating to `n` in
negaFibonacci is obtained from `Int.negaFibWord n` by prepending leading `false` digits. -/
theorem exists_replicate_false_append_negaFibWord {w : List Bool} {n : ℤ}
    (hadj : NoAdjTrue w) (hval : negaFibWordVal w = n) :
    ∃ m : ℕ, w = List.replicate m false ++ negaFibWord n := by
  have strip : ∀ l : List Bool, NoAdjTrue l →
      (∀ d ∈ l, d = false) ∨ ∃ (m : ℕ) (w' : List Bool),
        l = List.replicate m false ++ w' ∧ IsCanonicalNegaFib w'.reverse := by
    intro l
    induction l with
    | nil => intro _; exact Or.inl fun _ h ↦ by cases h
    | cons b l ih =>
      intro hbl
      cases b with
      | false =>
        rcases ih hbl.of_cons with hall | ⟨m, w', hw', hcan⟩
        · left
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hxl
          · rfl
          · exact hall x hxl
        · right
          exact ⟨m + 1, w', by rw [hw', List.replicate_succ, List.cons_append], hcan⟩
      | true =>
        right
        refine ⟨0, true :: l, rfl, ⟨noAdjTrue_reverse_iff.mpr hbl, fun hne ↦ ?_⟩⟩
        simp
  rcases strip w hadj with hall | ⟨m, w', hw', hcan⟩
  · have hn0 : n = 0 := by
      rw [← hval]
      have hw_rep : w = List.replicate w.length false := List.eq_replicate_iff.mpr ⟨rfl, hall⟩
      rw [hw_rep]
      simp [negaFibWordVal_def]
    subst hn0
    refine ⟨w.length, ?_⟩
    rw [negaFibWord_zero, List.append_nil]
    exact List.eq_replicate_iff.mpr ⟨rfl, hall⟩
  · refine ⟨m, ?_⟩
    rw [hw']
    congr 1
    have hval' : negaFibVal w'.reverse = n := by
      rw [← negaFibWordVal_def, ← negaFibWordVal_replicate_false_append m w', ← hw', hval]
    have heq := eq_negaFibDigits_of_isCanonicalNegaFib hcan hval'
    simpa [negaFibWord_def] using congrArg List.reverse heq

/-- Full `↔` characterization of MSD Zeckendorf-valid negaFibonacci words evaluating to `n`:
a word `w : List Bool` satisfies `NoAdjTrue w ∧ negaFibWordVal w = n` if and only if
`w = List.replicate m false ++ negaFibWord n` for some `m : ℕ`. -/
theorem noAdjTrue_and_negaFibWordVal_eq_iff {w : List Bool} {n : ℤ} :
    (NoAdjTrue w ∧ negaFibWordVal w = n) ↔
      ∃ m : ℕ, w = List.replicate m false ++ negaFibWord n := by
  refine ⟨fun ⟨hadj, hval⟩ ↦ exists_replicate_false_append_negaFibWord hadj hval, ?_⟩
  rintro ⟨m, rfl⟩
  exact ⟨(noAdjTrue_negaFibWord n).replicate_false_append m,
    by rw [negaFibWordVal_replicate_false_append, negaFibWordVal_negaFibWord]⟩

end BunderAlgorithm

/-! ### 4. Least Significant Bit, Fibonacci Patterns, and Golden-Ratio Floor -/

section LSBAndFibonacci

/-- The least significant bit `h_n = (Int.negaFibDigits n).headD false` of the canonical
negaFibonacci representation of `n : ℤ`. -/
@[expose] noncomputable def negaFibLSB (n : ℤ) : Bool := (negaFibDigits n).headD false

theorem negaFibLSB_def (n : ℤ) : negaFibLSB n = (negaFibDigits n).headD false := rfl

@[simp] theorem negaFibLSB_zero : negaFibLSB 0 = false := by simp [negaFibLSB_def]

@[simp] theorem negaFibLSB_one : negaFibLSB 1 = true := by simp [negaFibLSB_def]

@[simp] theorem negaFibLSB_neg_one : negaFibLSB (-1) = false := by simp [negaFibLSB_def]

/-- Characterization of `Int.negaFibLSB n = true` via the least significant digit of
`Int.negaFibDigits n`. -/
theorem negaFibLSB_eq_true_iff (n : ℤ) :
    negaFibLSB n = true ↔ ∃ u : List Bool, negaFibDigits n = true :: u := by
  rw [negaFibLSB_def]
  cases h : negaFibDigits n with
  | nil => simp
  | cons b u => cases b <;> simp

/-- If `negaFibLSB n = true`, then `negaFibLSB (n - 1) = false`. -/
theorem negaFibLSB_sub_one_of_true {n : ℤ} (hn : negaFibLSB n = true) :
    negaFibLSB (n - 1) = false := by
  obtain ⟨u, hu⟩ := (negaFibLSB_eq_true_iff n).mp hn
  cases u with
  | nil =>
    have hval := negaFibVal_negaFibDigits n
    rw [hu, negaFibVal_def, negaFibValAux_true_cons, negaFibValAux_nil, negaFibTerm_zero] at hval
    have hn1 : n - 1 = 0 := by omega
    simp [hn1]
  | cons b u' =>
    have hcan := isCanonicalNegaFib_negaFibDigits n
    rw [hu] at hcan
    have hb : b = false := by
      cases b with
      | false => rfl
      | true =>
        exfalso
        exact (noAdjTrue_iff_forall.mp hcan.1) 0 (by simp) ⟨rfl, rfl⟩
    subst hb
    have hcan' : IsCanonicalNegaFib (false :: false :: u') := by
      refine ⟨NoAdjTrue.cons_false (hcan.1.of_cons), fun hne ↦ ?_⟩
      simpa using hcan.2 (by simp)
    have hval' : negaFibVal (false :: false :: u') = n - 1 := by
      have hval := negaFibVal_negaFibDigits n
      rw [hu] at hval
      simp only [negaFibVal_def, negaFibValAux_true_cons, negaFibValAux_false_cons,
        negaFibTerm_zero] at hval ⊢
      omega
    have heq := eq_negaFibDigits_of_isCanonicalNegaFib hcan' hval'
    rw [negaFibLSB_def, ← heq]
    rfl

/-- If `negaFibLSB n = true`, then `negaFibLSB (n + 1) = false` (no two consecutive integers
can have least significant bit `1`). -/
theorem negaFibLSB_add_one_of_true {n : ℤ} (hn : negaFibLSB n = true) :
    negaFibLSB (n + 1) = false := by
  by_contra h
  have h1 := negaFibLSB_sub_one_of_true (Bool.eq_true_of_not_eq_false h)
  simp only [add_sub_cancel_right] at h1
  rw [hn] at h1
  cases h1

/-- Canonical negaFibonacci digit list for odd-indexed Fibonacci numbers `Nat.fib (2 * k + 1)`:
little-endian `List.replicate (2 * k) false ++ [true]`, hence MSD
`true :: List.replicate (2 * k) false`. -/
theorem negaFibDigits_fib_odd (k : ℕ) :
    negaFibDigits (Nat.fib (2 * k + 1) : ℤ) = List.replicate (2 * k) false ++ [true] := by
  symm
  refine eq_negaFibDigits_of_isCanonicalNegaFib ?_ ?_
  · refine ⟨noAdjTrue_reverse_iff.mp ?_, fun _ ↦ by simp⟩
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.reverse_replicate]
    cases hk : 2 * k with
    | zero => exact NoAdjTrue.single true
    | succ m =>
      rw [List.replicate_succ]
      refine NoAdjTrue.cons_true_false ?_
      clear hk
      induction m with
      | zero => exact NoAdjTrue.nil
      | succ m ih =>
        cases m with
        | zero => exact NoAdjTrue.single false
        | succ m' => exact NoAdjTrue.cons_false ih
  · rw [negaFibVal_append_true, List.length_replicate, negaFibVal_replicate_false, zero_add,
      negaFibTerm_two_mul]

/-- Canonical MSD negaFibonacci word of `Nat.fib (2 * k + 1)` is `1 0^{2k}`. -/
theorem negaFibWord_fib_odd (k : ℕ) :
    negaFibWord (Nat.fib (2 * k + 1) : ℤ) = true :: List.replicate (2 * k) false := by
  simp [negaFibWord_def, negaFibDigits_fib_odd, List.reverse_replicate]

private def altTrueFalseList : ℕ → List Bool
  | 0 => []
  | k + 1 => [true, false] ++ altTrueFalseList k

private lemma altTrueFalseList_eq_flatten (k : ℕ) :
    altTrueFalseList k = (List.replicate k [true, false]).flatten := by
  induction k with
  | zero => rfl
  | succ k ih => simp [altTrueFalseList, List.replicate_succ, List.flatten_cons, ih]

private lemma length_altTrueFalseList (k : ℕ) : (altTrueFalseList k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [altTrueFalseList, ih]; omega

private lemma noAdjTrue_altTrueFalseList_append_true (k : ℕ) :
    NoAdjTrue (altTrueFalseList k ++ [true]) := by
  induction k with
  | zero => exact NoAdjTrue.single true
  | succ k ih =>
    simp only [altTrueFalseList, List.cons_append, List.nil_append]
    exact NoAdjTrue.cons_true_false ih

private lemma altTrueFalseList_append_true_eq (k : ℕ) :
    altTrueFalseList (k + 1) ++ [true] = (altTrueFalseList k ++ [true]) ++ [false, true] := by
  induction k with
  | zero => rfl
  | succ k ihk =>
    calc altTrueFalseList (k + 2) ++ [true]
        = [true, false] ++ (altTrueFalseList (k + 1) ++ [true]) := rfl
      _ = [true, false] ++ ((altTrueFalseList k ++ [true]) ++ [false, true]) := by rw [ihk]
      _ = (altTrueFalseList (k + 1) ++ [true]) ++ [false, true] := rfl

private lemma negaFibVal_altTrueFalseList_append_true (k : ℕ) :
    negaFibVal (altTrueFalseList k ++ [true]) = (Nat.fib (2 * k + 2) : ℤ) := by
  induction k with
  | zero => simp [altTrueFalseList, negaFibVal]
  | succ k ih =>
    rw [altTrueFalseList_append_true_eq, negaFibVal_append, ih]
    simp only [List.length_append, length_altTrueFalseList, List.length_singleton,
      negaFibValAux_false_cons, negaFibValAux_true_cons, negaFibValAux_nil, add_zero]
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, negaFibTerm_two_mul]
    exact_mod_cast (Nat.fib_add_two (n := 2 * (k + 1))).symm

private lemma reverse_altTrueFalseList_append_true (k : ℕ) :
    (altTrueFalseList k ++ [true]).reverse = altTrueFalseList k ++ [true] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc (altTrueFalseList (k + 1) ++ [true]).reverse
        = ([true, false] ++ (altTrueFalseList k ++ [true])).reverse := rfl
      _ = (altTrueFalseList k ++ [true]).reverse ++ [false, true] := by
          simp [List.reverse_append]
      _ = (altTrueFalseList k ++ [true]) ++ [false, true] := by rw [ih]
      _ = altTrueFalseList (k + 1) ++ [true] := (altTrueFalseList_append_true_eq k).symm

/-- Canonical negaFibonacci digit list for even-indexed positive Fibonacci numbers
`Nat.fib (2 * k + 2)`: `(10)^k 1`. -/
theorem negaFibDigits_fib_even (k : ℕ) :
    negaFibDigits (Nat.fib (2 * k + 2) : ℤ) =
      (List.replicate k [true, false]).flatten ++ [true] := by
  rw [← altTrueFalseList_eq_flatten]
  symm
  refine eq_negaFibDigits_of_isCanonicalNegaFib ?_ (negaFibVal_altTrueFalseList_append_true k)
  exact ⟨noAdjTrue_altTrueFalseList_append_true k, fun _ ↦ by simp⟩

/-- Canonical MSD negaFibonacci word for `Nat.fib (2 * k + 2)` is `(10)^k 1`. -/
theorem negaFibWord_fib_even (k : ℕ) :
    negaFibWord (Nat.fib (2 * k + 2) : ℤ) =
      (List.replicate k [true, false]).flatten ++ [true] := by
  rw [negaFibWord_def, negaFibDigits_fib_even, ← altTrueFalseList_eq_flatten,
    reverse_altTrueFalseList_append_true]

/-- Characterization of canonical negaFibonacci representations of positive Fibonacci numbers
`Nat.fib n` (`1 ≤ n`). -/
theorem isFib_negaFibWord_iff {x : ℤ} :
    (∃ n : ℕ, 1 ≤ n ∧ x = (Nat.fib n : ℤ)) ↔
      ∃ k : ℕ, negaFibWord x = true :: List.replicate (2 * k) false ∨
        negaFibWord x = (List.replicate k [true, false]).flatten ++ [true] := by
  constructor
  · rintro ⟨n, hn, rfl⟩
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · rcases k with _ | k
      · omega
      · refine ⟨k, Or.inr ?_⟩
        rw [show n = 2 * k + 2 by omega, negaFibWord_fib_even]
    · refine ⟨k, Or.inl ?_⟩
      rw [hk, negaFibWord_fib_odd]
  · rintro ⟨k, h | h⟩
    · have hx : x = negaFibWordVal (true :: List.replicate (2 * k) false) := by
        rw [← h, negaFibWordVal_negaFibWord]
      refine ⟨2 * k + 1, by omega, ?_⟩
      rw [hx, negaFibWordVal_true_cons, negaFibWordVal_def, List.reverse_replicate,
        negaFibVal_replicate_false, zero_add, List.length_replicate, negaFibTerm_two_mul]
    · refine ⟨2 * k + 2, by omega, ?_⟩
      have heq := congrArg negaFibWordVal h
      rw [negaFibWordVal_negaFibWord, ← negaFibWord_fib_even, negaFibWordVal_negaFibWord] at heq
      exact heq

/-- Exact arithmetic bridge for `γ = 1 - 1 / Real.goldenRatio = (3 - √5) / 2` over `ℤ`:
for every integer `n`, `⌊n * (1 - φ⁻¹)⌋ = 2 * n + ⌊-n * φ⌋`, and for `n ≥ 1`,
`⌊n * (1 - φ⁻¹)⌋ = 2 * n - 1 - ⌊n * φ⌋`. -/
theorem floor_mul_one_sub_inv_goldenRatio_eq (n : ℤ) :
    ⌊(n : ℝ) * (1 - 1 / Real.goldenRatio)⌋ = 2 * n + ⌊-(n : ℝ) * Real.goldenRatio⌋ := by
  have h1 : 1 - 1 / Real.goldenRatio = 2 - Real.goldenRatio := by
    rw [one_div, Real.inv_goldenRatio, Real.goldenRatio]
    ring
  rw [h1, mul_sub, sub_eq_add_neg, show (n : ℝ) * 2 = ((2 * n : ℤ) : ℝ) by push_cast; ring,
    _root_.Int.floor_intCast_add]
  ring_nf

/-- Positive-integer simplification `⌊n * (1 - φ⁻¹)⌋ = 2 * n - 1 - ⌊n * φ⌋` (`n ≥ 1`). -/
theorem floor_mul_one_sub_inv_goldenRatio_of_pos {n : ℤ} (hn : 1 ≤ n) :
    ⌊(n : ℝ) * (1 - 1 / Real.goldenRatio)⌋ = 2 * n - 1 - ⌊(n : ℝ) * Real.goldenRatio⌋ := by
  have hirr : Irrational ((n : ℝ) * Real.goldenRatio) := by
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simpa using Real.goldenRatio_irrational.ratCast_mul hn0
  have hfl : ⌊-(n : ℝ) * Real.goldenRatio⌋ = -1 - ⌊(n : ℝ) * Real.goldenRatio⌋ := by
    rw [neg_mul, _root_.Int.floor_eq_iff]
    set a := (n : ℝ) * Real.goldenRatio
    have hlt_one : a < (⌊a⌋ : ℝ) + 1 := _root_.Int.lt_floor_add_one a
    have hlt_fl : (⌊a⌋ : ℝ) < a :=
      lt_of_le_of_ne (_root_.Int.floor_le a) (fun h ↦ hirr ⟨⌊a⌋, h⟩)
    push_cast
    exact ⟨by linarith, by linarith⟩
  rw [floor_mul_one_sub_inv_goldenRatio_eq, hfl]
  omega

end LSBAndFibonacci

end PaperLib.Int
