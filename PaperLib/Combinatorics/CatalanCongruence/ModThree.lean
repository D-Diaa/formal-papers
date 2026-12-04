module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Catalan Numbers Modulo 3 and Shifted Ternary Expansions

This module develops the mod-3 arithmetic of central binomial coefficients and Catalan numbers,
establishing the Deutsch--Sagan characterization of `catalan n` modulo `3` in terms of the
base-`3` expansion of `n + 1`, together with exact prefix counts and logarithmic upper bounds for
the set of natural numbers whose non-unit base-`3` digits lie in `{0, 1}`.

## Main declarations

* `Nat.digits_tail`: dropping the least significant base-`b` digit corresponds to dividing by `b`.
* `Nat.IsShiftedTernaryZeroOne`: predicate stating that every base-`3` digit of `n` above the
  units place lies in `{0, 1}`, together with `Nat.shiftedTernaryZeroOneSet` and
  `Nat.shiftedTernaryOneCount`.
* `Nat.card_filter_range_three_pow_isShiftedTernaryZeroOne`,
  `Nat.card_filter_Iic_isShiftedTernaryZeroOne_le`,
  `Nat.card_filter_Icc_isShiftedTernaryZeroOne_le`: exact count `3 * 2 ^ k` below `3 ^ (k + 1)`
  and resulting `3 * 2 ^ Nat.log 3 N` upper bounds on `[0, N]` and `[1, N]`.
* `Nat.catalan_add_choose_succ`: the additive identity
  `catalan n + (2 * n).choose (n + 1) = (2 * n).choose n`.
* `Nat.centralBinom_cast_zmod_three`: Lucas characterization of `q.centralBinom` in `ZMod 3`.
* `Nat.catalan_cast_zmod_three_eq_centralBinom_div_three`: universal reduction
  `(catalan n : ZMod 3) = (((n + 1) / 3).centralBinom : ZMod 3)`.
* `Nat.catalan_cast_zmod_three_eq_ite`, `Nat.catalan_int_modEq_three_ite`,
  `Nat.three_dvd_catalan_iff`, `Nat.catalan_modEq_three_zero_iff`: full Deutsch--Sagan
  determination of `catalan n` modulo `3` and exact divisibility criterion `3 ∣ catalan n`.
-/

namespace Nat

/-! ### Shifted ternary digits, set, and one-count -/

/-- Dropping the least significant base-`b` digit of `n` yields the base-`b` digits of `n / b`,
for every base `b > 1` and every `n : ℕ`. -/
public theorem digits_tail {b : ℕ} (hb : 1 < b) (n : ℕ) :
    (Nat.digits b n).tail = Nat.digits b (n / b) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [digits_eq_cons_digits_div hb hn, List.tail_cons]

private theorem forall_mem_digits_iff_forall_div_pow_mod {b : ℕ} (hb : 1 < b)
    {P : ℕ → Prop} (hP0 : P 0) (m : ℕ) :
    (∀ d ∈ Nat.digits b m, P d) ↔ ∀ j : ℕ, P ((m / b ^ j) % b) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp [hP0]
    · rw [digits_eq_cons_digits_div hb hm, List.forall_mem_cons,
        ih (m / b) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) hb)]
      constructor
      · rintro ⟨h0, htl⟩ j
        cases j with
        | zero => simpa using h0
        | succ j =>
          simpa [Nat.div_div_eq_div_mul, pow_succ'] using htl j
      · intro h
        refine ⟨by simpa using h 0, fun j ↦ ?_⟩
        simpa [Nat.div_div_eq_div_mul, pow_succ'] using h (j + 1)

/-- Predicate stating that every base-`3` digit of `n` beyond the units place is `0` or `1`. -/
@[expose] public def IsShiftedTernaryZeroOne (n : ℕ) : Prop :=
  ∀ d ∈ (Nat.digits 3 n).tail, d = 0 ∨ d = 1

/-- Definitional unfolding of `IsShiftedTernaryZeroOne`. -/
public theorem isShiftedTernaryZeroOne_def (n : ℕ) :
    IsShiftedTernaryZeroOne n = (∀ d ∈ (Nat.digits 3 n).tail, d = 0 ∨ d = 1) :=
  rfl

/-- Characterization of `IsShiftedTernaryZeroOne` via the tail of `Nat.digits 3 n`. -/
public theorem isShiftedTernaryZeroOne_iff_tail (n : ℕ) :
    IsShiftedTernaryZeroOne n ↔ ∀ d ∈ (Nat.digits 3 n).tail, d = 0 ∨ d = 1 :=
  Iff.rfl

/-- Characterization of `IsShiftedTernaryZeroOne n` via the base-`3` digits of `n / 3`. -/
public theorem isShiftedTernaryZeroOne_iff_div_three (n : ℕ) :
    IsShiftedTernaryZeroOne n ↔ ∀ d ∈ Nat.digits 3 (n / 3), d = 0 ∨ d = 1 := by
  rw [isShiftedTernaryZeroOne_iff_tail, digits_tail (by decide : 1 < 3)]

/-- Digitwise arithmetic characterization of `IsShiftedTernaryZeroOne n` in terms of
`(n / 3 ^ i) % 3` for all `i ≥ 1`. -/
public theorem isShiftedTernaryZeroOne_iff_div_pow_mod (n : ℕ) :
    IsShiftedTernaryZeroOne n ↔ ∀ i ≥ 1, (n / 3 ^ i) % 3 = 0 ∨ (n / 3 ^ i) % 3 = 1 := by
  rw [isShiftedTernaryZeroOne_iff_div_three,
    forall_mem_digits_iff_forall_div_pow_mod (by decide : 1 < 3) (Or.inl rfl)]
  constructor
  · intro h i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    simpa [Nat.div_div_eq_div_mul, pow_succ'] using h j
  · intro h j
    simpa [Nat.div_div_eq_div_mul, pow_succ'] using h (j + 1) (Nat.succ_pos j)

/-- Decidability of `IsShiftedTernaryZeroOne`. -/
public instance instDecidablePredIsShiftedTernaryZeroOne :
    DecidablePred IsShiftedTernaryZeroOne :=
  fun n ↦ inferInstanceAs (Decidable (∀ d ∈ (Nat.digits 3 n).tail, d = 0 ∨ d = 1))

/-- Every natural number strictly less than `3` satisfies `IsShiftedTernaryZeroOne`. -/
public theorem isShiftedTernaryZeroOne_of_lt_three {n : ℕ} (hn : n < 3) :
    IsShiftedTernaryZeroOne n := by
  rw [isShiftedTernaryZeroOne_iff_div_three, Nat.div_eq_of_lt hn]
  simp

/-- `0` satisfies `IsShiftedTernaryZeroOne`. -/
@[simp, grind .]
public theorem isShiftedTernaryZeroOne_zero : IsShiftedTernaryZeroOne 0 :=
  isShiftedTernaryZeroOne_of_lt_three (by decide)

/-- `1` satisfies `IsShiftedTernaryZeroOne`. -/
@[simp, grind .]
public theorem isShiftedTernaryZeroOne_one : IsShiftedTernaryZeroOne 1 :=
  isShiftedTernaryZeroOne_of_lt_three (by decide)

/-- `2` satisfies `IsShiftedTernaryZeroOne`. -/
@[simp, grind .]
public theorem isShiftedTernaryZeroOne_two : IsShiftedTernaryZeroOne 2 :=
  isShiftedTernaryZeroOne_of_lt_three (by decide)

/-- The set of natural numbers whose base-`3` digits beyond the units place lie in `{0, 1}`. -/
@[expose] public def shiftedTernaryZeroOneSet : Set ℕ :=
  {n | IsShiftedTernaryZeroOne n}

/-- Definitional unfolding of `shiftedTernaryZeroOneSet`. -/
public theorem shiftedTernaryZeroOneSet_def :
    shiftedTernaryZeroOneSet = {n | IsShiftedTernaryZeroOne n} :=
  rfl

/-- Membership characterization for `shiftedTernaryZeroOneSet`. -/
@[simp, grind =]
public theorem mem_shiftedTernaryZeroOneSet_iff (n : ℕ) :
    n ∈ shiftedTernaryZeroOneSet ↔ IsShiftedTernaryZeroOne n :=
  Iff.rfl

/-- Decidability of membership in `shiftedTernaryZeroOneSet`. -/
public instance instDecidablePredMemShiftedTernaryZeroOneSet :
    DecidablePred (· ∈ shiftedTernaryZeroOneSet) :=
  fun n ↦ inferInstanceAs (Decidable (IsShiftedTernaryZeroOne n))

/-- `13 = 1 + 3 + 9` satisfies `IsShiftedTernaryZeroOne`, having ternary digits `[1, 1, 1]`. -/
public theorem isShiftedTernaryZeroOne_thirteen : IsShiftedTernaryZeroOne 13 := by
  decide

/-- `6 = 2 * 3` does not satisfy `IsShiftedTernaryZeroOne`, having ternary digits `[0, 2]`. -/
public theorem not_isShiftedTernaryZeroOne_six : ¬ IsShiftedTernaryZeroOne 6 := by
  decide

/-- There exists a natural number satisfying `IsShiftedTernaryZeroOne`. -/
public theorem exists_isShiftedTernaryZeroOne : ∃ n, IsShiftedTernaryZeroOne n :=
  ⟨13, isShiftedTernaryZeroOne_thirteen⟩

/-- There exists a natural number failing `IsShiftedTernaryZeroOne`. -/
public theorem exists_not_isShiftedTernaryZeroOne : ∃ n, ¬ IsShiftedTernaryZeroOne n :=
  ⟨6, not_isShiftedTernaryZeroOne_six⟩

/-- The number of `1`-digits in the base-`3` expansion of `n` above the units place. -/
@[expose] public def shiftedTernaryOneCount (n : ℕ) : ℕ :=
  (Nat.digits 3 n).tail.count 1

/-- Definitional unfolding of `shiftedTernaryOneCount`. -/
public theorem shiftedTernaryOneCount_def (n : ℕ) :
    shiftedTernaryOneCount n = (Nat.digits 3 n).tail.count 1 :=
  rfl

/-- `shiftedTernaryOneCount n` equals the count of `1`-digits in `Nat.digits 3 (n / 3)`. -/
public theorem shiftedTernaryOneCount_eq_count_div_three (n : ℕ) :
    shiftedTernaryOneCount n = (Nat.digits 3 (n / 3)).count 1 := by
  rw [shiftedTernaryOneCount_def, digits_tail (by decide : 1 < 3)]

private theorem list_count_eq_sum_fin (l : List ℕ) (a : ℕ) :
    l.count a = ∑ i : Fin l.length, if l[i.1] = a then 1 else 0 := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    change (hd :: tl).count a =
      ∑ i : Fin (tl.length + 1), if (hd :: tl)[i.1] = a then 1 else 0
    rw [List.count_cons, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      beq_iff_eq]
    by_cases h : hd = a <;> simp [h, Nat.add_comm]

private theorem list_tail_count_eq_card_filter (l : List ℕ) (a : ℕ) :
    l.tail.count a =
      ((Finset.univ : Finset (Fin l.length)).filter fun i ↦ 1 ≤ i.1 ∧ l[i.1] = a).card := by
  rw [Finset.card_filter]
  cases l with
  | nil => simp
  | cons hd tl =>
    change (hd :: tl).tail.count a =
      ∑ i : Fin (tl.length + 1), if 1 ≤ i.1 ∧ (hd :: tl)[i.1] = a then 1 else 0
    rw [List.tail_cons, list_count_eq_sum_fin, Fin.sum_univ_succ]
    simp

/-- `shiftedTernaryOneCount n` equals the number of positions `i ≥ 1` where the `i`-th base-`3`
digit of `n` is `1`. -/
public theorem shiftedTernaryOneCount_eq_card_filter_digits (n : ℕ) :
    shiftedTernaryOneCount n =
      ((Finset.univ : Finset (Fin (Nat.digits 3 n).length)).filter
        fun i ↦ 1 ≤ i.1 ∧ (Nat.digits 3 n)[i.1] = 1).card :=
  list_tail_count_eq_card_filter (Nat.digits 3 n) 1

/-- Every natural number strictly less than `3` has `shiftedTernaryOneCount n = 0`. -/
public theorem shiftedTernaryOneCount_of_lt_three {n : ℕ} (hn : n < 3) :
    shiftedTernaryOneCount n = 0 := by
  rw [shiftedTernaryOneCount_eq_count_div_three, Nat.div_eq_of_lt hn]
  simp

/-- `shiftedTernaryOneCount 0 = 0`. -/
@[simp, grind =]
public theorem shiftedTernaryOneCount_zero : shiftedTernaryOneCount 0 = 0 :=
  shiftedTernaryOneCount_of_lt_three (by decide)

/-! ### Prefix counts and upper bounds -/

private theorem card_filter_range_three_pow_digits_zero_one (k : ℕ) :
    ((Finset.range (3 ^ k)).filter fun q ↦ ∀ d ∈ Nat.digits 3 q, d = 0 ∨ d = 1).card = 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hbij :
        ((Finset.range (3 ^ (k + 1))).filter
          fun q ↦ ∀ d ∈ Nat.digits 3 q, d = 0 ∨ d = 1).card =
        (Finset.range 2 ×ˢ
          ((Finset.range (3 ^ k)).filter
            fun q ↦ ∀ d ∈ Nat.digits 3 q, d = 0 ∨ d = 1)).card := by
      symm
      refine Finset.card_bij (fun p _ ↦ p.1 + 3 * p.2) ?_ ?_ ?_
      · rintro ⟨r, q⟩ hp
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hp ⊢
        rcases hp with ⟨hr, hqlt, hq⟩
        refine ⟨by rw [pow_succ']; omega, ?_⟩
        rcases eq_or_ne q 0 with rfl | hq0
        · rcases eq_or_ne r 0 with rfl | hr0
          · simp
          · have hr1 : r = 1 := by omega
            subst hr1
            simp
        · rw [digits_add 3 (by decide) r q (by omega) (Or.inr hq0)]
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · omega
          · exact hq d hd
      · rintro ⟨r₁, q₁⟩ hp₁ ⟨r₂, q₂⟩ hp₂ hEq
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hp₁ hp₂
        ext <;> omega
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm
        refine ⟨(m % 3, m / 3), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter]
          have hqlt : m / 3 < 3 ^ k := by
            rw [pow_succ'] at hm
            omega
          have hq : ∀ d ∈ Nat.digits 3 (m / 3), d = 0 ∨ d = 1 := by
            intro d hd
            rw [← digits_tail (by decide : 1 < 3)] at hd
            exact hm.2 d (List.mem_of_mem_tail hd)
          have hr : m % 3 < 2 := by
            rcases eq_or_ne m 0 with rfl | hm0
            · decide
            · have hhead : m % 3 ∈ Nat.digits 3 m := by
                rw [digits_eq_cons_digits_div (by decide : 1 < 3) hm0]
                exact List.mem_cons_self
              rcases hm.2 _ hhead with h | h <;> omega
          exact ⟨hr, hqlt, hq⟩
        · omega
    rw [hbij, Finset.card_product, Finset.card_range, ih, pow_succ']

/-- Exact count of elements below `3 ^ (k + 1)` satisfying `IsShiftedTernaryZeroOne`. -/
public theorem card_filter_range_three_pow_isShiftedTernaryZeroOne (k : ℕ) :
    ((Finset.range (3 ^ (k + 1))).filter IsShiftedTernaryZeroOne).card = 3 * 2 ^ k := by
  have hbij :
      ((Finset.range (3 ^ (k + 1))).filter IsShiftedTernaryZeroOne).card =
      (Finset.range 3 ×ˢ
        ((Finset.range (3 ^ k)).filter
          fun q ↦ ∀ d ∈ Nat.digits 3 q, d = 0 ∨ d = 1)).card := by
    symm
    refine Finset.card_bij (fun p _ ↦ p.1 + 3 * p.2) ?_ ?_ ?_
    · rintro ⟨r, q⟩ hp
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hp ⊢
      rcases hp with ⟨hr, hqlt, hq⟩
      refine ⟨by rw [pow_succ']; omega, ?_⟩
      rw [isShiftedTernaryZeroOne_iff_div_three,
        show (r + 3 * q) / 3 = q by omega]
      exact hq
    · rintro ⟨r₁, q₁⟩ hp₁ ⟨r₂, q₂⟩ hp₂ hEq
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hp₁ hp₂
      ext <;> omega
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      refine ⟨(n % 3, n / 3), ?_, by omega⟩
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter]
      rw [pow_succ'] at hn
      exact ⟨Nat.mod_lt n (by decide), by omega,
        (isShiftedTernaryZeroOne_iff_div_three n).mp hn.2⟩
  rw [hbij, Finset.card_product, Finset.card_range, card_filter_range_three_pow_digits_zero_one]

/-- Upper bound on the number of elements in `[0, N]` satisfying `IsShiftedTernaryZeroOne`. -/
public theorem card_filter_Iic_isShiftedTernaryZeroOne_le (N : ℕ) :
    ((Finset.Iic N).filter IsShiftedTernaryZeroOne).card ≤ 3 * 2 ^ Nat.log 3 N := by
  calc
    ((Finset.Iic N).filter IsShiftedTernaryZeroOne).card
        ≤ ((Finset.range (3 ^ (Nat.log 3 N + 1))).filter IsShiftedTernaryZeroOne).card := by
          refine Finset.card_le_card (Finset.filter_subset_filter _ fun n hn ↦ ?_)
          rw [Finset.mem_Iic] at hn
          rw [Finset.mem_range]
          exact lt_of_le_of_lt hn (Nat.lt_pow_succ_log_self (by decide : 1 < 3) N)
    _ = 3 * 2 ^ Nat.log 3 N := card_filter_range_three_pow_isShiftedTernaryZeroOne (Nat.log 3 N)

/-- Upper bound on the number of elements in `[1, N]` satisfying `IsShiftedTernaryZeroOne`. -/
public theorem card_filter_Icc_isShiftedTernaryZeroOne_le (N : ℕ) :
    ((Finset.Icc 1 N).filter IsShiftedTernaryZeroOne).card ≤ 3 * 2 ^ Nat.log 3 N := by
  refine le_trans ?_ (card_filter_Iic_isShiftedTernaryZeroOne_le N)
  refine Finset.card_le_card (Finset.filter_subset_filter _ fun n hn ↦ ?_)
  exact Finset.mem_Iic.mpr (Finset.mem_Icc.mp hn).2

/-! ### Central binomial coefficients and Catalan numbers modulo 3 -/

/-- Additive binomial identity relating `catalan n` to consecutive middle binomial coefficients:
`catalan n + (2 * n).choose (n + 1) = (2 * n).choose n`. -/
public theorem catalan_add_choose_succ (n : ℕ) :
    catalan n + (2 * n).choose (n + 1) = (2 * n).choose n := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  rw [mul_add, succ_mul_catalan_eq_centralBinom, centralBinom_eq_two_mul_choose]
  have hstep : (n + 1) * (2 * n).choose (n + 1) = n * (2 * n).choose n := by
    rw [mul_comm, choose_succ_right_eq, show 2 * n - n = n by omega, mul_comm]
  rw [hstep, Nat.succ_eq_add_one]
  ring

private theorem choose_three_mul_add_cast_zmod_three (a b r s : ℕ) (hr : r < 3) (hs : s < 3) :
    (((3 * a + r).choose (3 * b + s) : ℕ) : ZMod 3) =
      ((r.choose s : ℕ) : ZMod 3) * ((a.choose b : ℕ) : ZMod 3) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := 3) (n := 3 * a + r) (k := 3 * b + s)
  have hcast :
      (((3 * a + r).choose (3 * b + s) : ℕ) : ZMod 3) =
        ((((3 * a + r) % 3).choose ((3 * b + s) % 3) *
          ((3 * a + r) / 3).choose ((3 * b + s) / 3) : ℕ) : ZMod 3) :=
    (ZMod.natCast_eq_natCast_iff _ _ 3).mpr hlucas
  rw [show (3 * a + r) % 3 = r by omega, show (3 * b + s) % 3 = s by omega,
    show (3 * a + r) / 3 = a by omega, show (3 * b + s) / 3 = b by omega,
    Nat.cast_mul] at hcast
  exact hcast

/-- Lucas characterization of the central binomial coefficient modulo `3`:
`q.centralBinom` is `(-1) ^ (digits 3 q).count 1` modulo `3` when every base-`3` digit of `q` lies
in `{0, 1}`, and `0` modulo `3` otherwise. -/
public theorem centralBinom_cast_zmod_three (q : ℕ) :
    (q.centralBinom : ZMod 3) =
      if ∀ d ∈ Nat.digits 3 q, d = 0 ∨ d = 1 then
        (-1 : ZMod 3) ^ (Nat.digits 3 q).count 1
      else 0 := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · set m := q / 3
      set r := q % 3
      have hm_lt : m < q := Nat.div_lt_self (Nat.pos_of_ne_zero hq) (by decide)
      have hr_lt : r < 3 := Nat.mod_lt q (by decide)
      have hq_eq : q = 3 * m + r := (Nat.div_add_mod q 3).symm
      have hdig : Nat.digits 3 q = r :: Nat.digits 3 m :=
        digits_eq_cons_digits_div (by decide : 1 < 3) hq
      have hih := ih m hm_lt
      interval_cases r
      · have hcb : (q.centralBinom : ZMod 3) = (m.centralBinom : ZMod 3) := by
          rw [centralBinom_eq_two_mul_choose, hq_eq,
            show 2 * (3 * m + 0) = 3 * (2 * m) + 0 by omega]
          simpa [centralBinom_eq_two_mul_choose] using
            choose_three_mul_add_cast_zmod_three (2 * m) m 0 0 (by decide) (by decide)
        rw [hcb, hih, hdig]
        simp
      · have hcb : (q.centralBinom : ZMod 3) = (-1 : ZMod 3) * (m.centralBinom : ZMod 3) := by
          rw [centralBinom_eq_two_mul_choose, hq_eq,
            show 2 * (3 * m + 1) = 3 * (2 * m) + 2 by omega]
          have hstep :=
            choose_three_mul_add_cast_zmod_three (2 * m) m 2 1 (by decide) (by decide)
          have h2 : ((Nat.choose 2 1 : ℕ) : ZMod 3) = (-1 : ZMod 3) := by decide
          rw [h2, ← centralBinom_eq_two_mul_choose] at hstep
          exact hstep
        rw [hcb, hih, hdig]
        simp only [List.mem_cons, forall_eq_or_imp, or_true, true_and, List.count_cons_self]
        split_ifs
        · ring
        · rw [mul_zero]
      · have hcb : (q.centralBinom : ZMod 3) = 0 := by
          rw [centralBinom_eq_two_mul_choose, hq_eq,
            show 2 * (3 * m + 2) = 3 * (2 * m + 1) + 1 by omega]
          have hstep :=
            choose_three_mul_add_cast_zmod_three (2 * m + 1) m 1 2 (by decide) (by decide)
          simpa using hstep
        have hnot : ¬ ∀ d ∈ Nat.digits 3 q, d = 0 ∨ d = 1 := by
          rw [hdig]
          intro h
          have := h 2 List.mem_cons_self
          omega
        simp [hcb, hnot]

/-- Universal mod-`3` reduction of Catalan numbers to central binomial coefficients:
`(catalan n : ZMod 3) = (((n + 1) / 3).centralBinom : ZMod 3)` for every `n : ℕ`. -/
public theorem catalan_cast_zmod_three_eq_centralBinom_div_three (n : ℕ) :
    (catalan n : ZMod 3) = (((n + 1) / 3).centralBinom : ZMod 3) := by
  set q := (n + 1) / 3
  set r := (n + 1) % 3
  have hr_lt : r < 3 := Nat.mod_lt (n + 1) (by decide)
  have hqr : n + 1 = 3 * q + r := (Nat.div_add_mod (n + 1) 3).symm
  interval_cases r
  · have hq_pos : 0 < q := by omega
    obtain ⟨m, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hq_pos)
    have hn : n = 3 * m + 2 := by omega
    have hadd : (catalan n : ZMod 3) + (((2 * n).choose (n + 1) : ℕ) : ZMod 3) =
        (((2 * n).choose n : ℕ) : ZMod 3) := by
      have h := congrArg (Nat.cast (R := ZMod 3)) (catalan_add_choose_succ n)
      simpa [Nat.cast_add] using h
    have hrhs : (((2 * n).choose n : ℕ) : ZMod 3) = 0 := by
      rw [hn, show 2 * (3 * m + 2) = 3 * (2 * m + 1) + 1 by omega]
      simpa using choose_three_mul_add_cast_zmod_three (2 * m + 1) m 1 2 (by decide) (by decide)
    have hlhs2 :
        (((2 * n).choose (n + 1) : ℕ) : ZMod 3) =
          (((2 * m + 1).choose (m + 1) : ℕ) : ZMod 3) := by
      rw [hn, show 2 * (3 * m + 2) = 3 * (2 * m + 1) + 1 by omega,
        show 3 * m + 2 + 1 = 3 * (m + 1) + 0 by omega]
      simpa using
        choose_three_mul_add_cast_zmod_three (2 * m + 1) (m + 1) 1 0 (by decide) (by decide)
    have hcb : (m + 1).centralBinom = 2 * (2 * m + 1).choose (m + 1) := by
      rw [centralBinom_eq_two_mul_choose, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        choose_succ_succ]
      have hsymm : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
        simpa [show m + (m + 1) = 2 * m + 1 by omega] using
          choose_symm_add (a := m) (b := m + 1)
      rw [hsymm, Nat.succ_eq_add_one]
      omega
    rw [hrhs, hlhs2] at hadd
    have hneg : (catalan n : ZMod 3) = -(((2 * m + 1).choose (m + 1) : ℕ) : ZMod 3) :=
      eq_neg_of_add_eq_zero_left hadd
    have htwo : (-1 : ZMod 3) = (2 : ZMod 3) := by decide
    calc
      (catalan n : ZMod 3) = (-1 : ZMod 3) * (((2 * m + 1).choose (m + 1) : ℕ) : ZMod 3) := by
        rw [hneg, neg_one_mul]
      _ = (2 : ZMod 3) * (((2 * m + 1).choose (m + 1) : ℕ) : ZMod 3) := by rw [htwo]
      _ = (((m + 1).centralBinom : ℕ) : ZMod 3) := by
        rw [hcb, Nat.cast_mul, Nat.cast_ofNat]
      _ = (q.centralBinom : ZMod 3) := by rw [hq]
  · have hn : n = 3 * q := by omega
    have hmul : (((n + 1 : ℕ) : ZMod 3)) * (catalan n : ZMod 3) =
        ((n.centralBinom : ℕ) : ZMod 3) := by
      have h := congrArg (Nat.cast (R := ZMod 3)) (succ_mul_catalan_eq_centralBinom n)
      simpa [Nat.cast_mul] using h
    have hcoef : ((n + 1 : ℕ) : ZMod 3) = 1 := by
      rw [hqr]
      push_cast
      have h3 : (3 : ZMod 3) = 0 := by decide
      simp [h3]
    have hcb : (n.centralBinom : ZMod 3) = (q.centralBinom : ZMod 3) := by
      rw [centralBinom_eq_two_mul_choose, hn, show 2 * (3 * q) = 3 * (2 * q) + 0 by omega,
        show 3 * q = 3 * q + 0 by omega]
      simpa [centralBinom_eq_two_mul_choose] using
        choose_three_mul_add_cast_zmod_three (2 * q) q 0 0 (by decide) (by decide)
    simpa [hcoef, hcb] using hmul
  · have hn : n = 3 * q + 1 := by omega
    have hmul : (((n + 1 : ℕ) : ZMod 3)) * (catalan n : ZMod 3) =
        ((n.centralBinom : ℕ) : ZMod 3) := by
      have h := congrArg (Nat.cast (R := ZMod 3)) (succ_mul_catalan_eq_centralBinom n)
      simpa [Nat.cast_mul] using h
    have hcoef : ((n + 1 : ℕ) : ZMod 3) = 2 := by
      rw [hqr]
      push_cast
      have h3 : (3 : ZMod 3) = 0 := by decide
      simp [h3]
    have hcb : (n.centralBinom : ZMod 3) = (2 : ZMod 3) * (q.centralBinom : ZMod 3) := by
      rw [centralBinom_eq_two_mul_choose, hn, show 2 * (3 * q + 1) = 3 * (2 * q) + 2 by omega]
      simpa [centralBinom_eq_two_mul_choose] using
        choose_three_mul_add_cast_zmod_three (2 * q) q 2 1 (by decide) (by decide)
    rw [hcoef, hcb] at hmul
    have h22 : (2 : ZMod 3) * 2 = 1 := by decide
    calc
      (catalan n : ZMod 3) = 1 * (catalan n : ZMod 3) := (one_mul _).symm
      _ = (2 : ZMod 3) * ((2 : ZMod 3) * (catalan n : ZMod 3)) := by rw [← mul_assoc, h22]
      _ = (2 : ZMod 3) * ((2 : ZMod 3) * (q.centralBinom : ZMod 3)) := by rw [hmul]
      _ = (q.centralBinom : ZMod 3) := by rw [← mul_assoc, h22, one_mul]

/-- Deutsch--Sagan formula for `catalan n` in `ZMod 3`. -/
theorem catalan_cast_zmod_three_eq_ite (n : ℕ) :
    (catalan n : ZMod 3) =
      if IsShiftedTernaryZeroOne (n + 1) then
        (-1 : ZMod 3) ^ shiftedTernaryOneCount (n + 1)
      else 0 := by
  rw [catalan_cast_zmod_three_eq_centralBinom_div_three, centralBinom_cast_zmod_three,
    shiftedTernaryOneCount_eq_count_div_three]
  simp [isShiftedTernaryZeroOne_iff_div_three]

/-- Value of `catalan n` in `ZMod 3` when `n + 1` satisfies `IsShiftedTernaryZeroOne`. -/
theorem catalan_cast_zmod_three_of_isShiftedTernaryZeroOne {n : ℕ}
    (hn : IsShiftedTernaryZeroOne (n + 1)) :
    (catalan n : ZMod 3) = (-1 : ZMod 3) ^ shiftedTernaryOneCount (n + 1) := by
  simp [catalan_cast_zmod_three_eq_ite, hn]

/-- Integer congruence modulo `3` for `catalan n` when `n + 1` satisfies
`IsShiftedTernaryZeroOne`. -/
theorem catalan_int_modEq_three_of_isShiftedTernaryZeroOne {n : ℕ}
    (hn : IsShiftedTernaryZeroOne (n + 1)) :
    (catalan n : ℤ) ≡ (-1 : ℤ) ^ shiftedTernaryOneCount (n + 1) [ZMOD 3] := by
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, ← ZMod.intCast_eq_intCast_iff]
  simpa using catalan_cast_zmod_three_of_isShiftedTernaryZeroOne hn

/-- Full Deutsch--Sagan integer congruence modulo `3` for `catalan n`. -/
theorem catalan_int_modEq_three_ite (n : ℕ) :
    (catalan n : ℤ) ≡
      (if IsShiftedTernaryZeroOne (n + 1) then
        (-1 : ℤ) ^ shiftedTernaryOneCount (n + 1)
      else 0) [ZMOD 3] := by
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, ← ZMod.intCast_eq_intCast_iff]
  have h := catalan_cast_zmod_three_eq_ite n
  split_ifs at h ⊢ <;> simpa using h

/-- Exact divisibility criterion for Catalan numbers by `3`:
`3 ∣ catalan n` if and only if `n + 1` fails `IsShiftedTernaryZeroOne`. -/
theorem three_dvd_catalan_iff (n : ℕ) :
    3 ∣ catalan n ↔ ¬ IsShiftedTernaryZeroOne (n + 1) := by
  rw [← ZMod.natCast_eq_zero_iff, catalan_cast_zmod_three_eq_ite]
  by_cases hn : IsShiftedTernaryZeroOne (n + 1)
  · simp only [hn, ↓reduceIte, not_true_eq_false, iff_false]
    rcases neg_one_pow_eq_or (ZMod 3) (shiftedTernaryOneCount (n + 1)) with h | h <;>
      rw [h] <;> decide
  · simp [hn]

/-- Exact congruence-to-zero characterization for Catalan numbers modulo `3`. -/
theorem catalan_modEq_three_zero_iff (n : ℕ) :
    catalan n ≡ 0 [MOD 3] ↔ ¬ IsShiftedTernaryZeroOne (n + 1) := by
  rw [Nat.modEq_zero_iff_dvd, three_dvd_catalan_iff]

/-- Concrete divisibility witness: `3 ∣ catalan 5` since `5 + 1 = 6` has a digit `2` above the
units place in base `3`. -/
theorem three_dvd_catalan_five : 3 ∣ catalan 5 :=
  (three_dvd_catalan_iff 5).mpr not_isShiftedTernaryZeroOne_six

/-- Concrete non-divisibility witness: `¬ 3 ∣ catalan 12` since `12 + 1 = 13` satisfies
`IsShiftedTernaryZeroOne`. -/
theorem not_three_dvd_catalan_twelve : ¬ 3 ∣ catalan 12 := by
  rw [three_dvd_catalan_iff, not_not]
  exact isShiftedTernaryZeroOne_thirteen

end Nat
