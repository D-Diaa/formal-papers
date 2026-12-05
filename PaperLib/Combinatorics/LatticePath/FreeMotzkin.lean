module

public import PaperLib.Combinatorics.Enumerative.UpperLatticePath
public import PaperLib.Combinatorics.LatticePath.Motzkin
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Free Motzkin Paths, Prefix/Suffix Restrictions, and Signed Binomial Counts

This module develops unconstrained ("free") Motzkin paths in $\mathbb{N} \times \mathbb{Z}$
built on `Combinatorics.MotzkinStep`, together with prefix/suffix restriction predicates,
step-peeling and height-function bijections, totalized integer-indexed binomial and multinomial
coefficients, and closed-form enumerations:

1. **Step height changes and free Motzkin paths**: `Combinatorics.MotzkinStep.dy`,
   `Combinatorics.MotzkinStep.ofDy?`, `Combinatorics.freeMotzkinEndHeight`, and
   `Combinatorics.FreeMotzkinPath` with constructive `DecidableEq`, `Fintype`, `height`,
   reversal involutions (`reverse`, `reverseNeg`), step-peeling (`consEquiv`, `snocEquiv`), and
   valid height-profile equivalence (`equivHeightFun`).
2. **Prefix/suffix restricted paths**: `Combinatorics.FreeMotzkinPath.IsRestricted` and
   `Combinatorics.FreeMotzkinPath.Restricted`, including reversal symmetry (`reverseEquiv`) and
   first/last step-peeling equivalences.
3. **Totalized signed binomial/multinomial coefficients and enumeration**: `Int.chooseZ` and
   `Int.multinomialZ`, the exact step-count fiber formula
   `Combinatorics.FreeMotzkinPath.card_filter_count_up_eq_multinomialZ`, full enumeration
   `Combinatorics.FreeMotzkinPath.card_eq_sum_multinomialZ`, and closed-form counts for
   prefix/suffix-restricted free Motzkin paths of type `(a + b, -b)`.

## Main declarations

- `Combinatorics.MotzkinStep.dy`, `Combinatorics.MotzkinStep.ofDy?`,
  `Combinatorics.freeMotzkinEndHeight`, `Combinatorics.FreeMotzkinPath`,
  `Combinatorics.FreeMotzkinPath.height`, `Combinatorics.FreeMotzkinPath.equivHeightFun`.
- `Combinatorics.FreeMotzkinPath.IsRestricted`, `Combinatorics.FreeMotzkinPath.Restricted`,
  `Combinatorics.FreeMotzkinPath.Restricted.reverseEquiv`.
- `Int.chooseZ`, `Int.multinomialZ`,
  `Combinatorics.FreeMotzkinPath.card_eq_sum_multinomialZ`,
  `Combinatorics.FreeMotzkinPath.Restricted.card_prefix_up_eq_sum_multinomialZ`,
  `Combinatorics.FreeMotzkinPath.Restricted.card_prefix_up_suffix_down_eq_sum_chooseZ`,
  `Combinatorics.FreeMotzkinPath.Restricted.card_prefix_up_suffix_up_eq_sum_chooseZ`.
-/

public section

open scoped Finset

/-! ### Totalized integer-indexed binomial and trinomial coefficients -/

namespace Int

/-- Totalized integer-indexed binomial coefficient $\binom{n}{k}$, returning
`n.toNat.choose k.toNat` when `0 ≤ n`, `0 ≤ k`, and `k ≤ n`, and `0` otherwise. -/
def chooseZ (n k : ℤ) : ℕ :=
  if 0 ≤ n then n.toNat.chooseInt k else 0

/-- Definitional formula for `Int.chooseZ`. -/
theorem chooseZ_def (n k : ℤ) : chooseZ n k = if 0 ≤ n then n.toNat.chooseInt k else 0 := (rfl)

/-- Evaluation of `Int.chooseZ` as a guarded natural binomial coefficient. -/
theorem chooseZ_eq_ite (n k : ℤ) :
    chooseZ n k = if 0 ≤ n ∧ 0 ≤ k ∧ k ≤ n then n.toNat.choose k.toNat else 0 := by
  rw [chooseZ_def]
  by_cases hn : 0 ≤ n
  · rw [ite_eq_left hn]
    by_cases hk : 0 ≤ k ∧ k ≤ n
    · rw [ite_eq_left ⟨hn, hk⟩]
      conv_lhs =>
        arg 2
        rw [← Int.toNat_of_nonneg hk.1]
      exact Nat.chooseInt_natCast n.toNat k.toNat
    · rw [ite_eq_right (fun h ↦ hk ⟨h.2.1, h.2.2⟩)]
      rcases lt_or_ge k 0 with hk0 | hk0
      · exact Nat.chooseInt_of_neg _ hk0
      · exact Nat.chooseInt_of_gt _ (by omega)
  · rw [ite_eq_right hn, ite_eq_right (fun h ↦ hn h.1)]

@[simp, grind =]
theorem chooseZ_natCast (n k : ℕ) : chooseZ (n : ℤ) (k : ℤ) = n.choose k := by
  simp [chooseZ_def]

/-- `Int.chooseZ n k` vanishes whenever `n < 0`. -/
@[simp]
theorem chooseZ_of_neg_left {n : ℤ} (hn : n < 0) (k : ℤ) : chooseZ n k = 0 := by
  simp [chooseZ_def, not_le.mpr hn]

/-- `Int.chooseZ n k` vanishes whenever `k < 0`. -/
@[simp]
theorem chooseZ_of_neg_right (n : ℤ) {k : ℤ} (hk : k < 0) : chooseZ n k = 0 := by
  simp [chooseZ_eq_ite, not_le.mpr hk]

/-- `Int.chooseZ n k` vanishes whenever `n < k`. -/
theorem chooseZ_of_lt {n k : ℤ} (h : n < k) : chooseZ n k = 0 := by
  rw [chooseZ_eq_ite]
  split_ifs with hcond
  · omega
  · rfl

@[simp, grind =]
theorem chooseZ_zero_right {n : ℤ} (hn : 0 ≤ n) : chooseZ n 0 = 1 := by
  rw [chooseZ_def, ite_eq_left hn, Nat.chooseInt_zero_right]

@[simp, grind =]
theorem chooseZ_self {n : ℤ} (hn : 0 ≤ n) : chooseZ n n = 1 := by
  rw [chooseZ_def, ite_eq_left hn]
  conv_lhs => rhs; rw [← Int.toNat_of_nonneg hn]
  exact Nat.chooseInt_self n.toNat

/-- `Int.chooseZ 0 k = 1` iff `k = 0`. -/
theorem chooseZ_zero_left (k : ℤ) : chooseZ 0 k = if k = 0 then 1 else 0 := by
  simp [chooseZ_def, Nat.chooseInt_zero_left]

/-- Unconditional Pascal recurrence for `Int.chooseZ` when `0 ≤ n`. -/
theorem chooseZ_succ {n : ℤ} (hn : 0 ≤ n) (k : ℤ) :
    chooseZ (n + 1) k = chooseZ n k + chooseZ n (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
  rw [chooseZ_def, ite_eq_left (by omega), chooseZ_def, ite_eq_left hn, chooseZ_def,
    ite_eq_left hn]
  have hto : ((m : ℤ) + 1).toNat = m + 1 := by omega
  rw [hto, Int.toNat_natCast, Nat.chooseInt_succ]

/-- Symmetry $\binom{n}{n - k} = \binom{n}{k}$ for all `n, k : ℤ`. -/
theorem chooseZ_symm (n k : ℤ) : chooseZ n (n - k) = chooseZ n k := by
  by_cases hn : 0 ≤ n
  · rw [chooseZ_def, ite_eq_left hn, chooseZ_def, ite_eq_left hn]
    conv_lhs =>
      arg 2
      rw [← Int.toNat_of_nonneg hn]
    exact Nat.chooseInt_symm n.toNat k
  · rw [chooseZ_of_neg_left (not_le.mp hn), chooseZ_of_neg_left (not_le.mp hn)]

/-- Totalized integer-indexed trinomial coefficient $\binom{n}{a, b, c}$, equal to
`Nat.multinomial Finset.univ ![a.toNat, b.toNat, c.toNat]` when `0 ≤ n`, `0 ≤ a`, `0 ≤ b`, `0 ≤ c`,
and `a + b + c = n`, and `0` otherwise. -/
def multinomialZ (n a b c : ℤ) : ℕ :=
  if 0 ≤ n ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = n then
    Nat.multinomial Finset.univ ![a.toNat, b.toNat, c.toNat]
  else 0

/-- Definitional formula for `Int.multinomialZ`. -/
theorem multinomialZ_def (n a b c : ℤ) :
    multinomialZ n a b c =
      if 0 ≤ n ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = n then
        Nat.multinomial Finset.univ ![a.toNat, b.toNat, c.toNat]
      else 0 := (rfl)

private theorem multinomial_fin_three (a b c : ℕ) :
    Nat.multinomial Finset.univ ![a, b, c] = (a + b + c).choose a * (b + c).choose b := by
  have hsum : ∑ i : Fin 3, ![a, b, c] i = a + b + c := by
    simp [Fin.sum_univ_three, add_assoc]
  have hprod : ∏ i : Fin 3, (![a, b, c] i).factorial =
      a.factorial * b.factorial * c.factorial := by
    simp [Fin.prod_univ_three, mul_assoc]
  rw [Nat.multinomial, hsum, hprod]
  have hfac1 : (a + (b + c)).choose a * a.factorial * (b + c).factorial =
      (a + b + c).factorial := by
    have h := Nat.add_choose_mul_factorial_mul_factorial (b + c) a
    rw [add_comm (b + c) a, mul_right_comm] at h
    conv_rhs at h => rw [← add_assoc]
    exact h
  have hfac2 : (b + c).choose b * b.factorial * c.factorial = (b + c).factorial := by
    have h := Nat.add_choose_mul_factorial_mul_factorial c b
    rwa [add_comm c b, mul_right_comm] at h
  have hpos : 0 < a.factorial * b.factorial * c.factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  have hdiv : ((a + b + c).factorial / (a.factorial * b.factorial * c.factorial)) *
      (a.factorial * b.factorial * c.factorial) = (a + b + c).factorial := by
    refine Nat.div_mul_cancel ?_
    calc a.factorial * b.factorial * c.factorial ∣
          a.factorial * ((b + c).choose b * b.factorial * c.factorial) := by
          refine ⟨(b + c).choose b, ?_⟩; ring
      _ = a.factorial * (b + c).factorial := by rw [hfac2]
      _ ∣ (a + (b + c)).choose a * a.factorial * (b + c).factorial := by
          refine ⟨(a + (b + c)).choose a, ?_⟩; ring
      _ = (a + b + c).factorial := hfac1
  calc ((a + b + c).factorial / (a.factorial * b.factorial * c.factorial)) *
        (a.factorial * b.factorial * c.factorial) = (a + b + c).factorial := hdiv
    _ = (a + (b + c)).choose a * a.factorial * (b + c).factorial := hfac1.symm
    _ = (a + (b + c)).choose a * a.factorial *
          ((b + c).choose b * b.factorial * c.factorial) := by rw [hfac2]
    _ = ((a + b + c).choose a * (b + c).choose b) *
          (a.factorial * b.factorial * c.factorial) := by rw [add_assoc]; ring

/-- Natural-number evaluation of `Int.multinomialZ` into nested binomial coefficients. -/
theorem multinomialZ_natCast (a b c : ℕ) :
    multinomialZ ((a + b + c : ℕ) : ℤ) a b c = (a + b + c).choose a * (b + c).choose b := by
  rw [multinomialZ_def, ite_eq_left (by omega)]
  simp only [Int.toNat_natCast]
  exact multinomial_fin_three a b c

/-- Evaluation of `Int.multinomialZ` when any parameter is out of range returns `0`. -/
theorem multinomialZ_eq_zero_of_not {n a b c : ℤ}
    (h : ¬ (0 ≤ n ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = n)) :
    multinomialZ n a b c = 0 := by
  rw [multinomialZ_def, ite_eq_right h]

/-- Expresses `Int.multinomialZ n a b c` as `Int.chooseZ n a * Int.chooseZ (n - a) b` whenever
`a + b + c = n` and `0 ≤ c`. -/
theorem multinomialZ_eq_chooseZ_mul {n a b c : ℤ} (hsum : a + b + c = n) (hc : 0 ≤ c) :
    multinomialZ n a b c = chooseZ n a * chooseZ (n - a) b := by
  by_cases h : 0 ≤ n ∧ 0 ≤ a ∧ 0 ≤ b
  · obtain ⟨hn, ha, hb⟩ := h
    obtain ⟨u, rfl⟩ : ∃ u : ℕ, a = u := ⟨a.toNat, (Int.toNat_of_nonneg ha).symm⟩
    obtain ⟨v, rfl⟩ : ∃ v : ℕ, b = v := ⟨b.toNat, (Int.toNat_of_nonneg hb).symm⟩
    obtain ⟨w, rfl⟩ : ∃ w : ℕ, c = w := ⟨c.toNat, (Int.toNat_of_nonneg hc).symm⟩
    have hn_eq : n = ((u + v + w : ℕ) : ℤ) := by omega
    rw [hn_eq]
    have hna : ((u + v + w : ℕ) : ℤ) - (u : ℤ) = ((v + w : ℕ) : ℤ) := by omega
    rw [hna, multinomialZ_natCast, chooseZ_natCast, chooseZ_natCast]
  · rw [multinomialZ_eq_zero_of_not (fun ⟨hn, ha, hb, _⟩ ↦ h ⟨hn, ha, hb⟩)]
    rcases lt_or_ge n 0 with hn | hn
    · rw [chooseZ_of_neg_left hn, zero_mul]
    · rcases lt_or_ge a 0 with ha | ha
      · rw [chooseZ_of_neg_right _ ha, zero_mul]
      · have hb : b < 0 := by
          by_contra! hb0
          exact h ⟨hn, ha, hb0⟩
        rw [chooseZ_of_neg_right _ hb, mul_zero]

/-- Symmetry of the second and third arguments of `Int.multinomialZ`. -/
theorem multinomialZ_swap_bc (n a b c : ℤ) :
    multinomialZ n a b c = multinomialZ n a c b := by
  by_cases h : 0 ≤ n ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = n
  · obtain ⟨hn, ha, hb, hc, hsum⟩ := h
    have hsum' : a + c + b = n := by omega
    rw [multinomialZ_eq_chooseZ_mul hsum hc, multinomialZ_eq_chooseZ_mul hsum' hb]
    congr 1
    rw [← chooseZ_symm (n - a) b, show n - a - b = c by omega]
  · have h' : ¬ (0 ≤ n ∧ 0 ≤ a ∧ 0 ≤ c ∧ 0 ≤ b ∧ a + c + b = n) := fun ⟨hn, ha, hc, hb, hsum⟩ ↦
      h ⟨hn, ha, hb, hc, by omega⟩
    rw [multinomialZ_eq_zero_of_not h, multinomialZ_eq_zero_of_not h']

end Int

/-! ### Free Motzkin step heights and paths -/

namespace Combinatorics

namespace MotzkinStep

/-- Vertical step displacement in `ℤ`: `+1` for `.up`, `0` for `.level`, and `-1` for `.down`. -/
def dy : MotzkinStep → ℤ
  | .up => 1
  | .level => 0
  | .down => -1

@[simp, grind =] theorem dy_up : dy .up = 1 := (rfl)

@[simp, grind =] theorem dy_level : dy .level = 0 := (rfl)

@[simp, grind =] theorem dy_down : dy .down = -1 := (rfl)

@[simp, grind =]
theorem dy_reverse (s : MotzkinStep) : s.reverse.dy = -s.dy := by
  cases s <;> decide

/-- Every `MotzkinStep` has vertical displacement in `{-1, 0, 1}`. -/
theorem dy_mem_finset (s : MotzkinStep) : s.dy ∈ ({-1, 0, 1} : Finset ℤ) := by
  cases s <;> decide

@[simp]
theorem dy_eq_one_iff {s : MotzkinStep} : s.dy = 1 ↔ s = .up := by
  cases s <;> simp [dy]

@[simp]
theorem dy_eq_zero_iff {s : MotzkinStep} : s.dy = 0 ↔ s = .level := by
  cases s <;> simp [dy]

@[simp]
theorem dy_eq_neg_one_iff {s : MotzkinStep} : s.dy = -1 ↔ s = .down := by
  cases s <;> simp [dy]

/-- Partial inverse of `MotzkinStep.dy`, mapping `1 ↦ some .up`, `0 ↦ some .level`,
`-1 ↦ some .down`, and all other integers to `none`. -/
def ofDy? (z : ℤ) : Option MotzkinStep :=
  if z = 1 then some .up
  else if z = 0 then some .level
  else if z = -1 then some .down
  else none

@[simp, grind =] theorem ofDy?_one : ofDy? 1 = some .up := (rfl)

@[simp, grind =] theorem ofDy?_zero : ofDy? 0 = some .level := (rfl)

@[simp, grind =] theorem ofDy?_neg_one : ofDy? (-1) = some .down := (rfl)

@[simp, grind =]
theorem ofDy?_dy (s : MotzkinStep) : ofDy? s.dy = some s := by
  cases s <;> decide

/-- Unwrapping `ofDy?` on an element of `{-1, 0, 1}` recovers `dy`. -/
theorem dy_ofDy?_of_mem {z : ℤ} (hz : z ∈ ({-1, 0, 1} : Finset ℤ)) :
    ∃ s : MotzkinStep, ofDy? z = some s ∧ s.dy = z := by
  rcases Finset.mem_insert.mp hz with rfl | hz1
  · exact ⟨.down, rfl, rfl⟩
  · rcases Finset.mem_insert.mp hz1 with rfl | hz2
    · exact ⟨.level, rfl, rfl⟩
    · rw [Finset.mem_singleton.mp hz2]
      exact ⟨.up, rfl, rfl⟩

end MotzkinStep

/-- Total vertical displacement of a sequence of Motzkin steps. -/
def freeMotzkinEndHeight (steps : List MotzkinStep) : ℤ :=
  (steps.map MotzkinStep.dy).sum

/-- Definitional formula for `freeMotzkinEndHeight`. -/
theorem freeMotzkinEndHeight_def (steps : List MotzkinStep) :
    freeMotzkinEndHeight steps = (steps.map MotzkinStep.dy).sum := (rfl)

@[simp, grind =]
theorem freeMotzkinEndHeight_nil : freeMotzkinEndHeight [] = 0 := (rfl)

/-- Vertical displacement of a single-step list. -/
@[grind =]
theorem freeMotzkinEndHeight_singleton (s : MotzkinStep) :
    freeMotzkinEndHeight [s] = s.dy := by
  simp [freeMotzkinEndHeight_def]

@[simp, grind =]
theorem freeMotzkinEndHeight_cons (s : MotzkinStep) (steps : List MotzkinStep) :
    freeMotzkinEndHeight (s :: steps) = s.dy + freeMotzkinEndHeight steps := by
  simp [freeMotzkinEndHeight_def]

@[simp, grind =]
theorem freeMotzkinEndHeight_append (s₁ s₂ : List MotzkinStep) :
    freeMotzkinEndHeight (s₁ ++ s₂) = freeMotzkinEndHeight s₁ + freeMotzkinEndHeight s₂ := by
  simp [freeMotzkinEndHeight_def]

@[simp, grind =]
theorem freeMotzkinEndHeight_reverse (steps : List MotzkinStep) :
    freeMotzkinEndHeight steps.reverse = freeMotzkinEndHeight steps := by
  simp [freeMotzkinEndHeight_def, List.map_reverse]

@[simp, grind =]
theorem freeMotzkinEndHeight_map_reverse (steps : List MotzkinStep) :
    freeMotzkinEndHeight (steps.map MotzkinStep.reverse) = -freeMotzkinEndHeight steps := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons, freeMotzkinEndHeight_cons, MotzkinStep.dy_reverse, ih]
    ring

/-- The net height change equals the number of up-steps minus the number of down-steps. -/
theorem freeMotzkinEndHeight_eq_count_up_sub_count_down (steps : List MotzkinStep) :
    freeMotzkinEndHeight steps = (steps.count .up : ℤ) - (steps.count .down : ℤ) := by
  induction steps with
  | nil => simp
  | cons s rest ih =>
    cases s with
    | up => simp [freeMotzkinEndHeight_cons, ih]; omega
    | level => simp [freeMotzkinEndHeight_cons, ih]
    | down => simp [freeMotzkinEndHeight_cons, ih]; omega

/-- For any list of Motzkin steps, the step counts partition the total length. -/
theorem sum_count_motzkinStep (steps : List MotzkinStep) :
    steps.count .up + steps.count .down + steps.count .level = steps.length := by
  induction steps with
  | nil => simp
  | cons s rest ih =>
    cases s <;> simp <;> omega

/-- A **free Motzkin path** of type `(s, t)` is a lattice path from `(0, 0)` to `(s, t)` in
$\mathbb{N} \times \mathbb{Z}$ consisting of up `(1, 1)`, level `(1, 0)`, and down `(1, -1)`
steps, with no nonnegativity restriction on intermediate heights. -/
@[ext]
structure FreeMotzkinPath (s : ℕ) (t : ℤ) where
  /-- Sequence of elementary steps along the path. -/
  steps : List MotzkinStep
  /-- Total number of steps equals `s`. -/
  length_eq : steps.length = s
  /-- Net vertical displacement equals `t`. -/
  endHeight_eq : freeMotzkinEndHeight steps = t

namespace FreeMotzkinPath

theorem steps_injective {s : ℕ} {t : ℤ} :
    Function.Injective (steps : FreeMotzkinPath s t → List MotzkinStep) := fun P Q h ↦ by
  ext1; exact h

instance instDecidableEq (s : ℕ) (t : ℤ) : DecidableEq (FreeMotzkinPath s t) :=
  steps_injective.decidableEq

private theorem heq_of_steps_eq {s : ℕ} {t₁ t₂ : ℤ} (ht : t₁ = t₂)
    {P : FreeMotzkinPath s t₁} {Q : FreeMotzkinPath s t₂} (hs : P.steps = Q.steps) :
    P ≍ Q := by
  subst ht
  exact heq_of_eq (by ext1; exact hs)

/-- Equivalence between `FreeMotzkinPath s t` and finite sequences `Fin s → MotzkinStep`
summing to `t`. -/
def equivFinFun (s : ℕ) (t : ℤ) :
    FreeMotzkinPath s t ≃ {v : Fin s → MotzkinStep // freeMotzkinEndHeight (List.ofFn v) = t} where
  toFun P := ⟨fun i ↦ P.steps[i.1]'(by rw [P.length_eq]; exact i.2), by
    have hof : List.ofFn (fun i : Fin s ↦ P.steps[i.1]'(by rw [P.length_eq]; exact i.2)) =
        P.steps := by
      refine List.ext_getElem (by rw [List.length_ofFn, P.length_eq]) fun i h1 h2 ↦ ?_
      simp
    rw [hof]
    exact P.endHeight_eq⟩
  invFun v := ⟨List.ofFn v.1, List.length_ofFn, v.2⟩
  left_inv P := by
    ext1
    refine List.ext_getElem (by rw [List.length_ofFn, P.length_eq]) fun i h1 h2 ↦ ?_
    simp
  right_inv v := by
    ext i
    simp

instance instFintype (s : ℕ) (t : ℤ) : Fintype (FreeMotzkinPath s t) :=
  Fintype.ofEquiv _ (equivFinFun s t).symm

/-- Height of a `FreeMotzkinPath` after the first `k` steps. -/
def height {s : ℕ} {t : ℤ} (P : FreeMotzkinPath s t) (k : ℕ) : ℤ :=
  freeMotzkinEndHeight (P.steps.take k)

@[simp, grind =]
theorem height_zero {s : ℕ} {t : ℤ} (P : FreeMotzkinPath s t) : P.height 0 = 0 := by
  simp [height]

theorem height_of_le {s : ℕ} {t : ℤ} (P : FreeMotzkinPath s t) {k : ℕ} (hk : s ≤ k) :
    P.height k = t := by
  rw [height, List.take_of_length_le (by rw [P.length_eq]; exact hk), P.endHeight_eq]

@[simp, grind =]
theorem height_length {s : ℕ} {t : ℤ} (P : FreeMotzkinPath s t) : P.height s = t :=
  P.height_of_le le_rfl

/-- Successive heights differ by the `k`-th step's vertical displacement. -/
theorem height_succ {s : ℕ} {t : ℤ} (P : FreeMotzkinPath s t) {k : ℕ} (hk : k < s) :
    P.height (k + 1) = P.height k + (P.steps[k]'(by rw [P.length_eq]; exact hk)).dy := by
  have hlt : k < P.steps.length := by rw [P.length_eq]; exact hk
  rw [height, height, List.take_succ_eq_append_getElem hlt, freeMotzkinEndHeight_append,
    freeMotzkinEndHeight_singleton]

/-- Cast along definitional parameter equalities `s₁ = s₂` and `t₁ = t₂`. -/
def cast {s₁ s₂ : ℕ} {t₁ t₂ : ℤ} (hs : s₁ = s₂) (ht : t₁ = t₂) :
    FreeMotzkinPath s₁ t₁ ≃ FreeMotzkinPath s₂ t₂ where
  toFun P := ⟨P.steps, P.length_eq.trans hs, P.endHeight_eq.trans ht⟩
  invFun Q := ⟨Q.steps, Q.length_eq.trans hs.symm, Q.endHeight_eq.trans ht.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem steps_cast {s₁ s₂ : ℕ} {t₁ t₂ : ℤ} (hs : s₁ = s₂) (ht : t₁ = t₂)
    (P : FreeMotzkinPath s₁ t₁) : (cast hs ht P).steps = P.steps := (rfl)

/-- Path reversal keeping the same step types `(1, 1), (1, 0), (1, -1)` in reverse order. -/
def reverse {s : ℕ} {t : ℤ} (P : FreeMotzkinPath s t) : FreeMotzkinPath s t where
  steps := P.steps.reverse
  length_eq := by rw [List.length_reverse, P.length_eq]
  endHeight_eq := by rw [freeMotzkinEndHeight_reverse, P.endHeight_eq]

@[simp, grind =]
theorem reverse_reverse {s : ℕ} {t : ℤ} (P : FreeMotzkinPath s t) :
    P.reverse.reverse = P := by
  ext1; simp [reverse]

/-- Geometric $180^\circ$ reversal sending `(s, t)` to `(s, -t)` by reversing order and flipping
`.up ↔ .down`. -/
def reverseNeg {s : ℕ} {t : ℤ} (P : FreeMotzkinPath s t) : FreeMotzkinPath s (-t) where
  steps := (P.steps.map MotzkinStep.reverse).reverse
  length_eq := by rw [List.length_reverse, List.length_map, P.length_eq]
  endHeight_eq := by
    rw [freeMotzkinEndHeight_reverse, freeMotzkinEndHeight_map_reverse, P.endHeight_eq]

/-- For length `0` and height `0`, there is a unique free Motzkin path. -/
def zeroZeroEquivUnit : FreeMotzkinPath 0 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨[], rfl, rfl⟩
  left_inv P := by ext1; simp [List.eq_nil_of_length_eq_zero P.length_eq]
  right_inv _ := rfl

/-- When `s = 0` and `t ≠ 0`, `FreeMotzkinPath 0 t` is empty. -/
theorem isEmpty_zero_of_ne_zero {t : ℤ} (ht : t ≠ 0) : IsEmpty (FreeMotzkinPath 0 t) :=
  ⟨fun P ↦ ht (by
    have hnil : P.steps = [] := List.eq_nil_of_length_eq_zero P.length_eq
    have he := P.endHeight_eq
    rw [hnil, freeMotzkinEndHeight_nil] at he
    exact he.symm)⟩

/-- Decomposition of `FreeMotzkinPath (s + 1) t` by peeling off the first step. -/
def consEquiv (s : ℕ) (t : ℤ) :
    FreeMotzkinPath (s + 1) t ≃ Σ st : MotzkinStep, FreeMotzkinPath s (t - st.dy) where
  toFun P :=
    have hne : P.steps ≠ [] := by
      intro h; have hl := P.length_eq; rw [h, List.length_nil] at hl; omega
    let hd := P.steps.head hne
    let tl := P.steps.tail
    ⟨hd, ⟨tl, by
      have hl := P.length_eq
      rw [← List.cons_head_tail hne, List.length_cons] at hl
      change tl.length + 1 = s + 1 at hl
      omega,
      by
        have he := P.endHeight_eq
        rw [← List.cons_head_tail hne, freeMotzkinEndHeight_cons] at he
        change hd.dy + freeMotzkinEndHeight tl = t at he
        omega⟩⟩
  invFun x := ⟨x.1 :: x.2.steps, by simp [x.2.length_eq], by
    simp [x.2.endHeight_eq]⟩
  left_inv P := by
    ext1
    have hne : P.steps ≠ [] := by
      intro h; have hl := P.length_eq; rw [h, List.length_nil] at hl; omega
    exact List.cons_head_tail hne
  right_inv x := by
    rcases x with ⟨st, Q⟩
    refine Sigma.ext rfl (heq_of_steps_eq rfl rfl)

/-- Decomposition of `FreeMotzkinPath (s + 1) t` by peeling off the last step. -/
def snocEquiv (s : ℕ) (t : ℤ) :
    FreeMotzkinPath (s + 1) t ≃ Σ st : MotzkinStep, FreeMotzkinPath s (t - st.dy) where
  toFun P :=
    have hne : P.steps ≠ [] := by
      intro h; have hl := P.length_eq; rw [h, List.length_nil] at hl; omega
    let init := P.steps.dropLast
    let last := P.steps.getLast hne
    ⟨last, ⟨init, by
      have hl := P.steps.length_dropLast
      rw [P.length_eq] at hl
      exact hl,
      by
        have he := P.endHeight_eq
        conv_lhs at he => rw [← List.dropLast_concat_getLast hne]
        rw [freeMotzkinEndHeight_append, freeMotzkinEndHeight_singleton] at he
        change freeMotzkinEndHeight init + last.dy = t at he
        omega⟩⟩
  invFun x := ⟨x.2.steps ++ [x.1], by simp [x.2.length_eq], by
    simp [x.2.endHeight_eq]⟩
  left_inv P := by
    ext1
    have hne : P.steps ≠ [] := by
      intro h; have hl := P.length_eq; rw [h, List.length_nil] at hl; omega
    exact List.dropLast_concat_getLast hne
  right_inv x := by
    rcases x with ⟨st, Q⟩
    refine Sigma.ext (by dsimp only; simp) (heq_of_steps_eq (by simp) (by dsimp only; simp))

/-- Predicate on height sequences `f : Fin (s + 1) → ℤ` corresponding to `FreeMotzkinPath s t`:
`f 0 = 0`, `f s = t`, and consecutive differences belong to `{-1, 0, 1}`. -/
structure IsMotzkinHeightFun {s : ℕ} (t : ℤ) (f : Fin (s + 1) → ℤ) : Prop where
  /-- Initial height vanishes. -/
  zero_eq : f 0 = 0
  /-- Terminal height equals `t`. -/
  end_eq : f ⟨s, Nat.lt_succ_self s⟩ = t
  /-- Successive height differences are valid Motzkin displacements. -/
  step_diff_mem : ∀ i : Fin s, f i.succ - f i.castSucc ∈ ({-1, 0, 1} : Finset ℤ)

/-- Defining equivalence for `IsMotzkinHeightFun`. -/
theorem isMotzkinHeightFun_iff {s : ℕ} {t : ℤ} {f : Fin (s + 1) → ℤ} :
    IsMotzkinHeightFun t f ↔
      f 0 = 0 ∧ f ⟨s, Nat.lt_succ_self s⟩ = t ∧
        ∀ i : Fin s, f i.succ - f i.castSucc ∈ ({-1, 0, 1} : Finset ℤ) :=
  ⟨fun h ↦ ⟨h.zero_eq, h.end_eq, h.step_diff_mem⟩, fun ⟨h0, h1, h2⟩ ↦ ⟨h0, h1, h2⟩⟩

private theorem sum_ofFn_diff_fin {s : ℕ} (f : Fin (s + 1) → ℤ) :
    (∑ i : Fin s, (f i.succ - f i.castSucc)) = f ⟨s, Nat.lt_succ_self s⟩ - f 0 := by
  induction s with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have h0 : (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 := rfl
    rw [h0, sub_self]
  | succ s ih =>
    rw [Fin.sum_univ_castSucc]
    have ih' := ih (fun i ↦ f i.castSucc)
    have hsum2 : (∑ i : Fin s, (f i.castSucc.succ - f i.castSucc.castSucc)) =
        f ⟨s, Nat.lt_succ_of_lt (Nat.lt_succ_self s)⟩ - f 0 := by
      simpa using ih'
    rw [hsum2]
    have hlast1 : f (Fin.last s).succ = f ⟨s + 1, Nat.lt_succ_self (s + 1)⟩ := rfl
    have hlast2 : f (Fin.last s).castSucc = f ⟨s, Nat.lt_succ_of_lt (Nat.lt_succ_self s)⟩ := rfl
    rw [hlast1, hlast2]
    ring

/-- Explicit bijection between `FreeMotzkinPath s t` and Motzkin height functions on
`Fin (s + 1)`. -/
def equivHeightFun (s : ℕ) (t : ℤ) :
    FreeMotzkinPath s t ≃ {f : Fin (s + 1) → ℤ // IsMotzkinHeightFun t f} where
  toFun P := ⟨fun i ↦ P.height i.1,
    ⟨P.height_zero,
    P.height_length,
    fun i ↦ by
      have hs := P.height_succ i.2
      have hdiff : P.height i.succ - P.height i.castSucc =
          (P.steps[i.1]'(by rw [P.length_eq]; exact i.2)).dy := by
        change P.height (i.1 + 1) - P.height i.1 = _
        omega
      rw [hdiff]
      exact MotzkinStep.dy_mem_finset _⟩⟩
  invFun f :=
    let stepFn : Fin s → MotzkinStep := fun i ↦
      (MotzkinStep.ofDy? (f.1 i.succ - f.1 i.castSucc)).getD .level
    have hstep : ∀ i : Fin s, (stepFn i).dy = f.1 i.succ - f.1 i.castSucc := fun i ↦ by
      obtain ⟨st, hst, hdy⟩ := MotzkinStep.dy_ofDy?_of_mem (f.2.step_diff_mem i)
      dsimp only [stepFn]
      rw [hst, Option.getD_some, hdy]
    ⟨List.ofFn stepFn, List.length_ofFn, by
      rw [freeMotzkinEndHeight_def, List.map_ofFn, List.sum_ofFn]
      simp only [Function.comp_def, hstep]
      rw [sum_ofFn_diff_fin, f.2.zero_eq, f.2.end_eq, sub_zero]⟩
  left_inv P := by
    ext1
    refine List.ext_getElem (by rw [List.length_ofFn, P.length_eq]) fun i h1 h2 ↦ ?_
    simp only [List.getElem_ofFn]
    have hs := P.height_succ (show i < s by rw [← P.length_eq]; exact h2)
    have hdiff : P.height (i + 1) - P.height i = (P.steps[i]'h2).dy := by omega
    change (MotzkinStep.ofDy? (P.height (i + 1) - P.height i)).getD .level = P.steps[i]'h2
    rw [hdiff, MotzkinStep.ofDy?_dy, Option.getD_some]
  right_inv f := by
    ext i
    let P : FreeMotzkinPath s t :=
      ⟨List.ofFn fun i : Fin s ↦ (MotzkinStep.ofDy? (f.1 i.succ - f.1 i.castSucc)).getD .level,
        List.length_ofFn, by
          rw [freeMotzkinEndHeight_def, List.map_ofFn, List.sum_ofFn]
          have hstep : ∀ i : Fin s,
              ((MotzkinStep.ofDy? (f.1 i.succ - f.1 i.castSucc)).getD .level).dy =
                f.1 i.succ - f.1 i.castSucc := fun i ↦ by
            obtain ⟨st, hst, hdy⟩ := MotzkinStep.dy_ofDy?_of_mem (f.2.step_diff_mem i)
            rw [hst, Option.getD_some, hdy]
          simp only [Function.comp_def, hstep]
          rw [sum_ofFn_diff_fin, f.2.zero_eq, f.2.end_eq, sub_zero]⟩
    change P.height i.1 = f.1 i
    rcases i with ⟨k, hk⟩
    induction k with
    | zero =>
      rw [P.height_zero]
      exact f.2.zero_eq.symm
    | succ k ih =>
      have hk' : k < s := by omega
      rw [P.height_succ hk', ih (by omega)]
      obtain ⟨st, hst, hdy⟩ := MotzkinStep.dy_ofDy?_of_mem (f.2.step_diff_mem ⟨k, hk'⟩)
      have hget : P.steps[k]'(by rw [P.length_eq]; exact hk') = st := by
        simp only [P, List.getElem_ofFn]
        rw [hst, Option.getD_some]
      rw [hget, hdy]
      change f.1 ⟨k, by omega⟩ + (f.1 ⟨k + 1, hk⟩ - f.1 ⟨k, by omega⟩) = f.1 ⟨k + 1, hk⟩
      omega

@[simp, grind =]
theorem equivHeightFun_apply {s : ℕ} {t : ℤ} (P : FreeMotzkinPath s t) (i : Fin (s + 1)) :
    (equivHeightFun s t P).1 i = P.height i.1 := (rfl)

/-! ### Prefix and suffix restricted free Motzkin paths -/

/-- A free Motzkin path `P` is `(A, B)`-restricted if no word in `A` is a prefix of `P.steps`
and no word in `B` is a suffix of `P.steps`. -/
def IsRestricted {s : ℕ} {t : ℤ} (A B : Finset (List MotzkinStep))
    (P : FreeMotzkinPath s t) : Prop :=
  (∀ a ∈ A, ¬ (a <+: P.steps)) ∧ (∀ b ∈ B, ¬ (b <:+ P.steps))

@[simp, grind =]
theorem isRestricted_iff {s : ℕ} {t : ℤ} {A B : Finset (List MotzkinStep)}
    {P : FreeMotzkinPath s t} :
    P.IsRestricted A B ↔ (∀ a ∈ A, ¬ (a <+: P.steps)) ∧ (∀ b ∈ B, ¬ (b <:+ P.steps)) :=
  (Iff.rfl)

instance instDecidablePredIsRestricted {s : ℕ} {t : ℤ} (A B : Finset (List MotzkinStep)) :
    DecidablePred (IsRestricted (s := s) (t := t) A B) := fun P ↦
  inferInstanceAs (Decidable ((∀ a ∈ A, ¬ (a <+: P.steps)) ∧ (∀ b ∈ B, ¬ (b <:+ P.steps))))

/-- Subtype of `(A, B)`-restricted free Motzkin paths of type `(s, t)`. -/
abbrev Restricted (s : ℕ) (t : ℤ) (A B : Finset (List MotzkinStep)) : Type :=
  {P : FreeMotzkinPath s t // P.IsRestricted A B}

namespace Restricted

/-- Unrestricted paths coincide with `(∅, ∅)`-restricted paths. -/
def equivUnrestricted (s : ℕ) (t : ℤ) :
    Restricted s t ∅ ∅ ≃ FreeMotzkinPath s t where
  toFun P := P.1
  invFun P := ⟨P, by simp⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Cast of restricted paths along parameter equalities. -/
def cast {s₁ s₂ : ℕ} {t₁ t₂ : ℤ} {A B : Finset (List MotzkinStep)} (hs : s₁ = s₂) (ht : t₁ = t₂) :
    Restricted s₁ t₁ A B ≃ Restricted s₂ t₂ A B where
  toFun P := ⟨FreeMotzkinPath.cast hs ht P.1, P.2⟩
  invFun Q := ⟨FreeMotzkinPath.cast hs.symm ht.symm Q.1, Q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem steps_cast {s₁ s₂ : ℕ} {t₁ t₂ : ℤ} {A B : Finset (List MotzkinStep)}
    (hs : s₁ = s₂) (ht : t₁ = t₂) (P : Restricted s₁ t₁ A B) :
    (cast hs ht P).1.steps = P.1.steps := (rfl)

/-- Path reversal swaps reversed prefix and suffix forbidden sets. -/
def reverseEquiv (s : ℕ) (t : ℤ) (A B : Finset (List MotzkinStep)) :
    Restricted s t A B ≃ Restricted s t (B.image List.reverse) (A.image List.reverse) where
  toFun P := ⟨P.1.reverse,
    fun _ hb hpre ↦ by
      obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp hb
      exact P.2.2 b hbB (List.reverse_prefix.mp hpre),
    fun _ ha hsuf ↦ by
      obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp ha
      exact P.2.1 a haA (List.reverse_suffix.mp hsuf)⟩
  invFun Q := ⟨Q.1.reverse,
    fun a ha hpre ↦ Q.2.2 a.reverse (Finset.mem_image_of_mem _ ha) (by
      simpa [reverse] using List.reverse_suffix.mpr hpre),
    fun b hb hsuf ↦ Q.2.1 b.reverse (Finset.mem_image_of_mem _ hb) (by
      simpa [reverse] using List.reverse_prefix.mpr hsuf)⟩
  left_inv P := by ext1; exact P.1.reverse_reverse
  right_inv Q := by ext1; exact Q.1.reverse_reverse

/-- Paths of length `s + 1` with no `.up` prefix (`A = {[.up]}`, `B = ∅`) peel off `.level` or
`.down` as first step into unconstrained paths of length `s`. -/
def consNotUpEquiv (s : ℕ) (t : ℤ) :
    Restricted (s + 1) t {[.up]} ∅ ≃ FreeMotzkinPath s t ⊕ FreeMotzkinPath s (t + 1) where
  toFun P :=
    let x := consEquiv s t P.1
    if h1 : x.1 = .level then
      Sum.inl (FreeMotzkinPath.cast rfl (by simp [h1]) x.2)
    else if h2 : x.1 = .down then
      Sum.inr (FreeMotzkinPath.cast rfl (by simp [h2]) x.2)
    else
      False.elim <| by
        apply P.2.1 [.up] (Finset.mem_singleton_self _)
        have hne : P.1.steps ≠ [] := fun hn ↦ by
          have hl := P.1.length_eq; rw [hn, List.length_nil] at hl; omega
        have hup : P.1.steps.head hne = .up := by
          change x.1 = .up
          cases hx : x.1 with
          | up => rfl
          | level => exact absurd hx h1
          | down => exact absurd hx h2
        refine ⟨P.1.steps.tail, ?_⟩
        simpa [hup] using List.cons_head_tail hne
  invFun y :=
    match y with
    | Sum.inl Q => ⟨(consEquiv s t).symm ⟨.level, FreeMotzkinPath.cast rfl (by simp) Q⟩,
        ⟨fun a ha ⟨tail, ht⟩ ↦ (by
          rw [Finset.mem_singleton.mp ha] at ht
          simp only [consEquiv, Equiv.coe_fn_symm_mk, List.singleton_append] at ht
          cases ht),
        fun _ hb ↦ absurd hb (Finset.notMem_empty _)⟩⟩
    | Sum.inr Q => ⟨(consEquiv s t).symm ⟨.down, FreeMotzkinPath.cast rfl (by simp) Q⟩,
        ⟨fun a ha ⟨tail, ht⟩ ↦ (by
          rw [Finset.mem_singleton.mp ha] at ht
          simp only [consEquiv, Equiv.coe_fn_symm_mk, List.singleton_append] at ht
          cases ht),
        fun _ hb ↦ absurd hb (Finset.notMem_empty _)⟩⟩
  left_inv P := by
    have hne : P.1.steps ≠ [] := fun hn ↦ by
      have hl := P.1.length_eq; rw [hn, List.length_nil] at hl; omega
    ext1; ext1; dsimp only
    by_cases h1 : (consEquiv s t P.1).1 = .level
    · rw [dite_eq_left h1]
      change MotzkinStep.level :: P.1.steps.tail = P.1.steps
      have hhd : P.1.steps.head hne = .level := h1
      simpa [hhd] using List.cons_head_tail hne
    · by_cases h2 : (consEquiv s t P.1).1 = .down
      · rw [dite_eq_right h1, dite_eq_left h2]
        change MotzkinStep.down :: P.1.steps.tail = P.1.steps
        have hhd : P.1.steps.head hne = .down := h2
        simpa [hhd] using List.cons_head_tail hne
      · exfalso
        apply P.2.1 [.up] (Finset.mem_singleton_self _)
        have hup : P.1.steps.head hne = .up := by
          change (consEquiv s t P.1).1 = .up
          cases hx : (consEquiv s t P.1).1 with
          | up => rfl
          | level => exact absurd hx h1
          | down => exact absurd hx h2
        exact ⟨P.1.steps.tail, by simpa [hup] using List.cons_head_tail hne⟩
  right_inv y := by
    rcases y with Q | Q <;> dsimp only
    · have h1 : (consEquiv s t ((consEquiv s t).symm
          ⟨.level, FreeMotzkinPath.cast rfl (by simp) Q⟩)).1 = .level := by
        simp [consEquiv]
      rw [dite_eq_left h1]
      congr 1
    · have h1 : (consEquiv s t ((consEquiv s t).symm
          ⟨.down, FreeMotzkinPath.cast rfl (by simp) Q⟩)).1 ≠ .level := by
        simp [consEquiv]
      have h2 : (consEquiv s t ((consEquiv s t).symm
          ⟨.down, FreeMotzkinPath.cast rfl (by simp) Q⟩)).1 = .down := by
        simp [consEquiv]
      rw [dite_eq_right h1, dite_eq_left h2]
      congr 1

/-- For `1 ≤ s`, `Restricted (s + 1) t {[.up]} {[.down]}` splits by last step `.level` or `.up`. -/
def snocNotDownOfPrefixUpEquiv {s : ℕ} (hs : 1 ≤ s) (t : ℤ) :
    Restricted (s + 1) t {[.up]} {[.down]} ≃
      Restricted s t {[.up]} ∅ ⊕ Restricted s (t - 1) {[.up]} ∅ where
  toFun P :=
    have hne : P.1.steps ≠ [] := fun hn ↦ by
      have hl := P.1.length_eq; rw [hn, List.length_nil] at hl; omega
    let x := snocEquiv s t P.1
    have hpre : ∀ a ∈ ({[.up]} : Finset (List MotzkinStep)), ¬ (a <+: x.2.steps) := by
      intro a ha hlt
      rw [Finset.mem_singleton.mp ha] at hlt
      apply P.2.1 [.up] (Finset.mem_singleton_self _)
      have heq : P.1.steps = x.2.steps ++ [x.1] := (List.dropLast_concat_getLast hne).symm
      rw [heq]
      exact hlt.trans (List.prefix_append _ _)
    if h1 : x.1 = .level then
      Sum.inl ⟨FreeMotzkinPath.cast rfl (by simp [h1]) x.2, ⟨hpre, fun _ hb ↦ by simp at hb⟩⟩
    else if h2 : x.1 = .up then
      Sum.inr ⟨FreeMotzkinPath.cast rfl (by simp [h2]) x.2, ⟨hpre, fun _ hb ↦ by simp at hb⟩⟩
    else
      False.elim <| by
        apply P.2.2 [.down] (Finset.mem_singleton_self _)
        have hdn : x.1 = .down := by
          cases hx : x.1 with
          | up => exact absurd hx h2
          | level => exact absurd hx h1
          | down => rfl
        have heq : P.1.steps = x.2.steps ++ [x.1] := (List.dropLast_concat_getLast hne).symm
        exact ⟨x.2.steps, (congrArg (x.2.steps ++ [·]) hdn.symm).trans heq.symm⟩
  invFun y :=
    let mk := fun (st : MotzkinStep) (hst : st ≠ .down)
        (Q : Restricted s (t - st.dy) {[.up]} ∅) ↦
      have hne : Q.1.steps ≠ [] := fun hn ↦ by
        have hl := Q.1.length_eq; rw [hn, List.length_nil] at hl; omega
      ⟨(snocEquiv s t).symm ⟨st, Q.1⟩,
        ⟨fun a ha ⟨tail, htail⟩ ↦ by
          rw [Finset.mem_singleton.mp ha] at htail
          apply Q.2.1 [.up] (Finset.mem_singleton_self _)
          rcases hQ : Q.1.steps with _ | ⟨q0, qs⟩
          · exact False.elim (hne hQ)
          · simp only [snocEquiv, Equiv.coe_fn_symm_mk, hQ, List.cons_append,
              List.cons.injEq] at htail
            exact ⟨qs, by simp [htail.1]⟩,
        fun b hb ⟨init, hinit⟩ ↦ by
          rw [Finset.mem_singleton.mp hb] at hinit
          simp only [snocEquiv, Equiv.coe_fn_symm_mk] at hinit
          have hrev := congrArg List.reverse hinit
          simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.cons.injEq] at hrev
          exact hst hrev.1.symm⟩⟩
    match y with
    | Sum.inl Q => mk .level (by decide) (cast rfl (by simp) Q)
    | Sum.inr Q => mk .up (by decide) (cast rfl (by simp) Q)
  left_inv P := by
    have hne : P.1.steps ≠ [] := fun hn ↦ by
      have hl := P.1.length_eq; rw [hn, List.length_nil] at hl; omega
    ext1; ext1; dsimp only
    by_cases h1 : (snocEquiv s t P.1).1 = .level
    · rw [dite_eq_left h1]
      change P.1.steps.dropLast ++ [MotzkinStep.level] = P.1.steps
      have hlast : P.1.steps.getLast hne = .level := h1
      simpa [hlast] using List.dropLast_concat_getLast hne
    · by_cases h2 : (snocEquiv s t P.1).1 = .up
      · rw [dite_eq_right h1, dite_eq_left h2]
        change P.1.steps.dropLast ++ [MotzkinStep.up] = P.1.steps
        have hlast : P.1.steps.getLast hne = .up := h2
        simpa [hlast] using List.dropLast_concat_getLast hne
      · exfalso
        apply P.2.2 [.down] (Finset.mem_singleton_self _)
        have hlast : P.1.steps.getLast hne = .down := by
          change (snocEquiv s t P.1).1 = .down
          cases hx : (snocEquiv s t P.1).1 with
          | up => exact absurd hx h2
          | level => exact absurd hx h1
          | down => rfl
        exact ⟨P.1.steps.dropLast, by simpa [hlast] using List.dropLast_concat_getLast hne⟩
  right_inv y := by
    rcases y with Q | Q <;> dsimp only
    · have h1 : (snocEquiv s t ((snocEquiv s t).symm
          ⟨.level, (cast rfl (by simp) Q).1⟩)).1 = .level := by
        simp [snocEquiv]
      rw [dite_eq_left h1]
      congr 1; ext1; ext1; simp [snocEquiv]; rfl
    · have h1 : (snocEquiv s t ((snocEquiv s t).symm
          ⟨.up, (cast rfl (by simp) Q).1⟩)).1 ≠ .level := by
        simp [snocEquiv]
      have h2 : (snocEquiv s t ((snocEquiv s t).symm
          ⟨.up, (cast rfl (by simp) Q).1⟩)).1 = .up := by
        simp [snocEquiv]
      rw [dite_eq_right h1, dite_eq_left h2]
      congr 1; ext1; ext1; simp [snocEquiv]; rfl

/-- For `1 ≤ s`, `Restricted (s + 1) t {[.up]} {[.up]}` splits by last step `.level` or `.down`. -/
def snocNotUpOfPrefixUpEquiv {s : ℕ} (hs : 1 ≤ s) (t : ℤ) :
    Restricted (s + 1) t {[.up]} {[.up]} ≃
      Restricted s t {[.up]} ∅ ⊕ Restricted s (t + 1) {[.up]} ∅ where
  toFun P :=
    have hne : P.1.steps ≠ [] := fun hn ↦ by
      have hl := P.1.length_eq; rw [hn, List.length_nil] at hl; omega
    let x := snocEquiv s t P.1
    have hpre : ∀ a ∈ ({[.up]} : Finset (List MotzkinStep)), ¬ (a <+: x.2.steps) := by
      intro a ha hlt
      rw [Finset.mem_singleton.mp ha] at hlt
      apply P.2.1 [.up] (Finset.mem_singleton_self _)
      have heq : P.1.steps = x.2.steps ++ [x.1] := (List.dropLast_concat_getLast hne).symm
      rw [heq]
      exact hlt.trans (List.prefix_append _ _)
    if h1 : x.1 = .level then
      Sum.inl ⟨FreeMotzkinPath.cast rfl (by simp [h1]) x.2, ⟨hpre, fun _ hb ↦ by simp at hb⟩⟩
    else if h2 : x.1 = .down then
      Sum.inr ⟨FreeMotzkinPath.cast rfl (by simp [h2]) x.2, ⟨hpre, fun _ hb ↦ by simp at hb⟩⟩
    else
      False.elim <| by
        apply P.2.2 [.up] (Finset.mem_singleton_self _)
        have hup : x.1 = .up := by
          cases hx : x.1 with
          | up => rfl
          | level => exact absurd hx h1
          | down => exact absurd hx h2
        have heq : P.1.steps = x.2.steps ++ [x.1] := (List.dropLast_concat_getLast hne).symm
        exact ⟨x.2.steps, (congrArg (x.2.steps ++ [·]) hup.symm).trans heq.symm⟩
  invFun y :=
    let mk := fun (st : MotzkinStep) (hst : st ≠ .up)
        (Q : Restricted s (t - st.dy) {[.up]} ∅) ↦
      have hne : Q.1.steps ≠ [] := fun hn ↦ by
        have hl := Q.1.length_eq; rw [hn, List.length_nil] at hl; omega
      ⟨(snocEquiv s t).symm ⟨st, Q.1⟩,
        ⟨fun a ha ⟨tail, htail⟩ ↦ by
          rw [Finset.mem_singleton.mp ha] at htail
          apply Q.2.1 [.up] (Finset.mem_singleton_self _)
          rcases hQ : Q.1.steps with _ | ⟨q0, qs⟩
          · exact False.elim (hne hQ)
          · simp only [snocEquiv, Equiv.coe_fn_symm_mk, hQ, List.cons_append,
              List.cons.injEq] at htail
            exact ⟨qs, by simp [htail.1]⟩,
        fun b hb ⟨init, hinit⟩ ↦ by
          rw [Finset.mem_singleton.mp hb] at hinit
          simp only [snocEquiv, Equiv.coe_fn_symm_mk] at hinit
          have hrev := congrArg List.reverse hinit
          simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.cons.injEq] at hrev
          exact hst hrev.1.symm⟩⟩
    match y with
    | Sum.inl Q => mk .level (by decide) (cast rfl (by simp) Q)
    | Sum.inr Q => mk .down (by decide) (cast rfl (by simp) Q)
  left_inv P := by
    have hne : P.1.steps ≠ [] := fun hn ↦ by
      have hl := P.1.length_eq; rw [hn, List.length_nil] at hl; omega
    ext1; ext1; dsimp only
    by_cases h1 : (snocEquiv s t P.1).1 = .level
    · rw [dite_eq_left h1]
      change P.1.steps.dropLast ++ [MotzkinStep.level] = P.1.steps
      have hlast : P.1.steps.getLast hne = .level := h1
      simpa [hlast] using List.dropLast_concat_getLast hne
    · by_cases h2 : (snocEquiv s t P.1).1 = .down
      · rw [dite_eq_right h1, dite_eq_left h2]
        change P.1.steps.dropLast ++ [MotzkinStep.down] = P.1.steps
        have hlast : P.1.steps.getLast hne = .down := h2
        simpa [hlast] using List.dropLast_concat_getLast hne
      · exfalso
        apply P.2.2 [.up] (Finset.mem_singleton_self _)
        have hlast : P.1.steps.getLast hne = .up := by
          change (snocEquiv s t P.1).1 = .up
          cases hx : (snocEquiv s t P.1).1 with
          | up => rfl
          | level => exact absurd hx h1
          | down => exact absurd hx h2
        exact ⟨P.1.steps.dropLast, by simpa [hlast] using List.dropLast_concat_getLast hne⟩
  right_inv y := by
    rcases y with Q | Q <;> dsimp only
    · have h1 : (snocEquiv s t ((snocEquiv s t).symm
          ⟨.level, (cast rfl (by simp) Q).1⟩)).1 = .level := by
        simp [snocEquiv]
      rw [dite_eq_left h1]
      congr 1; ext1; ext1; simp [snocEquiv]; rfl
    · have h1 : (snocEquiv s t ((snocEquiv s t).symm
          ⟨.down, (cast rfl (by simp) Q).1⟩)).1 ≠ .level := by
        simp [snocEquiv]
      have h2 : (snocEquiv s t ((snocEquiv s t).symm
          ⟨.down, (cast rfl (by simp) Q).1⟩)).1 = .down := by
        simp [snocEquiv]
      rw [dite_eq_right h1, dite_eq_left h2]
      congr 1; ext1; ext1; simp [snocEquiv]; rfl

end Restricted

/-! ### Exact enumeration via step-count fibers -/

private theorem card_fin_fun_exact_counts (s u d w : ℕ) (hsum : u + d + w = s) :
    Fintype.card {v : Fin s → MotzkinStep //
      (List.ofFn v).count .up = u ∧ (List.ofFn v).count .down = d ∧
        (List.ofFn v).count .level = w} =
      s.choose u * (s - u).choose d := by
  let T := Σ A : {A : Finset (Fin s) // A.card = u},
    {B : Finset {i : Fin s // i ∉ A.1} // B.card = d}
  have e : {v : Fin s → MotzkinStep //
      (List.ofFn v).count .up = u ∧ (List.ofFn v).count .down = d ∧
        (List.ofFn v).count .level = w} ≃ T :=
    { toFun v :=
        let A : Finset (Fin s) := Finset.univ.filter fun i ↦ v.1 i = .up
        have hA : A.card = u := by
          have hc := v.2.1
          rw [← hc]
          simp [A, List.count_ofFn]
        let B : Finset {i : Fin s // i ∉ A} := Finset.univ.filter fun i ↦ v.1 i.1 = .down
        have hB : B.card = d := by
          have hc := v.2.2.1
          rw [← hc, List.count_ofFn]
          have hfilt : (Finset.univ.filter fun i : Fin s ↦ v.1 i = .down) =
              B.map (Function.Embedding.subtype _) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Function.Embedding.coe_subtype, Subtype.exists, B, A]
            refine ⟨fun hi ↦ ⟨i, by simp [hi], hi, rfl⟩, fun ⟨j, _, hj, hji⟩ ↦ hji ▸ hj⟩
          rw [hfilt, Finset.card_map]
        ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
      invFun x :=
        let A := x.1.1
        let B := x.2.1
        let v : Fin s → MotzkinStep := fun i ↦
          if hi : i ∈ A then .up
          else if ⟨i, hi⟩ ∈ B then .down
          else .level
        ⟨v, by
          have hup : (List.ofFn v).count .up = A.card := by
            rw [List.count_ofFn]
            congr 1
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, v]
            split_ifs with h1 h2 <;> simp [h1]
          have hdn : (List.ofFn v).count .down = B.card := by
            rw [List.count_ofFn]
            have hfilt : (Finset.univ.filter fun i : Fin s ↦ v i = .down) =
                B.map (Function.Embedding.subtype _) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Function.Embedding.coe_subtype, Subtype.exists, v]
              constructor
              · intro hi
                split_ifs at hi with h1 h2
                exact ⟨i, h1, h2, rfl⟩
              · rintro ⟨j, hj1, hj2, rfl⟩
                rw [dite_eq_right hj1, ite_eq_left hj2]
            rw [hfilt, Finset.card_map]
          have htot := sum_count_motzkinStep (List.ofFn v)
          rw [List.length_ofFn, hup, hdn, x.1.2, x.2.2] at htot
          exact ⟨hup.trans x.1.2, hdn.trans x.2.2, by omega⟩⟩
      left_inv v := by
        ext1; ext i
        cases h : v.1 i <;> simp [h]
      right_inv x := by
        rcases x with ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
        have hAeq : (Finset.univ.filter fun i : Fin s ↦
            (if hi : i ∈ A then MotzkinStep.up
              else if ⟨i, hi⟩ ∈ B then MotzkinStep.down else MotzkinStep.level) =
              MotzkinStep.up) = A := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h1 h2 <;> simp [h1]
        refine Sigma.ext (Subtype.ext hAeq) ?_
        have hgen : ∀ (A' : Finset (Fin s)) (hA' : A' = A)
            (B' : Finset {i : Fin s // i ∉ A'}) (hB' : B'.card = d),
            B'.map (Function.Embedding.subtype _) = B.map (Function.Embedding.subtype _) →
            (⟨B', hB'⟩ : {B : Finset {i : Fin s // i ∉ A'} // B.card = d}) ≍
              (⟨B, hB⟩ : {B : Finset {i : Fin s // i ∉ A} // B.card = d}) := by
          rintro A' rfl B' hB' hmap
          refine heq_of_eq (Subtype.ext ?_)
          ext ⟨i, hi⟩
          simpa [hi] using Finset.ext_iff.mp hmap i
        refine hgen _ hAeq _ _ ?_
        ext i
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coe_subtype, Subtype.exists]
        constructor
        · rintro ⟨j, hj1, hj2, rfl⟩
          by_cases ha : j ∈ A
          · rw [dite_eq_left ha] at hj2; cases hj2
          · rw [dite_eq_right ha] at hj2
            by_cases hb : ⟨j, ha⟩ ∈ B
            · exact ⟨j, ha, hb, rfl⟩
            · rw [ite_eq_right hb] at hj2; cases hj2
        · rintro ⟨j, hj1, hj2, rfl⟩
          refine ⟨j, by rw [dite_eq_right hj1]; split_ifs <;> decide, ?_, rfl⟩
          rw [dite_eq_right hj1, ite_eq_left hj2] }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hfib : ∀ A : {A : Finset (Fin s) // A.card = u},
      Fintype.card {B : Finset {i : Fin s // i ∉ A.1} // B.card = d} = (s - u).choose d :=
    fun A ↦ by
    have hcomp : Fintype.card {i : Fin s // i ∉ A.1} = s - u := by
      simp [Fintype.card_fin, A.2]
    have he2 : {B : Finset {i : Fin s // i ∉ A.1} // B.card = d} ≃
        Finset.powersetCard d (Finset.univ : Finset {i : Fin s // i ∉ A.1}) :=
      { toFun B := ⟨B.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, B.2⟩⟩
        invFun B := ⟨B.1, (Finset.mem_powersetCard.mp B.2).2⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    rw [Fintype.card_congr he2, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, hcomp]
  simp only [hfib, Finset.sum_const, smul_eq_mul]
  have heA : {A : Finset (Fin s) // A.card = u} ≃
      Finset.powersetCard u (Finset.univ : Finset (Fin s)) :=
    { toFun A := ⟨A.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, A.2⟩⟩
      invFun A := ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Finset.card_univ, Fintype.card_congr heA, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Exact cardinality of the fiber of `FreeMotzkinPath s t` having `k` up-steps. -/
theorem card_filter_count_up_eq_multinomialZ (s : ℕ) (t : ℤ) (k : ℕ) :
    (Finset.univ.filter fun P : FreeMotzkinPath s t ↦ P.steps.count .up = k).card =
      Int.multinomialZ s k ((k : ℤ) - t) ((s : ℤ) - 2 * k + t) := by
  by_cases hvalid : 0 ≤ (k : ℤ) - t ∧ 0 ≤ (s : ℤ) - 2 * k + t
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, (k : ℤ) - t = d := ⟨((k : ℤ) - t).toNat, by omega⟩
    obtain ⟨w, hw⟩ : ∃ w : ℕ, (s : ℤ) - 2 * k + t = w :=
      ⟨((s : ℤ) - 2 * k + t).toNat, by omega⟩
    have hsum : k + d + w = s := by omega
    rw [hd, hw, show (s : ℤ) = ((k + d + w : ℕ) : ℤ) by omega, Int.multinomialZ_natCast,
      hsum, show d + w = s - k by omega, ← card_fin_fun_exact_counts s k d w hsum,
      ← Fintype.card_subtype]
    refine Fintype.card_congr ?_
    refine
      { toFun P := ⟨(equivFinFun s t P.1).1, by
          have hhof : List.ofFn (equivFinFun s t P.1).1 = P.1.steps := by
            refine List.ext_getElem (by rw [List.length_ofFn, P.1.length_eq]) fun i h1 h2 ↦ ?_
            simp [equivFinFun]
          rw [hhof]
          have hup : P.1.steps.count .up = k := P.2
          have hend := freeMotzkinEndHeight_eq_count_up_sub_count_down P.1.steps
          rw [P.1.endHeight_eq, hup] at hend
          have htot := sum_count_motzkinStep P.1.steps
          rw [P.1.length_eq, hup] at htot
          exact ⟨hup, by omega, by omega⟩⟩
        invFun v := ⟨⟨List.ofFn v.1, List.length_ofFn, by
          rw [freeMotzkinEndHeight_eq_count_up_sub_count_down, v.2.1, v.2.2.1]; omega⟩, v.2.1⟩
        left_inv P := by
          ext1; ext1
          refine List.ext_getElem (by rw [List.length_ofFn, P.1.length_eq]) fun i h1 h2 ↦ ?_
          simp [equivFinFun]
        right_inv v := by
          ext1; ext i; simp [equivFinFun] }
  · rw [Int.multinomialZ_eq_zero_of_not (fun ⟨_, _, hb, hc, _⟩ ↦ hvalid ⟨hb, hc⟩),
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro P _ hup
    have hend := freeMotzkinEndHeight_eq_count_up_sub_count_down P.steps
    rw [P.endHeight_eq, hup] at hend
    have htot := sum_count_motzkinStep P.steps
    rw [P.length_eq, hup] at htot
    apply hvalid
    omega

/-- Exact count of all free Motzkin paths of type `(s, t)` summed over the number of
up-steps `k`. -/
theorem card_eq_sum_multinomialZ (s : ℕ) (t : ℤ) :
    Fintype.card (FreeMotzkinPath s t) =
      ∑ k ∈ Finset.range (s + 1), Int.multinomialZ s k ((k : ℤ) - t) ((s : ℤ) - 2 * k + t) := by
  have hpart : (Finset.univ : Finset (FreeMotzkinPath s t)).card =
      ∑ k ∈ Finset.range (s + 1),
        (Finset.univ.filter fun P : FreeMotzkinPath s t ↦ P.steps.count .up = k).card := by
    rw [← Finset.card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun P hPa hPb ↦ by
      simp only [Finset.mem_filter] at hPa hPb
      exact hab (hPa.2.symm.trans hPb.2))]
    congr 1
    ext P
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      true_and, true_iff]
    have hle : P.steps.count .up ≤ P.steps.length := List.count_le_length
    rw [P.length_eq] at hle
    exact ⟨P.steps.count .up, by omega, rfl⟩
  rw [← Finset.card_univ, hpart]
  refine Finset.sum_congr rfl fun k _ ↦ card_filter_count_up_eq_multinomialZ s t k

private theorem sum_range_even_add_odd {α : Type*} [AddCommMonoid α] (a : ℕ) (f : ℕ → α) :
    ∑ i ∈ Finset.range (a + 1), f i =
      ∑ k ∈ Finset.range (a / 2 + 1), f (2 * k) +
        if a = 0 then 0 else ∑ k ∈ Finset.range ((a - 1) / 2 + 1), f (2 * k + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd (a + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have ha_ne : a ≠ 0 := by omega
      have ha1 : a + 1 = 2 * m := by omega
      have hdiv2 : a / 2 = m - 1 := by omega
      have h2m_ne : 2 * m ≠ 0 := by omega
      have h2m_div : 2 * m / 2 = m := by omega
      have hsub1 : (2 * m - 1) / 2 = (a - 1) / 2 := by omega
      have hsub : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
      rw [ite_eq_right (fun h ↦ ha_ne h), ha1, ite_eq_right h2m_ne, h2m_div, hdiv2, hsub1, hsub,
        Finset.sum_range_succ (fun k ↦ f (2 * k)) m]
      abel
    · have ha1 : a + 1 = 2 * m + 1 := hm
      have hdiv1 : (a + 1) / 2 = m := by omega
      have hdiv2 : a / 2 = m := by omega
      rcases eq_or_ne a 0 with rfl | ha_ne
      · simp
      · have hdiv3 : ((a + 1) - 1) / 2 = (a - 1) / 2 + 1 := by omega
        have hlast : 2 * ((a - 1) / 2 + 1) + 1 = a + 1 := by omega
        rw [ite_eq_right (fun h ↦ ha_ne h), ite_eq_right (by omega : a + 1 ≠ 0), hdiv1, hdiv2,
          hdiv3]
        conv_rhs => rhs; rw [Finset.sum_range_succ]
        rw [hlast]
        abel

namespace Restricted

/-- Enumeration of free Motzkin paths of type `(a + b, -b)` not starting with `.up`
(`1 ≤ a + b`). -/
theorem card_prefix_up_eq_sum_multinomialZ (a b : ℕ) (hab : 1 ≤ a + b) :
    Fintype.card (Restricted (a + b) (-(b : ℤ)) {[.up]} ∅) =
      ∑ i ∈ Finset.range (a + 1),
        Int.multinomialZ ((a + b : ℤ) - 1) ((i : ℤ) / 2) ((b : ℤ) + ((i : ℤ) - 1) / 2)
          ((a : ℤ) - (i : ℤ)) := by
  have hs_eq : a + b = (a + b - 1) + 1 := by omega
  have heq := Fintype.card_congr ((cast hs_eq rfl).trans (consNotUpEquiv (a + b - 1) (-(b : ℤ))))
  rw [heq, Fintype.card_sum, card_eq_sum_multinomialZ, card_eq_sum_multinomialZ]
  have hRHS := sum_range_even_add_odd a fun i ↦
    Int.multinomialZ ((a + b : ℤ) - 1) ((i : ℤ) / 2) ((b : ℤ) + ((i : ℤ) - 1) / 2)
      ((a : ℤ) - (i : ℤ))
  rw [hRHS, add_comm]
  have hs1 : ((a + b - 1 : ℕ) : ℤ) = (a + b : ℤ) - 1 := by omega
  have hdown : ∑ k ∈ Finset.range (a / 2 + 1),
      Int.multinomialZ ((a + b : ℤ) - 1) (((2 * k : ℕ) : ℤ) / 2)
        ((b : ℤ) + (((2 * k : ℕ) : ℤ) - 1) / 2) ((a : ℤ) - ((2 * k : ℕ) : ℤ)) =
      ∑ k ∈ Finset.range (a + b - 1 + 1),
        Int.multinomialZ ((a + b - 1 : ℕ) : ℤ) k ((k : ℤ) - (-(b : ℤ) + 1))
          (((a + b - 1 : ℕ) : ℤ) - 2 * k + (-(b : ℤ) + 1)) := by
    have hstep1 : ∑ k ∈ Finset.range (a / 2 + 1),
        Int.multinomialZ ((a + b : ℤ) - 1) (((2 * k : ℕ) : ℤ) / 2)
          ((b : ℤ) + (((2 * k : ℕ) : ℤ) - 1) / 2) ((a : ℤ) - ((2 * k : ℕ) : ℤ)) =
        ∑ k ∈ Finset.range (a / 2 + 1),
          Int.multinomialZ ((a + b - 1 : ℕ) : ℤ) k ((k : ℤ) - (-(b : ℤ) + 1))
            (((a + b - 1 : ℕ) : ℤ) - 2 * k + (-(b : ℤ) + 1)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : (((2 * k : ℕ) : ℤ) / 2) = k := by omega
      have hk2 : ((b : ℤ) + (((2 * k : ℕ) : ℤ) - 1) / 2) = (k : ℤ) - (-(b : ℤ) + 1) := by omega
      have hk3 : ((a : ℤ) - ((2 * k : ℕ) : ℤ)) =
          ((a + b - 1 : ℕ) : ℤ) - 2 * k + (-(b : ℤ) + 1) := by omega
      rw [hk1, hk2, hk3, hs1]
    rw [hstep1]
    have hsub : a / 2 + 1 ≤ a + b - 1 + 1 := by omega
    refine Finset.sum_subset (Finset.range_mono hsub) fun k _ hk_not ↦ ?_
    rw [Finset.mem_range] at hk_not
    exact Int.multinomialZ_eq_zero_of_not fun ⟨_, _, _, hc, _⟩ ↦ by omega
  have hlevel : (if a = 0 then 0 else ∑ k ∈ Finset.range ((a - 1) / 2 + 1),
      Int.multinomialZ ((a + b : ℤ) - 1) (((2 * k + 1 : ℕ) : ℤ) / 2)
        ((b : ℤ) + (((2 * k + 1 : ℕ) : ℤ) - 1) / 2) ((a : ℤ) - ((2 * k + 1 : ℕ) : ℤ))) =
      ∑ k ∈ Finset.range (a + b - 1 + 1),
        Int.multinomialZ ((a + b - 1 : ℕ) : ℤ) k ((k : ℤ) - (-(b : ℤ)))
          (((a + b - 1 : ℕ) : ℤ) - 2 * k + (-(b : ℤ))) := by
    rcases eq_or_ne a 0 with rfl | ha_ne
    · simp only [↓reduceIte, zero_add]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ Int.multinomialZ_eq_zero_of_not fun ⟨_, _, _, hc, _⟩ ↦ ?_
      omega
    · rw [ite_eq_right (fun h ↦ ha_ne h)]
      have hstep1 : ∑ k ∈ Finset.range ((a - 1) / 2 + 1),
          Int.multinomialZ ((a + b : ℤ) - 1) (((2 * k + 1 : ℕ) : ℤ) / 2)
            ((b : ℤ) + (((2 * k + 1 : ℕ) : ℤ) - 1) / 2) ((a : ℤ) - ((2 * k + 1 : ℕ) : ℤ)) =
          ∑ k ∈ Finset.range ((a - 1) / 2 + 1),
            Int.multinomialZ ((a + b - 1 : ℕ) : ℤ) k ((k : ℤ) - (-(b : ℤ)))
              (((a + b - 1 : ℕ) : ℤ) - 2 * k + (-(b : ℤ))) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk1 : (((2 * k + 1 : ℕ) : ℤ) / 2) = k := by omega
        have hk2 : ((b : ℤ) + (((2 * k + 1 : ℕ) : ℤ) - 1) / 2) = (k : ℤ) - (-(b : ℤ)) := by omega
        have hk3 : ((a : ℤ) - ((2 * k + 1 : ℕ) : ℤ)) =
            ((a + b - 1 : ℕ) : ℤ) - 2 * k + (-(b : ℤ)) := by omega
        rw [hk1, hk2, hk3, hs1]
      rw [hstep1]
      have hsub : (a - 1) / 2 + 1 ≤ a + b - 1 + 1 := by omega
      refine Finset.sum_subset (Finset.range_mono hsub) fun k _ hk_not ↦ ?_
      rw [Finset.mem_range] at hk_not
      exact Int.multinomialZ_eq_zero_of_not fun ⟨_, _, _, hc, _⟩ ↦ by omega
  rw [← hdown, ← hlevel]

/-- Enumeration of free Motzkin paths of type `(a + b, -b)` not starting with `.up` and not
ending with `.down` (`1 ≤ a, 1 ≤ b`). -/
theorem card_prefix_up_suffix_down_eq_sum_chooseZ {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Fintype.card (Restricted (a + b) (-(b : ℤ)) {[.up]} {[.down]}) =
      ∑ i ∈ Finset.range a,
        Int.chooseZ ((a + b : ℤ) - 2) ((i : ℤ) / 2) *
          Int.chooseZ ((a + b : ℤ) - 1 - (i : ℤ) / 2) ((a : ℤ) - (i : ℤ) - 1) := by
  have hs_eq : a + b = (a + b - 1) + 1 := by omega
  have hs1 : 1 ≤ a + b - 1 := by omega
  have heq := Fintype.card_congr
    ((cast hs_eq rfl).trans (snocNotDownOfPrefixUpEquiv hs1 (-(b : ℤ))))
  rw [heq, Fintype.card_sum]
  have hcast1 : Fintype.card (Restricted (a + b - 1) (-(b : ℤ)) {[.up]} ∅) =
      Fintype.card (Restricted ((a - 1) + b) (-(b : ℤ)) {[.up]} ∅) :=
    Fintype.card_congr (cast (by omega) rfl)
  rw [hcast1, card_prefix_up_eq_sum_multinomialZ (a - 1) b (by omega)]
  have hsum1 : ∑ i ∈ Finset.range (a - 1 + 1),
      Int.multinomialZ (((a - 1 : ℕ) : ℤ) + (b : ℤ) - 1) ((i : ℤ) / 2)
        ((b : ℤ) + ((i : ℤ) - 1) / 2) (((a - 1 : ℕ) : ℤ) - (i : ℤ)) =
      ∑ i ∈ Finset.range a,
        Int.chooseZ ((a + b : ℤ) - 2) ((i : ℤ) / 2) *
          Int.chooseZ ((a + b : ℤ) - 2 - (i : ℤ) / 2) ((a : ℤ) - (i : ℤ) - 1) := by
    rw [Nat.sub_add_cancel ha]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hc : 0 ≤ ((a - 1 : ℕ) : ℤ) - (i : ℤ) := by omega
    have hsum : (i : ℤ) / 2 + ((b : ℤ) + ((i : ℤ) - 1) / 2) + (((a - 1 : ℕ) : ℤ) - (i : ℤ)) =
        (((a - 1 : ℕ) : ℤ) + (b : ℤ) - 1) := by omega
    rw [Int.multinomialZ_eq_chooseZ_mul hsum hc,
      show ((a - 1 : ℕ) : ℤ) + (b : ℤ) - 1 = (a + b : ℤ) - 2 by omega,
      ← Int.chooseZ_symm ((a + b : ℤ) - 2 - (i : ℤ) / 2),
      show (a + b : ℤ) - 2 - (i : ℤ) / 2 - ((b : ℤ) + ((i : ℤ) - 1) / 2) =
        (a : ℤ) - (i : ℤ) - 1 by omega]
  have hsum2 : Fintype.card (Restricted (a + b - 1) (-(b : ℤ) - 1) {[.up]} ∅) =
      ∑ i ∈ Finset.range a,
        Int.chooseZ ((a + b : ℤ) - 2) ((i : ℤ) / 2) *
          Int.chooseZ ((a + b : ℤ) - 2 - (i : ℤ) / 2) ((a : ℤ) - (i : ℤ) - 2) := by
    rcases eq_or_lt_of_le ha with rfl | ha2
    · have hempty : IsEmpty (Restricted (1 + b - 1) (-(b : ℤ) - 1) {[.up]} ∅) := ⟨fun P ↦ by
        have hlen : P.1.steps.length = b := by rw [P.1.length_eq]; omega
        have hend := freeMotzkinEndHeight_eq_count_up_sub_count_down P.1.steps
        rw [P.1.endHeight_eq] at hend
        have hle : P.1.steps.count .down ≤ P.1.steps.length := List.count_le_length
        omega⟩
      rw [Fintype.card_eq_zero]
      symm
      rw [Finset.sum_range_one, show ((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 2 = -1 by omega,
        Int.chooseZ_of_neg_right _ (by omega : (-1 : ℤ) < 0), mul_zero]
    · have hcast2 : Fintype.card (Restricted (a + b - 1) (-(b : ℤ) - 1) {[.up]} ∅) =
          Fintype.card (Restricted ((a - 2) + (b + 1)) (-((b + 1 : ℕ) : ℤ)) {[.up]} ∅) :=
        Fintype.card_congr (cast (by omega) (by omega))
      rw [hcast2, card_prefix_up_eq_sum_multinomialZ (a - 2) (b + 1) (by omega)]
      have hsub2 : a - 2 + 1 ≤ a := by omega
      rw [← Finset.sum_subset (Finset.range_mono hsub2)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        have hc : 0 ≤ ((a - 2 : ℕ) : ℤ) - (i : ℤ) := by omega
        have hsum : (i : ℤ) / 2 + (((b + 1 : ℕ) : ℤ) + ((i : ℤ) - 1) / 2) +
            (((a - 2 : ℕ) : ℤ) - (i : ℤ)) = (((a - 2 : ℕ) : ℤ) + ((b + 1 : ℕ) : ℤ) - 1) := by
          omega
        rw [Int.multinomialZ_eq_chooseZ_mul hsum hc,
          show ((a - 2 : ℕ) : ℤ) + ((b + 1 : ℕ) : ℤ) - 1 = (a + b : ℤ) - 2 by omega,
          ← Int.chooseZ_symm ((a + b : ℤ) - 2 - (i : ℤ) / 2),
          show (a + b : ℤ) - 2 - (i : ℤ) / 2 - (((b + 1 : ℕ) : ℤ) + ((i : ℤ) - 1) / 2) =
            (a : ℤ) - (i : ℤ) - 2 by omega]
      · intro i hi hi_not
        rw [Finset.mem_range] at hi hi_not
        have heqi : i = a - 1 := by omega
        rw [heqi, show (a : ℤ) - ((a - 1 : ℕ) : ℤ) - 2 = -1 by omega,
          Int.chooseZ_of_neg_right _ (by omega : (-1 : ℤ) < 0), mul_zero]
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hn : 0 ≤ (a + b : ℤ) - 2 - (i : ℤ) / 2 := by omega
  have hpas := Int.chooseZ_succ hn ((a : ℤ) - (i : ℤ) - 1)
  rw [show ((a + b : ℤ) - 2 - (i : ℤ) / 2) + 1 = (a + b : ℤ) - 1 - (i : ℤ) / 2 by omega,
    show ((a : ℤ) - (i : ℤ) - 1) - 1 = (a : ℤ) - (i : ℤ) - 2 by omega] at hpas
  rw [← mul_add, ← hpas]

/-- Enumeration of free Motzkin paths of type `(a + b, -b)` not starting with `.up` and not
ending with `.up` (`1 ≤ a, 1 ≤ b`). -/
theorem card_prefix_up_suffix_up_eq_sum_chooseZ {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Fintype.card (Restricted (a + b) (-(b : ℤ)) {[.up]} {[.up]}) =
      ∑ i ∈ Finset.range (a + 1),
        Int.chooseZ ((a + b : ℤ) - 2) ((i : ℤ) / 2) *
          Int.chooseZ ((a + b : ℤ) - 1 - (i : ℤ) / 2) ((a : ℤ) - (i : ℤ)) := by
  have hs_eq : a + b = (a + b - 1) + 1 := by omega
  have hs1 : 1 ≤ a + b - 1 := by omega
  have heq := Fintype.card_congr
    ((cast hs_eq rfl).trans (snocNotUpOfPrefixUpEquiv hs1 (-(b : ℤ))))
  rw [heq, Fintype.card_sum]
  have hcast1 : Fintype.card (Restricted (a + b - 1) (-(b : ℤ)) {[.up]} ∅) =
      Fintype.card (Restricted ((a - 1) + b) (-(b : ℤ)) {[.up]} ∅) :=
    Fintype.card_congr (cast (by omega) rfl)
  rw [hcast1, card_prefix_up_eq_sum_multinomialZ (a - 1) b (by omega)]
  have hcast2 : Fintype.card (Restricted (a + b - 1) (-(b : ℤ) + 1) {[.up]} ∅) =
      Fintype.card (Restricted (a + (b - 1)) (-((b - 1 : ℕ) : ℤ)) {[.up]} ∅) :=
    Fintype.card_congr (cast (by omega) (by omega))
  have hsum1 : ∑ i ∈ Finset.range (a - 1 + 1),
      Int.multinomialZ (((a - 1 : ℕ) : ℤ) + (b : ℤ) - 1) ((i : ℤ) / 2)
        ((b : ℤ) + ((i : ℤ) - 1) / 2) (((a - 1 : ℕ) : ℤ) - (i : ℤ)) =
      ∑ i ∈ Finset.range (a + 1),
        Int.chooseZ ((a + b : ℤ) - 2) ((i : ℤ) / 2) *
          Int.chooseZ ((a + b : ℤ) - 2 - (i : ℤ) / 2) ((a : ℤ) - (i : ℤ) - 1) := by
    rw [Nat.sub_add_cancel ha, ← Finset.sum_subset (Finset.range_mono (Nat.le_succ a))]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hc : 0 ≤ ((a - 1 : ℕ) : ℤ) - (i : ℤ) := by omega
      have hsum : (i : ℤ) / 2 + ((b : ℤ) + ((i : ℤ) - 1) / 2) + (((a - 1 : ℕ) : ℤ) - (i : ℤ)) =
          (((a - 1 : ℕ) : ℤ) + (b : ℤ) - 1) := by omega
      rw [Int.multinomialZ_eq_chooseZ_mul hsum hc,
        show ((a - 1 : ℕ) : ℤ) + (b : ℤ) - 1 = (a + b : ℤ) - 2 by omega,
        ← Int.chooseZ_symm ((a + b : ℤ) - 2 - (i : ℤ) / 2),
        show (a + b : ℤ) - 2 - (i : ℤ) / 2 - ((b : ℤ) + ((i : ℤ) - 1) / 2) =
          (a : ℤ) - (i : ℤ) - 1 by omega]
    · intro i hi hi_not
      rw [Finset.mem_range] at hi hi_not
      have heqi : i = a := by omega
      rw [heqi, show (a : ℤ) - (a : ℤ) - 1 = -1 by omega,
        Int.chooseZ_of_neg_right _ (by omega : (-1 : ℤ) < 0), mul_zero]
  have hsum2 : Fintype.card (Restricted (a + b - 1) (-(b : ℤ) + 1) {[.up]} ∅) =
      ∑ i ∈ Finset.range (a + 1),
        Int.chooseZ ((a + b : ℤ) - 2) ((i : ℤ) / 2) *
          Int.chooseZ ((a + b : ℤ) - 2 - (i : ℤ) / 2) ((a : ℤ) - (i : ℤ)) := by
    rw [hcast2, card_prefix_up_eq_sum_multinomialZ a (b - 1) (by omega)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hc : 0 ≤ (a : ℤ) - (i : ℤ) := by omega
    have hsum : (i : ℤ) / 2 + (((b - 1 : ℕ) : ℤ) + ((i : ℤ) - 1) / 2) + ((a : ℤ) - (i : ℤ)) =
        ((a : ℤ) + ((b - 1 : ℕ) : ℤ) - 1) := by omega
    rw [Int.multinomialZ_eq_chooseZ_mul hsum hc,
      show (a : ℤ) + ((b - 1 : ℕ) : ℤ) - 1 = (a + b : ℤ) - 2 by omega,
      ← Int.chooseZ_symm ((a + b : ℤ) - 2 - (i : ℤ) / 2),
      show (a + b : ℤ) - 2 - (i : ℤ) / 2 - (((b - 1 : ℕ) : ℤ) + ((i : ℤ) - 1) / 2) =
        (a : ℤ) - (i : ℤ) by omega]
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hn : 0 ≤ (a + b : ℤ) - 2 - (i : ℤ) / 2 := by omega
  have hpas := Int.chooseZ_succ hn ((a : ℤ) - (i : ℤ))
  rw [show ((a + b : ℤ) - 2 - (i : ℤ) / 2) + 1 = (a + b : ℤ) - 1 - (i : ℤ) / 2 by omega,
    show ((a : ℤ) - (i : ℤ)) - 1 = (a : ℤ) - (i : ℤ) - 1 by omega] at hpas
  rw [← mul_add, add_comm (Int.chooseZ _ ((a : ℤ) - (i : ℤ) - 1)), ← hpas]

end Restricted

/-- Concrete non-vacuity witness on `(s, t) = (2, -1)` confirming restricted and unrestricted
counts: `|F(2, -1)| = 2`, `|F(2, -1; {U}, ∅)| = 2`, `|F(2, -1; {U}, {D})| = 1`. -/
theorem witness_restricted_two_one :
    Fintype.card (FreeMotzkinPath 2 (-1)) = 2 ∧
      Fintype.card (Restricted 2 (-1) {[.up]} ∅) = 2 ∧
      Fintype.card (Restricted 2 (-1) {[.up]} {[.down]}) = 1 ∧
      Fintype.card (Restricted 2 (-1) {[.up]} {[.up]}) = 2 := by
  have h0 := card_eq_sum_multinomialZ 2 (-1)
  have h1 : Fintype.card (Restricted 2 (-1) {[.up]} ∅) =
      ∑ i ∈ Finset.range 2, Int.multinomialZ 1 ((i : ℤ) / 2) (1 + ((i : ℤ) - 1) / 2) (1 - i) := by
    simpa using Restricted.card_prefix_up_eq_sum_multinomialZ 1 1 (by decide)
  have h2 : Fintype.card (Restricted 2 (-1) {[.up]} {[.down]}) =
      ∑ i ∈ Finset.range 1,
        Int.chooseZ 0 ((i : ℤ) / 2) * Int.chooseZ (1 - (i : ℤ) / 2) (1 - i - 1) := by
    simpa using Restricted.card_prefix_up_suffix_down_eq_sum_chooseZ (a := 1) (b := 1)
      (by decide) (by decide)
  have h3 : Fintype.card (Restricted 2 (-1) {[.up]} {[.up]}) =
      ∑ i ∈ Finset.range 2,
        Int.chooseZ 0 ((i : ℤ) / 2) * Int.chooseZ (1 - (i : ℤ) / 2) (1 - i) := by
    simpa using Restricted.card_prefix_up_suffix_up_eq_sum_chooseZ (a := 1) (b := 1)
      (by decide) (by decide)
  rw [h0, h1, h2, h3]
  decide

end FreeMotzkinPath

end Combinatorics
