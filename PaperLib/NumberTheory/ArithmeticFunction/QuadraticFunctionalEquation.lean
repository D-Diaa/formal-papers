module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.PNat.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Arithmetic Functional Equations for Diagonal Binary Quadratic Forms

This module develops foundational theory for arithmetic functions $f : \mathbb{N}_+ \to \mathbb{C}$
satisfying the diagonal quadratic functional equation
$$f(u^2 + k v^2) = f(u)^2 + k f(v)^2 \qquad (u, v \in \mathbb{N}_+)$$
for a fixed positive integer parameter $k \in \mathbb{N}_+$.

Every declaration in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.ArithmeticFunction.IsQuadFormFunctionalEq`,
  `PaperLib.ArithmeticFunction.IsQuadFormRepresented`,
  `PaperLib.ArithmeticFunction.IsQuadFormZeroAt`,
  `PaperLib.ArithmeticFunction.IsQuadFormLinearAt`,
  `PaperLib.ArithmeticFunction.IsQuadFormReciprocalAt`,
  `PaperLib.ArithmeticFunction.quadFormThreshold`:
  functional equation predicate, positive-integer representation predicate for $u^2 + k v^2$,
  pointwise solution family predicates, and the threshold bound $A(k)$ ($6$ for $k = 2$, $7$ for
  $k = 3$, and $2k$ for $k \ge 4$), together with `_def` and `_iff` APIs.
- `PaperLib.ArithmeticFunction.quadForm_four_squares_nat`,
  `PaperLib.ArithmeticFunction.IsQuadFormFunctionalEq.four_squares_eq`: Brahmagupta--Fibonacci
  four-square composition identities on $\mathbb{N}$ and for solutions
  $f : \mathbb{N}_+ \to \mathbb{C}$.
- `PaperLib.ArithmeticFunction.IsQuadFormFunctionalEq.trichotomy_of_le_threshold`,
  `PaperLib.ArithmeticFunction.IsQuadFormFunctionalEq.or_of_le_threshold`: threshold-extension
  theorem showing that for $k \ge 2$, any solution matching one of the three canonical families on
  $1 \le n \le A(k)$ belongs to that same family for all $n \in \mathbb{N}_+$.
- `PaperLib.ArithmeticFunction.YouChenYuanShenConjectureAt`,
  `PaperLib.ArithmeticFunction.YouChenYuanShenConjecture`: canonical open conjecture asserting that
  for every $k \in \mathbb{N}_+$, every solution $f : \mathbb{N}_+ \to \mathbb{C}$ belongs to one of
  the three families globally.
- `PaperLib.ArithmeticFunction.isQuadFormFunctionalEq_zero`,
  `PaperLib.ArithmeticFunction.isQuadFormFunctionalEq_of_linear`,
  `PaperLib.ArithmeticFunction.isQuadFormFunctionalEq_of_reciprocal`,
  `PaperLib.ArithmeticFunction.isQuadFormFunctionalEq_signedLinear`: converse validity across all
  three solution families (including arbitrary sign choices on unrepresented integers) and an
  explicit mixed-sign solution.
-/

public section

namespace PaperLib.ArithmeticFunction

/-! ### 1. Functional Equation and Solution Family Predicates -/

/-- Predicate asserting that `f : ℕ+ → ℂ` satisfies the diagonal quadratic functional equation
`f (u ^ 2 + k * v ^ 2) = f u ^ 2 + k * f v ^ 2` for all positive integers `u` and `v`. -/
def IsQuadFormFunctionalEq (k : ℕ+) (f : ℕ+ → ℂ) : Prop :=
  ∀ u v : ℕ+, f (u ^ 2 + k * v ^ 2) = f u ^ 2 + ((k : ℕ) : ℂ) * f v ^ 2

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.IsQuadFormFunctionalEq`. -/
theorem isQuadFormFunctionalEq_def (k : ℕ+) (f : ℕ+ → ℂ) :
    IsQuadFormFunctionalEq k f ↔
      ∀ u v : ℕ+, f (u ^ 2 + k * v ^ 2) = f u ^ 2 + ((k : ℕ) : ℂ) * f v ^ 2 :=
  Iff.rfl

/-- Evaluation lemma for `PaperLib.ArithmeticFunction.IsQuadFormFunctionalEq`. -/
theorem isQuadFormFunctionalEq_iff (k : ℕ+) (f : ℕ+ → ℂ) :
    IsQuadFormFunctionalEq k f ↔
      ∀ u v : ℕ+, f (u ^ 2 + k * v ^ 2) = f u ^ 2 + ((k : ℕ) : ℂ) * f v ^ 2 :=
  Iff.rfl

/-- Predicate asserting that `n : ℕ+` is represented by `u ^ 2 + k * v ^ 2` with `u, v : ℕ+`. -/
def IsQuadFormRepresented (k n : ℕ+) : Prop :=
  ∃ u v : ℕ+, n = u ^ 2 + k * v ^ 2

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.IsQuadFormRepresented`. -/
theorem isQuadFormRepresented_def (k n : ℕ+) :
    IsQuadFormRepresented k n ↔ ∃ u v : ℕ+, n = u ^ 2 + k * v ^ 2 :=
  Iff.rfl

/-- Unfolding lemma for `PaperLib.ArithmeticFunction.IsQuadFormRepresented`. -/
theorem isQuadFormRepresented_iff (k n : ℕ+) :
    IsQuadFormRepresented k n ↔ ∃ u v : ℕ+, n = u ^ 2 + k * v ^ 2 :=
  Iff.rfl

/-- Pointwise zero-solution condition `f n = 0`. -/
def IsQuadFormZeroAt (f : ℕ+ → ℂ) (n : ℕ+) : Prop :=
  f n = 0

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.IsQuadFormZeroAt`. -/
theorem isQuadFormZeroAt_def (f : ℕ+ → ℂ) (n : ℕ+) :
    IsQuadFormZeroAt f n ↔ f n = 0 :=
  Iff.rfl

/-- Simp unfolding for `PaperLib.ArithmeticFunction.IsQuadFormZeroAt`. -/
@[simp, grind =]
theorem isQuadFormZeroAt_iff (f : ℕ+ → ℂ) (n : ℕ+) :
    IsQuadFormZeroAt f n ↔ f n = 0 :=
  Iff.rfl

/-- Pointwise linear-family condition at `n : ℕ+`: `f n = n` if `n = u ^ 2 + k * v ^ 2` for some
`u, v : ℕ+`, and `f n = ±n` otherwise. -/
def IsQuadFormLinearAt (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ+) : Prop :=
  (f n = ((n : ℕ) : ℂ) ∨ f n = -((n : ℕ) : ℂ)) ∧
    (IsQuadFormRepresented k n → f n = ((n : ℕ) : ℂ))

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.IsQuadFormLinearAt`. -/
theorem isQuadFormLinearAt_def (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ+) :
    IsQuadFormLinearAt k f n ↔
      (f n = ((n : ℕ) : ℂ) ∨ f n = -((n : ℕ) : ℂ)) ∧
        (IsQuadFormRepresented k n → f n = ((n : ℕ) : ℂ)) :=
  Iff.rfl

/-- Unfolding lemma for `PaperLib.ArithmeticFunction.IsQuadFormLinearAt`. -/
@[grind =]
theorem isQuadFormLinearAt_iff (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ+) :
    IsQuadFormLinearAt k f n ↔
      (f n = ((n : ℕ) : ℂ) ∨ f n = -((n : ℕ) : ℂ)) ∧
        (IsQuadFormRepresented k n → f n = ((n : ℕ) : ℂ)) :=
  Iff.rfl

/-- Conditional `if ... then ... else ...` characterization of `IsQuadFormLinearAt`. -/
theorem isQuadFormLinearAt_iff_ite (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ+)
    [Decidable (IsQuadFormRepresented k n)] :
    IsQuadFormLinearAt k f n ↔
      if IsQuadFormRepresented k n then
        f n = ((n : ℕ) : ℂ)
      else
        f n = ((n : ℕ) : ℂ) ∨ f n = -((n : ℕ) : ℂ) := by
  split_ifs with h
  · exact ⟨fun hlin ↦ hlin.2 h, fun heq ↦ ⟨Or.inl heq, fun _ ↦ heq⟩⟩
  · exact ⟨fun hlin ↦ hlin.1, fun hor ↦ ⟨hor, fun hrep ↦ absurd hrep h⟩⟩

/-- Pointwise reciprocal-family condition at `n : ℕ+`: `f n = 1 / (k + 1)` if
`n = u ^ 2 + k * v ^ 2` for some `u, v : ℕ+`, and `f n = ±(1 / (k + 1))` otherwise. -/
def IsQuadFormReciprocalAt (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ+) : Prop :=
  (f n = 1 / (((k : ℕ) : ℂ) + 1) ∨ f n = -(1 / (((k : ℕ) : ℂ) + 1))) ∧
    (IsQuadFormRepresented k n → f n = 1 / (((k : ℕ) : ℂ) + 1))

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.IsQuadFormReciprocalAt`. -/
theorem isQuadFormReciprocalAt_def (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ+) :
    IsQuadFormReciprocalAt k f n ↔
      (f n = 1 / (((k : ℕ) : ℂ) + 1) ∨ f n = -(1 / (((k : ℕ) : ℂ) + 1))) ∧
        (IsQuadFormRepresented k n → f n = 1 / (((k : ℕ) : ℂ) + 1)) :=
  Iff.rfl

/-- Unfolding lemma for `PaperLib.ArithmeticFunction.IsQuadFormReciprocalAt`. -/
@[grind =]
theorem isQuadFormReciprocalAt_iff (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ+) :
    IsQuadFormReciprocalAt k f n ↔
      (f n = 1 / (((k : ℕ) : ℂ) + 1) ∨ f n = -(1 / (((k : ℕ) : ℂ) + 1))) ∧
        (IsQuadFormRepresented k n → f n = 1 / (((k : ℕ) : ℂ) + 1)) :=
  Iff.rfl

/-- Conditional `if ... then ... else ...` characterization of `IsQuadFormReciprocalAt`. -/
theorem isQuadFormReciprocalAt_iff_ite (k : ℕ+) (f : ℕ+ → ℂ) (n : ℕ+)
    [Decidable (IsQuadFormRepresented k n)] :
    IsQuadFormReciprocalAt k f n ↔
      if IsQuadFormRepresented k n then
        f n = 1 / (((k : ℕ) : ℂ) + 1)
      else
        f n = 1 / (((k : ℕ) : ℂ) + 1) ∨ f n = -(1 / (((k : ℕ) : ℂ) + 1)) := by
  split_ifs with h
  · exact ⟨fun hrec ↦ hrec.2 h, fun heq ↦ ⟨Or.inl heq, fun _ ↦ heq⟩⟩
  · exact ⟨fun hrec ↦ hrec.1, fun hor ↦ ⟨hor, fun hrep ↦ absurd hrep h⟩⟩

/-- Threshold bound `A(k)` for extending initial values on `1 ≤ n ≤ A(k)` to all `n : ℕ+` when
`k ≥ 2`: `6` for `k = 2`, `7` for `k = 3`, and `2 * k` for `k ≥ 4`. -/
@[expose] def quadFormThreshold (k : ℕ) : ℕ :=
  if k = 2 then 6 else if k = 3 then 7 else 2 * k

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.quadFormThreshold`. -/
theorem quadFormThreshold_def (k : ℕ) :
    quadFormThreshold k = if k = 2 then 6 else if k = 3 then 7 else 2 * k :=
  rfl

/-- Threshold value `A(2) = 6`. -/
@[simp, grind =]
theorem quadFormThreshold_two : quadFormThreshold 2 = 6 := rfl

/-- Threshold value `A(3) = 7`. -/
@[simp, grind =]
theorem quadFormThreshold_three : quadFormThreshold 3 = 7 := rfl

/-- Threshold value `A(k) = 2 * k` for `k ≥ 4`. -/
@[simp, grind =]
theorem quadFormThreshold_of_four_le {k : ℕ} (hk : 4 ≤ k) :
    quadFormThreshold k = 2 * k := by
  have hk2 : k ≠ 2 := by omega
  have hk3 : k ≠ 3 := by omega
  rw [quadFormThreshold_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hk2),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hk3)]

/-! ### 2. Brahmagupta–Fibonacci Identity and Threshold Extension -/

/-- Natural-number Brahmagupta--Fibonacci identity:
`(a * b + k * c * d)^2 + k * (a * d - b * c)^2 = (a * b - k * c * d)^2 + k * (a * d + b * c)^2`
whenever `k * c * d < a * b` and `b * c < a * d`. -/
theorem quadForm_four_squares_nat (k a b c d : ℕ)
    (hab : k * c * d < a * b) (had : b * c < a * d) :
    (a * b + k * c * d) ^ 2 + k * (a * d - b * c) ^ 2 =
      (a * b - k * c * d) ^ 2 + k * (a * d + b * c) ^ 2 := by
  zify [hab.le, had.le]
  ring

/-- Four-square functional equation identity for solutions `f : ℕ+ → ℂ` of
`IsQuadFormFunctionalEq k f`: if `k * c * d < a * b` and `b * c < a * d` for positive integers
`a, b, c, d`, then
`f (a * b + k * c * d) ^ 2 + k * f (a * d - b * c) ^ 2 =`
`f (a * b - k * c * d) ^ 2 + k * f (a * d + b * c) ^ 2`. -/
theorem IsQuadFormFunctionalEq.four_squares_eq {k : ℕ+} {f : ℕ+ → ℂ}
    (hf : IsQuadFormFunctionalEq k f) (a b c d : ℕ+)
    (hab : (k : ℕ) * c * d < a * b) (had : (b : ℕ) * c < a * d) :
    let x1 : ℕ+ := ⟨a * b + k * c * d, by positivity⟩
    let x2 : ℕ+ := ⟨a * d - b * c, Nat.sub_pos_of_lt had⟩
    let y1 : ℕ+ := ⟨a * b - k * c * d, Nat.sub_pos_of_lt hab⟩
    let y2 : ℕ+ := ⟨a * d + b * c, by positivity⟩
    f x1 ^ 2 + ((k : ℕ) : ℂ) * f x2 ^ 2 = f y1 ^ 2 + ((k : ℕ) : ℂ) * f y2 ^ 2 := by
  intro x1 x2 y1 y2
  have hnat : (x1 : ℕ) ^ 2 + k * (x2 : ℕ) ^ 2 = (y1 : ℕ) ^ 2 + k * (y2 : ℕ) ^ 2 :=
    quadForm_four_squares_nat k a b c d hab had
  have hpnat : x1 ^ 2 + k * x2 ^ 2 = y1 ^ 2 + k * y2 ^ 2 := PNat.coe_injective hnat
  have h1 : f (x1 ^ 2 + k * x2 ^ 2) = f x1 ^ 2 + ((k : ℕ) : ℂ) * f x2 ^ 2 := hf x1 x2
  have h2 : f (y1 ^ 2 + k * y2 ^ 2) = f y1 ^ 2 + ((k : ℕ) : ℂ) * f y2 ^ 2 := hf y1 y2
  rw [← h1, ← h2, hpnat]

private lemma exists_quadForm_reduction_step_of_param (k n a b c d : ℕ)
    (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : k * c * d < a * b) (had : b * c < a * d)
    (hn : a * b + k * c * d = n)
    (hy1 : a * b - k * c * d < n) (hy2 : a * d + b * c < n) (hx2 : a * d - b * c < n) :
    ∃ x1 x2 x3 : ℕ+,
      (x1 : ℕ) < n ∧ (x2 : ℕ) < n ∧ (x3 : ℕ) < n ∧
      n ^ 2 + k * (x3 : ℕ) ^ 2 = (x1 : ℕ) ^ 2 + k * (x2 : ℕ) ^ 2 ∧
      ∀ (kPlus : ℕ+) (_ : (kPlus : ℕ) = k) (nPlus : ℕ+) (_ : (nPlus : ℕ) = n)
        (f : ℕ+ → ℂ), IsQuadFormFunctionalEq kPlus f →
        f nPlus ^ 2 + ((kPlus : ℕ) : ℂ) * f x3 ^ 2 =
          f x1 ^ 2 + ((kPlus : ℕ) : ℂ) * f x2 ^ 2 := by
  let aP : ℕ+ := ⟨a, ha⟩
  let bP : ℕ+ := ⟨b, hb⟩
  let cP : ℕ+ := ⟨c, hc⟩
  let dP : ℕ+ := ⟨d, hd⟩
  let y1 : ℕ+ := ⟨a * b - k * c * d, Nat.sub_pos_of_lt hab⟩
  let y2 : ℕ+ := ⟨a * d + b * c, by positivity⟩
  let x2 : ℕ+ := ⟨a * d - b * c, Nat.sub_pos_of_lt had⟩
  refine ⟨y1, y2, x2, hy1, hy2, hx2, ?_, ?_⟩
  · have hnat := quadForm_four_squares_nat k a b c d hab had
    simpa [hn, y1, y2, x2] using hnat
  · intro kPlus hkPlus nPlus hnPlus f hf
    subst hkPlus
    have h4 := hf.four_squares_eq aP bP cP dP hab had
    have hx1 : (⟨(aP : ℕ) * bP + kPlus * cP * dP, by positivity⟩ : ℕ+) = nPlus :=
      PNat.coe_injective (by simpa [aP, bP, cP, dP] using hn.trans hnPlus.symm)
    dsimp only at h4
    rw [hx1] at h4
    exact h4

private lemma exists_quadForm_reduction_step (k n : ℕ+)
    (hk : 2 ≤ (k : ℕ)) (hn : quadFormThreshold k < n) :
    ∃ x1 x2 x3 : ℕ+,
      (x1 : ℕ) < n ∧ (x2 : ℕ) < n ∧ (x3 : ℕ) < n ∧
      (n : ℕ) ^ 2 + k * (x3 : ℕ) ^ 2 = (x1 : ℕ) ^ 2 + k * (x2 : ℕ) ^ 2 ∧
      ∀ f : ℕ+ → ℂ, IsQuadFormFunctionalEq k f →
        f n ^ 2 + ((k : ℕ) : ℂ) * f x3 ^ 2 = f x1 ^ 2 + ((k : ℕ) : ℂ) * f x2 ^ 2 := by
  have hk_pos : 0 < (k : ℕ) := k.pos
  have hk_cases : (k : ℕ) = 2 ∨ (k : ℕ) = 3 ∨ 4 ≤ (k : ℕ) := by omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (k : ℕ) = 2 * m + 1 ∨ (k : ℕ) = 2 * m :=
    ⟨(k : ℕ) / 2, by omega⟩
  obtain ⟨l, hl⟩ : ∃ l : ℕ, (n : ℕ) = 2 * l + 1 ∨ (n : ℕ) = 2 * l :=
    ⟨(n : ℕ) / 2, by omega⟩
  rcases hm with hk_odd | hk_even
  · rcases hl with hn_odd | hn_even
    · have ha : 0 < l - m := by
        rcases hk_cases with h2 | h3 | h4
        · omega
        · rw [h3, quadFormThreshold_three] at hn; omega
        · rw [quadFormThreshold_of_four_le h4] at hn; omega
      have hab : (k : ℕ) * 1 * 1 < (l - m) * 2 := by
        rcases hk_cases with h2 | h3 | h4
        · omega
        · rw [h3, quadFormThreshold_three] at hn; omega
        · rw [quadFormThreshold_of_four_le h4] at hn; omega
      have had : 2 * 1 < (l - m) * 1 := by
        rcases hk_cases with h2 | h3 | h4
        · omega
        · rw [h3, quadFormThreshold_three] at hn; omega
        · rw [quadFormThreshold_of_four_le h4] at hn; omega
      obtain ⟨x1, x2, x3, hx1, hx2, hx3, hnat, hfn⟩ :=
        exists_quadForm_reduction_step_of_param k n (l - m) 2 1 1
          hk_pos ha (by omega) (by omega) (by omega) hab had
          (by omega) (by omega) (by omega) (by omega)
      exact ⟨x1, x2, x3, hx1, hx2, hx3, hnat, hfn k rfl n rfl⟩
    · have hthresh : 2 * (k : ℕ) < n := by
        rcases hk_cases with h2 | h3 | h4
        · omega
        · rw [h3, quadFormThreshold_three] at hn; omega
        · rw [quadFormThreshold_of_four_le h4] at hn; omega
      have ha : 0 < 2 * l - k := by omega
      have hab : (k : ℕ) * 1 * 1 < (2 * l - k) * 1 := by omega
      have had : 1 * 1 < (2 * l - k) * 1 := by omega
      obtain ⟨x1, x2, x3, hx1, hx2, hx3, hnat, hfn⟩ :=
        exists_quadForm_reduction_step_of_param k n (2 * l - k) 1 1 1
          hk_pos ha (by omega) (by omega) (by omega) hab had
          (by omega) (by omega) (by omega) (by omega)
      exact ⟨x1, x2, x3, hx1, hx2, hx3, hnat, hfn k rfl n rfl⟩
  · rcases hl with hn_odd | hn_even
    · have ha : 0 < 2 * l - k + 1 := by
        rcases hk_cases with h2 | h3 | h4
        · rw [h2, quadFormThreshold_two] at hn; omega
        · omega
        · rw [quadFormThreshold_of_four_le h4] at hn; omega
      have hab : (k : ℕ) * 1 * 1 < (2 * l - k + 1) * 1 := by
        rcases hk_cases with h2 | h3 | h4
        · rw [h2, quadFormThreshold_two] at hn; omega
        · omega
        · rw [quadFormThreshold_of_four_le h4] at hn; omega
      have had : 1 * 1 < (2 * l - k + 1) * 1 := by
        rcases hk_cases with h2 | h3 | h4
        · rw [h2, quadFormThreshold_two] at hn; omega
        · omega
        · rw [quadFormThreshold_of_four_le h4] at hn; omega
      obtain ⟨x1, x2, x3, hx1, hx2, hx3, hnat, hfn⟩ :=
        exists_quadForm_reduction_step_of_param k n (2 * l - k + 1) 1 1 1
          hk_pos ha (by omega) (by omega) (by omega) hab had
          (by omega) (by omega) (by omega) (by omega)
      exact ⟨x1, x2, x3, hx1, hx2, hx3, hnat, hfn k rfl n rfl⟩
    · have ha : 0 < l - m := by
        rcases hk_cases with h2 | h3 | h4
        · rw [h2, quadFormThreshold_two] at hn; omega
        · omega
        · rw [quadFormThreshold_of_four_le h4] at hn; omega
      have hab : (k : ℕ) * 1 * 1 < (l - m) * 2 := by
        rcases hk_cases with h2 | h3 | h4
        · rw [h2, quadFormThreshold_two] at hn; omega
        · omega
        · rw [quadFormThreshold_of_four_le h4] at hn; omega
      have had : 2 * 1 < (l - m) * 1 := by
        rcases hk_cases with h2 | h3 | h4
        · rw [h2, quadFormThreshold_two] at hn; omega
        · omega
        · rw [quadFormThreshold_of_four_le h4] at hn; omega
      obtain ⟨x1, x2, x3, hx1, hx2, hx3, hnat, hfn⟩ :=
        exists_quadForm_reduction_step_of_param k n (l - m) 2 1 1
          hk_pos ha (by omega) (by omega) (by omega) hab had
          (by omega) (by omega) (by omega) (by omega)
      exact ⟨x1, x2, x3, hx1, hx2, hx3, hnat, hfn k rfl n rfl⟩

private lemma pnat_lt_of_repr {k : ℕ+} (hk : 2 ≤ (k : ℕ)) (u v : ℕ+) :
    (u : ℕ) < (u ^ 2 + k * v ^ 2 : ℕ+) ∧ (v : ℕ) < (u ^ 2 + k * v ^ 2 : ℕ+) := by
  have hu : 1 ≤ (u : ℕ) := u.pos
  have hv : 1 ≤ (v : ℕ) := v.pos
  have hu_sq : (u : ℕ) ≤ (u : ℕ) ^ 2 := Nat.le_self_pow (by decide) u
  have hv_le : (v : ℕ) ≤ (k : ℕ) * (v : ℕ) ^ 2 := by nlinarith
  have hkv : 2 ≤ (k : ℕ) * (v : ℕ) ^ 2 := by nlinarith
  have hu_sq_pos : 1 ≤ (u : ℕ) ^ 2 := by nlinarith
  change (u : ℕ) < (u : ℕ) ^ 2 + (k : ℕ) * (v : ℕ) ^ 2 ∧
    (v : ℕ) < (u : ℕ) ^ 2 + (k : ℕ) * (v : ℕ) ^ 2
  exact ⟨by omega, by omega⟩

private lemma sq_eq_of_eq_or_eq_neg {x y : ℂ} (h : x = y ∨ x = -y) : x ^ 2 = y ^ 2 := by
  rcases h with rfl | rfl <;> ring

private lemma pnat_strong_induction {P : ℕ+ → Prop}
    (hstep : ∀ n : ℕ+, (∀ y : ℕ+, (y : ℕ) < n → P y) → P n) :
    ∀ n : ℕ+, P n := by
  suffices hstrong : ∀ m : ℕ, ∀ n : ℕ+, (n : ℕ) ≤ m → P n from
    fun n ↦ hstrong n n le_rfl
  intro m
  induction m with
  | zero =>
    intro n hn
    have hpos : 1 ≤ (n : ℕ) := n.pos
    omega
  | succ m ih =>
    intro n hn
    exact hstep n fun y hy ↦ ih y (by omega)

/-- Threshold extension for the zero family: if `k ≥ 2`, `f` satisfies
`IsQuadFormFunctionalEq k f`, and `f n = 0` for all `1 ≤ n ≤ quadFormThreshold k`, then
`f n = 0` for all `n : ℕ+`. -/
theorem IsQuadFormFunctionalEq.eq_zero_of_le_threshold
    {k : ℕ+} (hk : 2 ≤ (k : ℕ)) {f : ℕ+ → ℂ} (hf : IsQuadFormFunctionalEq k f)
    (hbase : ∀ n : ℕ+, (n : ℕ) ≤ quadFormThreshold k → IsQuadFormZeroAt f n) :
    ∀ n : ℕ+, IsQuadFormZeroAt f n := by
  refine pnat_strong_induction fun n ih ↦ ?_
  by_cases hle : (n : ℕ) ≤ quadFormThreshold (k : ℕ)
  · exact hbase n hle
  · obtain ⟨x1, x2, x3, hx1, hx2, hx3, _, hfn⟩ :=
      exists_quadForm_reduction_step k n hk (Nat.lt_of_not_ge hle)
    have hfn := hfn f hf
    have hz1 : f x1 = 0 := ih x1 hx1
    have hz2 : f x2 = 0 := ih x2 hx2
    have hz3 : f x3 = 0 := ih x3 hx3
    rw [hz1, hz2, hz3] at hfn
    have hsq : f n ^ 2 = 0 := by simpa using hfn
    exact sq_eq_zero_iff.mp hsq

/-- Threshold extension for the linear family: if `k ≥ 2`, `f` satisfies
`IsQuadFormFunctionalEq k f`, and `IsQuadFormLinearAt k f n` holds for all
`1 ≤ n ≤ quadFormThreshold k`, then `IsQuadFormLinearAt k f n` holds for all `n : ℕ+`. -/
theorem IsQuadFormFunctionalEq.linear_of_le_threshold
    {k : ℕ+} (hk : 2 ≤ (k : ℕ)) {f : ℕ+ → ℂ} (hf : IsQuadFormFunctionalEq k f)
    (hbase : ∀ n : ℕ+, (n : ℕ) ≤ quadFormThreshold k → IsQuadFormLinearAt k f n) :
    ∀ n : ℕ+, IsQuadFormLinearAt k f n := by
  refine pnat_strong_induction fun n ih ↦ ?_
  by_cases hle : (n : ℕ) ≤ quadFormThreshold (k : ℕ)
  · exact hbase n hle
  · have hpm : f n = ((n : ℕ) : ℂ) ∨ f n = -((n : ℕ) : ℂ) := by
      obtain ⟨x1, x2, x3, hx1, hx2, hx3, hnat, hfn⟩ :=
        exists_quadForm_reduction_step k n hk (Nat.lt_of_not_ge hle)
      have hfn := hfn f hf
      have hs1 := sq_eq_of_eq_or_eq_neg (ih x1 hx1).1
      have hs2 := sq_eq_of_eq_or_eq_neg (ih x2 hx2).1
      have hs3 := sq_eq_of_eq_or_eq_neg (ih x3 hx3).1
      have hcast : ((n : ℕ) : ℂ) ^ 2 + ((k : ℕ) : ℂ) * ((x3 : ℕ) : ℂ) ^ 2 =
          ((x1 : ℕ) : ℂ) ^ 2 + ((k : ℕ) : ℂ) * ((x2 : ℕ) : ℂ) ^ 2 := by
        exact_mod_cast hnat
      have hadd : f n ^ 2 + ((k : ℕ) : ℂ) * ((x3 : ℕ) : ℂ) ^ 2 =
          ((n : ℕ) : ℂ) ^ 2 + ((k : ℕ) : ℂ) * ((x3 : ℕ) : ℂ) ^ 2 := by
        calc f n ^ 2 + ((k : ℕ) : ℂ) * ((x3 : ℕ) : ℂ) ^ 2
            = f n ^ 2 + ((k : ℕ) : ℂ) * f x3 ^ 2 := by rw [hs3]
          _ = f x1 ^ 2 + ((k : ℕ) : ℂ) * f x2 ^ 2 := hfn
          _ = ((x1 : ℕ) : ℂ) ^ 2 + ((k : ℕ) : ℂ) * ((x2 : ℕ) : ℂ) ^ 2 := by rw [hs1, hs2]
          _ = ((n : ℕ) : ℂ) ^ 2 + ((k : ℕ) : ℂ) * ((x3 : ℕ) : ℂ) ^ 2 := hcast.symm
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel hadd)
    refine ⟨hpm, ?_⟩
    rintro ⟨u, v, rfl⟩
    obtain ⟨hu, hv⟩ := pnat_lt_of_repr hk u v
    have hsu := sq_eq_of_eq_or_eq_neg (ih u hu).1
    have hsv := sq_eq_of_eq_or_eq_neg (ih v hv).1
    rw [hf u v, hsu, hsv]
    push_cast
    ring

/-- Threshold extension for the reciprocal family: if `k ≥ 2`, `f` satisfies
`IsQuadFormFunctionalEq k f`, and `IsQuadFormReciprocalAt k f n` holds for all
`1 ≤ n ≤ quadFormThreshold k`, then `IsQuadFormReciprocalAt k f n` holds for all `n : ℕ+`. -/
theorem IsQuadFormFunctionalEq.reciprocal_of_le_threshold
    {k : ℕ+} (hk : 2 ≤ (k : ℕ)) {f : ℕ+ → ℂ} (hf : IsQuadFormFunctionalEq k f)
    (hbase : ∀ n : ℕ+, (n : ℕ) ≤ quadFormThreshold k → IsQuadFormReciprocalAt k f n) :
    ∀ n : ℕ+, IsQuadFormReciprocalAt k f n := by
  refine pnat_strong_induction fun n ih ↦ ?_
  by_cases hle : (n : ℕ) ≤ quadFormThreshold (k : ℕ)
  · exact hbase n hle
  · let r : ℂ := 1 / (((k : ℕ) : ℂ) + 1)
    have hpm : f n = r ∨ f n = -r := by
      obtain ⟨x1, x2, x3, hx1, hx2, hx3, _, hfn⟩ :=
        exists_quadForm_reduction_step k n hk (Nat.lt_of_not_ge hle)
      have hfn := hfn f hf
      have hs1 := sq_eq_of_eq_or_eq_neg (ih x1 hx1).1
      have hs2 := sq_eq_of_eq_or_eq_neg (ih x2 hx2).1
      have hs3 := sq_eq_of_eq_or_eq_neg (ih x3 hx3).1
      have hadd : f n ^ 2 + ((k : ℕ) : ℂ) * r ^ 2 = r ^ 2 + ((k : ℕ) : ℂ) * r ^ 2 := by
        calc f n ^ 2 + ((k : ℕ) : ℂ) * r ^ 2
            = f n ^ 2 + ((k : ℕ) : ℂ) * f x3 ^ 2 := by rw [hs3]
          _ = f x1 ^ 2 + ((k : ℕ) : ℂ) * f x2 ^ 2 := hfn
          _ = r ^ 2 + ((k : ℕ) : ℂ) * r ^ 2 := by rw [hs1, hs2]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel hadd)
    refine ⟨hpm, ?_⟩
    rintro ⟨u, v, rfl⟩
    obtain ⟨hu, hv⟩ := pnat_lt_of_repr hk u v
    have hsu := sq_eq_of_eq_or_eq_neg (ih u hu).1
    have hsv := sq_eq_of_eq_or_eq_neg (ih v hv).1
    have hk_ne : (((k : ℕ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (k : ℕ) + 1 ≠ 0)
    rw [hf u v, hsu, hsv]
    field_simp
    ring

/-- Three-way threshold-extension characterization for solutions `f : ℕ+ → ℂ` of
`f (u ^ 2 + k * v ^ 2) = f u ^ 2 + k * f v ^ 2` with `k ≥ 2`: if any of the three canonical
solution families holds on `1 ≤ n ≤ quadFormThreshold k`, then the corresponding family holds for
all `n : ℕ+`. -/
theorem IsQuadFormFunctionalEq.trichotomy_of_le_threshold
    {k : ℕ+} (hk : 2 ≤ (k : ℕ)) {f : ℕ+ → ℂ} (hf : IsQuadFormFunctionalEq k f) :
    ((∀ n : ℕ+, (n : ℕ) ≤ quadFormThreshold k → IsQuadFormZeroAt f n) →
      ∀ n : ℕ+, IsQuadFormZeroAt f n) ∧
    ((∀ n : ℕ+, (n : ℕ) ≤ quadFormThreshold k → IsQuadFormLinearAt k f n) →
      ∀ n : ℕ+, IsQuadFormLinearAt k f n) ∧
    ((∀ n : ℕ+, (n : ℕ) ≤ quadFormThreshold k → IsQuadFormReciprocalAt k f n) →
      ∀ n : ℕ+, IsQuadFormReciprocalAt k f n) :=
  ⟨hf.eq_zero_of_le_threshold hk, hf.linear_of_le_threshold hk, hf.reciprocal_of_le_threshold hk⟩

/-- Disjunctive form of the threshold-extension theorem: if `k ≥ 2`, `f` solves the quadratic
functional equation, and at least one of the three canonical solution families holds on
`1 ≤ n ≤ quadFormThreshold k`, then at least one of the three families holds for all `n : ℕ+`. -/
theorem IsQuadFormFunctionalEq.or_of_le_threshold
    {k : ℕ+} (hk : 2 ≤ (k : ℕ)) {f : ℕ+ → ℂ} (hf : IsQuadFormFunctionalEq k f)
    (hbase :
      (∀ n : ℕ+, (n : ℕ) ≤ quadFormThreshold k → IsQuadFormZeroAt f n) ∨
      (∀ n : ℕ+, (n : ℕ) ≤ quadFormThreshold k → IsQuadFormLinearAt k f n) ∨
      (∀ n : ℕ+, (n : ℕ) ≤ quadFormThreshold k → IsQuadFormReciprocalAt k f n)) :
    (∀ n : ℕ+, IsQuadFormZeroAt f n) ∨
    (∀ n : ℕ+, IsQuadFormLinearAt k f n) ∨
    (∀ n : ℕ+, IsQuadFormReciprocalAt k f n) := by
  rcases hbase with h1 | h2 | h3
  · exact Or.inl (hf.eq_zero_of_le_threshold hk h1)
  · exact Or.inr (Or.inl (hf.linear_of_le_threshold hk h2))
  · exact Or.inr (Or.inr (hf.reciprocal_of_le_threshold hk h3))

/-! ### 3. Canonical Open Conjecture -/

/-- The You--Chen--Yuan--Shen conjecture at a fixed parameter `k : ℕ+`: every arithmetic function
`f : ℕ+ → ℂ` satisfying `f (u ^ 2 + k * v ^ 2) = f u ^ 2 + k * f v ^ 2` for all `u, v : ℕ+`
belongs globally to the zero family, the linear family, or the reciprocal family. -/
def YouChenYuanShenConjectureAt (k : ℕ+) : Prop :=
  ∀ f : ℕ+ → ℂ, IsQuadFormFunctionalEq k f →
    (∀ n : ℕ+, IsQuadFormZeroAt f n) ∨
    (∀ n : ℕ+, IsQuadFormLinearAt k f n) ∨
    (∀ n : ℕ+, IsQuadFormReciprocalAt k f n)

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.YouChenYuanShenConjectureAt`. -/
theorem youChenYuanShenConjectureAt_def (k : ℕ+) :
    YouChenYuanShenConjectureAt k ↔
      ∀ f : ℕ+ → ℂ, IsQuadFormFunctionalEq k f →
        (∀ n : ℕ+, IsQuadFormZeroAt f n) ∨
        (∀ n : ℕ+, IsQuadFormLinearAt k f n) ∨
        (∀ n : ℕ+, IsQuadFormReciprocalAt k f n) :=
  Iff.rfl

/-- Unfolding equivalence for `PaperLib.ArithmeticFunction.YouChenYuanShenConjectureAt`. -/
theorem youChenYuanShenConjectureAt_iff (k : ℕ+) :
    YouChenYuanShenConjectureAt k ↔
      ∀ f : ℕ+ → ℂ,
        (∀ u v : ℕ+, f (u ^ 2 + k * v ^ 2) = f u ^ 2 + ((k : ℕ) : ℂ) * f v ^ 2) →
        (∀ n : ℕ+, f n = 0) ∨
        (∀ n : ℕ+, IsQuadFormLinearAt k f n) ∨
        (∀ n : ℕ+, IsQuadFormReciprocalAt k f n) :=
  Iff.rfl

/-- Full You--Chen--Yuan--Shen conjecture across all positive integer parameters `k : ℕ+` (proposed
by L. You, Y. Chen, P. Yuan, and J. Shen, 2016). -/
def YouChenYuanShenConjecture : Prop :=
  ∀ k : ℕ+, YouChenYuanShenConjectureAt k

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.YouChenYuanShenConjecture`. -/
theorem youChenYuanShenConjecture_def :
    YouChenYuanShenConjecture ↔ ∀ k : ℕ+, YouChenYuanShenConjectureAt k :=
  Iff.rfl

/-- Unfolding equivalence for `PaperLib.ArithmeticFunction.YouChenYuanShenConjecture`. -/
theorem youChenYuanShenConjecture_iff :
    YouChenYuanShenConjecture ↔
      ∀ k : ℕ+, ∀ f : ℕ+ → ℂ, IsQuadFormFunctionalEq k f →
        (∀ n : ℕ+, IsQuadFormZeroAt f n) ∨
        (∀ n : ℕ+, IsQuadFormLinearAt k f n) ∨
        (∀ n : ℕ+, IsQuadFormReciprocalAt k f n) :=
  Iff.rfl

/-! ### 4. Converse Validity and Explicit Solutions -/

/-- The identically zero function satisfies `IsQuadFormFunctionalEq k` for every `k : ℕ+`. -/
theorem isQuadFormFunctionalEq_zero (k : ℕ+) :
    IsQuadFormFunctionalEq k (fun _ ↦ 0) := by
  intro u v
  simp

/-- Every function belonging to the linear solution family (with arbitrary independent sign choices
on unrepresented positive integers) satisfies `IsQuadFormFunctionalEq k`. -/
theorem isQuadFormFunctionalEq_of_linear {k : ℕ+} {f : ℕ+ → ℂ}
    (hf : ∀ n : ℕ+, IsQuadFormLinearAt k f n) :
    IsQuadFormFunctionalEq k f := by
  intro u v
  have hrep : IsQuadFormRepresented k (u ^ 2 + k * v ^ 2) := ⟨u, v, rfl⟩
  have hlhs : f (u ^ 2 + k * v ^ 2) = (((u ^ 2 + k * v ^ 2 : ℕ+) : ℕ) : ℂ) :=
    (hf (u ^ 2 + k * v ^ 2)).2 hrep
  have hsu := sq_eq_of_eq_or_eq_neg (hf u).1
  have hsv := sq_eq_of_eq_or_eq_neg (hf v).1
  rw [hlhs, hsu, hsv]
  push_cast
  ring

/-- Every function belonging to the reciprocal solution family (with arbitrary independent sign
choices on unrepresented positive integers) satisfies `IsQuadFormFunctionalEq k`. -/
theorem isQuadFormFunctionalEq_of_reciprocal {k : ℕ+} {f : ℕ+ → ℂ}
    (hf : ∀ n : ℕ+, IsQuadFormReciprocalAt k f n) :
    IsQuadFormFunctionalEq k f := by
  intro u v
  have hrep : IsQuadFormRepresented k (u ^ 2 + k * v ^ 2) := ⟨u, v, rfl⟩
  have hlhs : f (u ^ 2 + k * v ^ 2) = 1 / (((k : ℕ) : ℂ) + 1) :=
    (hf (u ^ 2 + k * v ^ 2)).2 hrep
  have hsu := sq_eq_of_eq_or_eq_neg (hf u).1
  have hsv := sq_eq_of_eq_or_eq_neg (hf v).1
  have hk_ne : (((k : ℕ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (k : ℕ) + 1 ≠ 0)
  rw [hlhs, hsu, hsv]
  field_simp
  ring

/-- Mixed-sign witness: flipping the sign at the unrepresented integer `n = 1` in the linear
family (`f 1 = -1` and `f n = n` for `n ≥ 2`) produces a genuine solution of
`IsQuadFormFunctionalEq k` for every `k : ℕ+`. -/
theorem isQuadFormFunctionalEq_signedLinear (k : ℕ+) :
    IsQuadFormFunctionalEq k (fun n ↦ if n = 1 then -1 else ((n : ℕ) : ℂ)) := by
  refine isQuadFormFunctionalEq_of_linear fun n ↦ ?_
  by_cases hn : n = 1
  · subst hn
    refine ⟨Or.inr (by norm_num), ?_⟩
    rintro ⟨u, v, huv⟩
    have hcoe : (1 : ℕ) = (u : ℕ) ^ 2 + (k : ℕ) * (v : ℕ) ^ 2 := by
      simpa using congrArg PNat.val huv
    have hu : 1 ≤ (u : ℕ) := u.pos
    have hv : 1 ≤ (v : ℕ) := v.pos
    have hk : 1 ≤ (k : ℕ) := k.pos
    nlinarith
  · simp [isQuadFormLinearAt_iff, hn]

end PaperLib.ArithmeticFunction
