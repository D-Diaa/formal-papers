module

public import PaperLib.NumberTheory.LSeries.LambertSeries.Basic
public import Mathlib.NumberTheory.Divisors

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
# Central Divisors and the Alternating Triangular Divisor-Progression Identity

For a positive integer $n$, a divisor $x \mid n$ is *central* (`PaperLib.Nat.centralDivisors`)
when $\sqrt{n / 2} \le x < \sqrt{2 n}$, equivalently $n \le 2 x^2$ and $x^2 < 2 n$. This module
develops the finite-set combinatorics of central divisors, subquadratic factorizations
$n = a (a + b)$ with $1 \le b \le a - 1$ (`PaperLib.Nat.subquadFactorPairs`), positive square and
double-square roots (`PaperLib.Nat.posSqRootSet`, `PaperLib.Nat.posDoubleSqRootSet`), Hecke
upper-cone representations $n = a^2 + a b$ with $0 \le b \le a$ (`PaperLib.Nat.heckeUpperPairs`),
the parity characterization of `#(centralDivisors n)`, and the Andrews–Chan–Kim–Osburn alternating
triangular divisor-progression identity equating
$\sum_{\substack{1 \le m \le n \\ m(m+1)/2 \le n \\ m \mid (n - m(m+1)/2)}} (-1)^{m + 1}$
to the number of central divisors of $n$.

## Main definitions

* `PaperLib.Nat.centralDivisors`: the finset of divisors $x \mid n$ satisfying $n \le 2 x^2$ and
  $x^2 < 2 n$.
* `PaperLib.Nat.subquadFactorPairs`: the finset of pairs $(a, b)$ with $1 \le a$,
  $1 \le b \le a - 1$, and $n = a(a + b)$.
* `PaperLib.Nat.posSqRootSet`: the finset of positive integers $x$ with $n = x^2$.
* `PaperLib.Nat.posDoubleSqRootSet`: the finset of positive integers $x$ with $n = 2 x^2$.
* `PaperLib.Nat.heckeUpperPairs`: the finset of pairs $(a, b)$ with $1 \le a$, $0 \le b \le a$,
  and $n = a^2 + a b$.

## Main results

* `PaperLib.Nat.posSqRootSet_eq_empty_or_posDoubleSqRootSet_eq_empty`: mutual exclusivity of square
  and double-square representations for positive integers.
* `PaperLib.Nat.card_heckeUpperPairs_eq`,
  `PaperLib.Nat.card_centralDivisors_eq_add_card_heckeUpperPairs`,
  `PaperLib.Nat.card_centralDivisors_eq`: exact cardinality decompositions of Hecke upper pairs and
  central divisors.
* `PaperLib.Nat.odd_card_centralDivisors_iff`, `PaperLib.Nat.even_card_centralDivisors_iff`: parity
  criteria for `#(centralDivisors n)` in terms of squares and double squares.
* `PaperLib.Nat.sum_altTriangularDivisors_eq_card_centralDivisors`,
  `PaperLib.PowerSeries.shiftedLambertSeries_altTriangular_eq`: the alternating triangular
  divisor-progression sum equals `((centralDivisors n).card : ℤ)`, and the corresponding shifted
  formal Lambert series in `PowerSeries ℤ` equals
  `PowerSeries.mk (fun n ↦ ((centralDivisors n).card : ℤ))`.

## References

* G. E. Andrews, *The Theory of Partitions*, Cambridge University Press, 1984.
* G. E. Andrews, *Bailey chains and generalized Lambert series: I. Four identities of Ramanujan*,
  Illinois J. Math. 36 (1992), 251–274.
* S. H. Chan, *Generalized Lambert series identities*, Proc. London Math. Soc. 91 (2005), 598–622.
* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, Oxford University Press,
  2008.
* T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976.
-/

public section

namespace PaperLib

namespace Nat

/-! ### Central divisors and quadratic representation finsets -/

/-- The finite set of central divisors of `n`, consisting of all divisors `x` of `n` (with
`n ≠ 0`) satisfying `n ≤ 2 * (x * x)` and `x * x < 2 * n`. By convention `centralDivisors 0`
is empty. -/
@[expose] def centralDivisors (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun x ↦ n ≤ 2 * (x * x) ∧ x * x < 2 * n)

/-- Definitional unfolding of `PaperLib.Nat.centralDivisors`. -/
theorem centralDivisors_def (n : ℕ) :
    centralDivisors n = n.divisors.filter (fun x ↦ n ≤ 2 * (x * x) ∧ x * x < 2 * n) :=
  rfl

@[simp, grind =]
theorem mem_centralDivisors {n x : ℕ} :
    x ∈ centralDivisors n ↔ x ∣ n ∧ n ≠ 0 ∧ n ≤ 2 * (x * x) ∧ x * x < 2 * n := by
  simp [centralDivisors, and_assoc]

@[simp, grind =]
theorem centralDivisors_zero : centralDivisors 0 = ∅ := by
  simp [centralDivisors]

@[simp, grind =]
theorem centralDivisors_one : centralDivisors 1 = {1} := by
  decide

/-- Every central divisor of `n` is strictly positive. -/
theorem pos_of_mem_centralDivisors {n x : ℕ} (hx : x ∈ centralDivisors n) : 0 < x := by
  obtain ⟨_, _, hle, _⟩ := mem_centralDivisors.mp hx
  rcases eq_or_ne x 0 with rfl | hx0
  · omega
  · exact Nat.pos_of_ne_zero hx0

/-- Every central divisor of `n` is bounded above by `n`. -/
theorem le_of_mem_centralDivisors {n x : ℕ} (hx : x ∈ centralDivisors n) : x ≤ n := by
  obtain ⟨hdvd, hn, _, _⟩ := mem_centralDivisors.mp hx
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd

/-- The finite set of subquadratic factor pairs `(a, b)` of `n` satisfying `1 ≤ a`, `1 ≤ b`,
`b + 1 ≤ a`, and `n = a * (a + b)`. -/
@[expose] def subquadFactorPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
    (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 + 1 ≤ p.1 ∧ n = p.1 * (p.1 + p.2))

/-- Definitional unfolding of `PaperLib.Nat.subquadFactorPairs`. -/
theorem subquadFactorPairs_def (n : ℕ) :
    subquadFactorPairs n =
      ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
        (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 + 1 ≤ p.1 ∧ n = p.1 * (p.1 + p.2)) :=
  rfl

/-- Membership in `PaperLib.Nat.subquadFactorPairs` written with the strict-gap inequality
`p.2 + 1 ≤ p.1`. -/
theorem mem_subquadFactorPairs_add_one {n : ℕ} {p : ℕ × ℕ} :
    p ∈ subquadFactorPairs n ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 + 1 ≤ p.1 ∧ n = p.1 * (p.1 + p.2) := by
  simp only [subquadFactorPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun ⟨hp1, hp2, hlt, hn⟩ ↦ ⟨⟨⟨hp1, ?_⟩, ⟨hp2, ?_⟩⟩, hp1, hp2, hlt, hn⟩⟩
  · have hle : p.1 * 1 ≤ p.1 * (p.1 + p.2) := Nat.mul_le_mul_left p.1 (by omega)
    omega
  · have hle : p.1 * 1 ≤ p.1 * (p.1 + p.2) := Nat.mul_le_mul_left p.1 (by omega)
    omega

@[simp, grind =]
theorem mem_subquadFactorPairs {n : ℕ} {p : ℕ × ℕ} :
    p ∈ subquadFactorPairs n ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ p.1 - 1 ∧ n = p.1 * (p.1 + p.2) := by
  rw [mem_subquadFactorPairs_add_one]
  omega

@[simp, grind =]
theorem subquadFactorPairs_zero : subquadFactorPairs 0 = ∅ := by
  decide

/-- The finite set (of cardinality at most `1`) of positive integer square roots `x ≥ 1` of `n`
satisfying `n = x * x`. -/
@[expose] def posSqRootSet (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun x ↦ n = x * x)

/-- Definitional unfolding of `PaperLib.Nat.posSqRootSet`. -/
theorem posSqRootSet_def (n : ℕ) :
    posSqRootSet n = (Finset.Icc 1 n).filter (fun x ↦ n = x * x) :=
  rfl

@[simp, grind =]
theorem mem_posSqRootSet {n x : ℕ} : x ∈ posSqRootSet n ↔ 1 ≤ x ∧ n = x * x := by
  simp only [posSqRootSet, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨⟨hx, _⟩, hn⟩ ↦ ⟨hx, hn⟩, fun ⟨hx, hn⟩ ↦ ⟨⟨hx, ?_⟩, hn⟩⟩
  have hle : x * 1 ≤ x * x := Nat.mul_le_mul_left x hx
  omega

@[simp, grind =]
theorem posSqRootSet_zero : posSqRootSet 0 = ∅ := by
  decide

/-- At most one positive integer `x` satisfies `n = x * x`. -/
theorem card_posSqRootSet_le_one (n : ℕ) : (posSqRootSet n).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  obtain ⟨_, hna⟩ := mem_posSqRootSet.mp ha
  obtain ⟨_, hnb⟩ := mem_posSqRootSet.mp hb
  exact Nat.mul_self_inj.mp (hna.symm.trans hnb)

/-- `posSqRootSet n` is nonempty if and only if `n = x ^ 2` for some integer `x ≥ 1`. -/
theorem posSqRootSet_nonempty_iff (n : ℕ) :
    (posSqRootSet n).Nonempty ↔ ∃ x : ℕ, 1 ≤ x ∧ n = x ^ 2 := by
  simp [Finset.Nonempty, sq]

/-- The finite set (of cardinality at most `1`) of positive integers `x ≥ 1` satisfying
`n = 2 * (x * x)`. -/
@[expose] def posDoubleSqRootSet (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun x ↦ n = 2 * (x * x))

/-- Definitional unfolding of `PaperLib.Nat.posDoubleSqRootSet`. -/
theorem posDoubleSqRootSet_def (n : ℕ) :
    posDoubleSqRootSet n = (Finset.Icc 1 n).filter (fun x ↦ n = 2 * (x * x)) :=
  rfl

@[simp, grind =]
theorem mem_posDoubleSqRootSet {n x : ℕ} :
    x ∈ posDoubleSqRootSet n ↔ 1 ≤ x ∧ n = 2 * (x * x) := by
  simp only [posDoubleSqRootSet, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨⟨hx, _⟩, hn⟩ ↦ ⟨hx, hn⟩, fun ⟨hx, hn⟩ ↦ ⟨⟨hx, ?_⟩, hn⟩⟩
  have hle : x * 1 ≤ x * x := Nat.mul_le_mul_left x hx
  omega

@[simp, grind =]
theorem posDoubleSqRootSet_zero : posDoubleSqRootSet 0 = ∅ := by
  decide

/-- At most one positive integer `x` satisfies `n = 2 * (x * x)`. -/
theorem card_posDoubleSqRootSet_le_one (n : ℕ) : (posDoubleSqRootSet n).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  obtain ⟨_, hna⟩ := mem_posDoubleSqRootSet.mp ha
  obtain ⟨_, hnb⟩ := mem_posDoubleSqRootSet.mp hb
  have hab : a * a = b * b := by omega
  exact Nat.mul_self_inj.mp hab

/-- `posDoubleSqRootSet n` is nonempty if and only if `n = 2 * x ^ 2` for some integer `x ≥ 1`. -/
theorem posDoubleSqRootSet_nonempty_iff (n : ℕ) :
    (posDoubleSqRootSet n).Nonempty ↔ ∃ x : ℕ, 1 ≤ x ∧ n = 2 * x ^ 2 := by
  simp [Finset.Nonempty, sq]

private lemma mul_self_ne_two_mul_self :
    ∀ x : ℕ, 1 ≤ x → ∀ y : ℕ, x * x ≠ 2 * (y * y) := by
  intro x
  refine Nat.strongRecOn x fun x ih hx y hxy ↦ ?_
  rcases Nat.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk1 : 1 ≤ k := by omega
    have hkx : k < k + k := by omega
    have hy : y * y = 2 * (k * k) := by
      have hring : (k + k) * (k + k) = 2 * (2 * (k * k)) := by ring
      omega
    rcases Nat.even_or_odd y with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hkm : k * k = 2 * (m * m) := by
        have hring : (m + m) * (m + m) = 2 * (2 * (m * m)) := by ring
        omega
      exact ih k hkx hk1 m hkm
    · have hring : (2 * m + 1) * (2 * m + 1) = 2 * (2 * (m * m + m)) + 1 := by ring
      omega
  · have hring : (2 * k + 1) * (2 * k + 1) = 2 * (2 * (k * k + k)) + 1 := by ring
    omega

/-- No positive integer is simultaneously a square and twice a square: at least one of
`posSqRootSet n` and `posDoubleSqRootSet n` is empty. -/
theorem posSqRootSet_eq_empty_or_posDoubleSqRootSet_eq_empty (n : ℕ) :
    posSqRootSet n = ∅ ∨ posDoubleSqRootSet n = ∅ := by
  by_contra! h
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h
  obtain ⟨hx1, hnx⟩ := mem_posSqRootSet.mp hx
  obtain ⟨_, hny⟩ := mem_posDoubleSqRootSet.mp hy
  exact mul_self_ne_two_mul_self x hx1 y (hnx.symm.trans hny)

/-- The combined square and double-square root count
`#(posSqRootSet n) + #(posDoubleSqRootSet n)` is at most `1`. -/
theorem card_posSqRootSet_add_card_posDoubleSqRootSet_le_one (n : ℕ) :
    (posSqRootSet n).card + (posDoubleSqRootSet n).card ≤ 1 := by
  rcases posSqRootSet_eq_empty_or_posDoubleSqRootSet_eq_empty n with hB | hC
  · rw [hB, Finset.card_empty, zero_add]
    exact card_posDoubleSqRootSet_le_one n
  · rw [hC, Finset.card_empty, add_zero]
    exact card_posSqRootSet_le_one n

/-- `#(posSqRootSet n) + #(posDoubleSqRootSet n) = 1` if and only if `n` is a positive square or
twice a positive square. -/
theorem card_posSqRootSet_add_card_posDoubleSqRootSet_eq_one_iff (n : ℕ) :
    (posSqRootSet n).card + (posDoubleSqRootSet n).card = 1 ↔
      (∃ x : ℕ, 1 ≤ x ∧ n = x ^ 2) ∨ (∃ x : ℕ, 1 ≤ x ∧ n = 2 * x ^ 2) := by
  rw [← posSqRootSet_nonempty_iff, ← posDoubleSqRootSet_nonempty_iff,
    ← Finset.card_pos, ← Finset.card_pos]
  have hle := card_posSqRootSet_add_card_posDoubleSqRootSet_le_one n
  omega

/-- The finite set of Hecke upper-cone pairs `(a, b)` of `n` satisfying `1 ≤ a`, `b ≤ a`, and
`n = a * a + a * b`. -/
@[expose] def heckeUpperPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 n) ×ˢ (Finset.Icc 0 n)).filter
    (fun p ↦ 1 ≤ p.1 ∧ p.2 ≤ p.1 ∧ n = p.1 * p.1 + p.1 * p.2)

/-- Definitional unfolding of `PaperLib.Nat.heckeUpperPairs`. -/
theorem heckeUpperPairs_def (n : ℕ) :
    heckeUpperPairs n =
      ((Finset.Icc 1 n) ×ˢ (Finset.Icc 0 n)).filter
        (fun p ↦ 1 ≤ p.1 ∧ p.2 ≤ p.1 ∧ n = p.1 * p.1 + p.1 * p.2) :=
  rfl

@[simp, grind =]
theorem mem_heckeUpperPairs {n : ℕ} {p : ℕ × ℕ} :
    p ∈ heckeUpperPairs n ↔ 1 ≤ p.1 ∧ p.2 ≤ p.1 ∧ n = p.1 * p.1 + p.1 * p.2 := by
  simp only [heckeUpperPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, zero_le,
    true_and]
  refine ⟨fun h ↦ h.2, fun ⟨hp1, hle, hn⟩ ↦ ⟨⟨⟨hp1, ?_⟩, ?_⟩, hp1, hle, hn⟩⟩
  · have ha : p.1 * 1 ≤ p.1 * p.1 := Nat.mul_le_mul_left p.1 hp1
    omega
  · have ha : p.1 * 1 ≤ p.1 * p.1 := Nat.mul_le_mul_left p.1 hp1
    omega

@[simp, grind =]
theorem heckeUpperPairs_zero : heckeUpperPairs 0 = ∅ := by
  decide

/-! ### Cardinality decompositions and parity of central divisors -/

/-- Decomposing `heckeUpperPairs n` into the boundary rays `b = 0` (`n = a ^ 2`), `b = a`
(`n = 2 a ^ 2`), and the strict interior `1 ≤ b ≤ a - 1` yields `#(subquadFactorPairs n) +
#(posSqRootSet n) + #(posDoubleSqRootSet n)`. -/
theorem card_heckeUpperPairs_eq (n : ℕ) :
    (heckeUpperPairs n).card =
      (subquadFactorPairs n).card + (posSqRootSet n).card + (posDoubleSqRootSet n).card := by
  have hpart1 :=
    Finset.card_filter_add_card_filter_not (s := heckeUpperPairs n) (fun p ↦ p.2 = 0)
  have hpart2 :=
    Finset.card_filter_add_card_filter_not
      (s := (heckeUpperPairs n).filter (fun p ↦ ¬p.2 = 0)) (fun p ↦ p.2 = p.1)
  have hzero : ((heckeUpperPairs n).filter (fun p ↦ p.2 = 0)).card = (posSqRootSet n).card := by
    refine Finset.card_bij' (fun p _ ↦ p.1) (fun x _ ↦ (x, 0)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp', hp0⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, _, hn⟩ := mem_heckeUpperPairs.mp hp'
      exact mem_posSqRootSet.mpr ⟨hp1, by rw [hp0, mul_zero, add_zero] at hn; exact hn⟩
    · intro x hx
      obtain ⟨hx1, hnx⟩ := mem_posSqRootSet.mp hx
      exact Finset.mem_filter.mpr ⟨mem_heckeUpperPairs.mpr ⟨hx1, Nat.zero_le x, by simpa using hnx⟩,
        rfl⟩
    · intro ⟨a, b⟩ hp
      obtain ⟨_, hb0⟩ := Finset.mem_filter.mp hp
      exact Prod.ext rfl hb0.symm
    · intro _ _; rfl
  have hdiag :
      (((heckeUpperPairs n).filter (fun p ↦ ¬p.2 = 0)).filter (fun p ↦ p.2 = p.1)).card =
        (posDoubleSqRootSet n).card := by
    refine Finset.card_bij' (fun p _ ↦ p.1) (fun x _ ↦ (x, x)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp', hpeq⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp'', _⟩ := Finset.mem_filter.mp hp'
      obtain ⟨hp1, _, hn⟩ := mem_heckeUpperPairs.mp hp''
      exact mem_posDoubleSqRootSet.mpr ⟨hp1, by rw [hpeq] at hn; omega⟩
    · intro x hx
      obtain ⟨hx1, hnx⟩ := mem_posDoubleSqRootSet.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_heckeUpperPairs.mpr
        ⟨hx1, le_rfl, by dsimp only; omega⟩, by dsimp only; omega⟩, rfl⟩
    · intro ⟨a, b⟩ hp
      obtain ⟨_, hba⟩ := Finset.mem_filter.mp hp
      exact Prod.ext rfl hba.symm
    · intro _ _; rfl
  have hint :
      ((heckeUpperPairs n).filter (fun p ↦ ¬p.2 = 0)).filter (fun p ↦ ¬p.2 = p.1) =
        subquadFactorPairs n := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, mem_heckeUpperPairs, mem_subquadFactorPairs_add_one,
      Nat.mul_add]
    omega
  rw [← hint]
  omega

/-- Splitting central divisors `x ∈ centralDivisors n` according to whether `x ≤ n / x` or
`n / x < x` identifies `#(centralDivisors n)` with
`#(subquadFactorPairs n) + #(heckeUpperPairs n)`. -/
theorem card_centralDivisors_eq_add_card_heckeUpperPairs (n : ℕ) :
    (centralDivisors n).card = (subquadFactorPairs n).card + (heckeUpperPairs n).card := by
  have hpart :=
    Finset.card_filter_add_card_filter_not (s := centralDivisors n) (fun x ↦ x ≤ n / x)
  have hle :
      ((centralDivisors n).filter (fun x ↦ x ≤ n / x)).card = (heckeUpperPairs n).card := by
    refine Finset.card_bij' (fun x _ ↦ (x, n / x - x)) (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx', hxdiv⟩ := Finset.mem_filter.mp hx
      have hxpos : 0 < x := pos_of_mem_centralDivisors hx'
      obtain ⟨hdvd, _, hlo, _⟩ := mem_centralDivisors.mp hx'
      have hmul : x * (n / x) = n := Nat.mul_div_cancel' hdvd
      have hdiff : n / x - x ≤ x := by
        have h2x : x * (n / x) ≤ x * (2 * x) := by
          calc
            x * (n / x) = n := hmul
            _ ≤ 2 * (x * x) := hlo
            _ = x * (2 * x) := by ring
        have hdivle : n / x ≤ 2 * x := Nat.le_of_mul_le_mul_left h2x hxpos
        omega
      refine mem_heckeUpperPairs.mpr ⟨hxpos, hdiff, ?_⟩
      calc
        n = x * (n / x) := hmul.symm
        _ = x * (x + (n / x - x)) := by rw [Nat.add_sub_of_le hxdiv]
        _ = x * x + x * (n / x - x) := Nat.mul_add x x (n / x - x)
    · intro ⟨a, b⟩ hp
      obtain ⟨ha1, hba, hn⟩ := mem_heckeUpperPairs.mp hp
      dsimp only at ha1 hba hn ⊢
      have hmul : n = a * (a + b) := by rw [hn, Nat.mul_add]
      have hdvd : a ∣ n := ⟨a + b, hmul⟩
      have hn0 : n ≠ 0 := by
        have h1 : 1 ≤ a * a := Nat.mul_le_mul ha1 ha1
        omega
      have hlo : n ≤ 2 * (a * a) := by
        have hab : a * b ≤ a * a := Nat.mul_le_mul_left a hba
        omega
      have hhi : a * a < 2 * n := by
        have h1 : 1 ≤ a * a := Nat.mul_le_mul ha1 ha1
        omega
      have hdiv : n / a = a + b := Nat.div_eq_of_eq_mul_right ha1 hmul
      exact Finset.mem_filter.mpr ⟨mem_centralDivisors.mpr ⟨hdvd, hn0, hlo, hhi⟩, by omega⟩
    · intro _ _; rfl
    · intro ⟨a, b⟩ hp
      obtain ⟨ha1, _, hn⟩ := mem_heckeUpperPairs.mp hp
      dsimp only at ha1 hn ⊢
      have hdiv : n / a = a + b := Nat.div_eq_of_eq_mul_right ha1 (by rw [hn, Nat.mul_add])
      exact Prod.ext rfl (by omega)
  have hgt :
      ((centralDivisors n).filter (fun x ↦ ¬x ≤ n / x)).card = (subquadFactorPairs n).card := by
    refine Finset.card_bij' (fun x _ ↦ (n / x, x - n / x)) (fun p _ ↦ p.1 + p.2) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx', hnotle⟩ := Finset.mem_filter.mp hx
      have hxpos : 0 < x := pos_of_mem_centralDivisors hx'
      obtain ⟨hdvd, hn0, _, hhi⟩ := mem_centralDivisors.mp hx'
      have hmul : x * (n / x) = n := Nat.mul_div_cancel' hdvd
      have hypos : 1 ≤ n / x := by
        rcases eq_or_ne (n / x) 0 with hy0 | hy0
        · rw [hy0, mul_zero] at hmul
          exact absurd hmul.symm hn0
        · exact Nat.one_le_iff_ne_zero.mpr hy0
      have hxlt2y : x < 2 * (n / x) := by
        have h2y : x * x < x * (2 * (n / x)) := by
          calc
            x * x < 2 * n := hhi
            _ = 2 * (x * (n / x)) := by rw [hmul]
            _ = x * (2 * (n / x)) := by ring
        exact (Nat.mul_lt_mul_left hxpos).mp h2y
      refine mem_subquadFactorPairs_add_one.mpr ⟨hypos, by omega, by omega, ?_⟩
      have hxy : n / x + (x - n / x) = x := Nat.add_sub_of_le (by omega)
      rw [hxy, mul_comm, hmul]
    · intro ⟨a, b⟩ hp
      obtain ⟨ha1, hb1, hba, hn⟩ := mem_subquadFactorPairs_add_one.mp hp
      dsimp only at ha1 hb1 hba hn ⊢
      have hxpos : 0 < a + b := by omega
      have hdvd : a + b ∣ n := ⟨a, by rw [hn, mul_comm]⟩
      have hn0 : n ≠ 0 := by
        have h1 : 1 * 1 ≤ a * (a + b) := Nat.mul_le_mul ha1 hxpos
        omega
      have hlo : n ≤ 2 * ((a + b) * (a + b)) := by
        have hle1 : a * (a + b) ≤ (a + b) * (a + b) := Nat.mul_le_mul_right (a + b) (by omega)
        omega
      have hhi : (a + b) * (a + b) < 2 * n := by
        have hlt : a + b < 2 * a := by omega
        calc
          (a + b) * (a + b) < (2 * a) * (a + b) := (Nat.mul_lt_mul_right hxpos).mpr hlt
          _ = 2 * (a * (a + b)) := by ring
          _ = 2 * n := by rw [← hn]
      have hdiv : n / (a + b) = a := Nat.div_eq_of_eq_mul_left hxpos hn
      exact Finset.mem_filter.mpr ⟨mem_centralDivisors.mpr ⟨hdvd, hn0, hlo, hhi⟩, by omega⟩
    · intro x hx
      obtain ⟨_, hnotle⟩ := Finset.mem_filter.mp hx
      omega
    · intro ⟨a, b⟩ hp
      obtain ⟨ha1, hb1, _, hn⟩ := mem_subquadFactorPairs_add_one.mp hp
      dsimp only at ha1 hb1 hn ⊢
      have hxpos : 0 < a + b := by omega
      have hdiv : n / (a + b) = a := Nat.div_eq_of_eq_mul_left hxpos hn
      exact Prod.ext hdiv (by omega)
  omega

/-- The number of central divisors of `n` equals
`2 * #(subquadFactorPairs n) + #(posSqRootSet n) + #(posDoubleSqRootSet n)`. -/
theorem card_centralDivisors_eq (n : ℕ) :
    (centralDivisors n).card =
      2 * (subquadFactorPairs n).card + (posSqRootSet n).card + (posDoubleSqRootSet n).card := by
  rw [card_centralDivisors_eq_add_card_heckeUpperPairs, card_heckeUpperPairs_eq]
  omega

/-- The number of central divisors of `n` is odd if and only if `n` is a positive square `x ^ 2`
or twice a positive square `2 * x ^ 2`. -/
theorem odd_card_centralDivisors_iff (n : ℕ) :
    Odd (centralDivisors n).card ↔
      (∃ x : ℕ, 1 ≤ x ∧ n = x ^ 2) ∨ (∃ x : ℕ, 1 ≤ x ∧ n = 2 * x ^ 2) := by
  rw [← posSqRootSet_nonempty_iff, ← posDoubleSqRootSet_nonempty_iff,
    ← Finset.card_pos, ← Finset.card_pos, card_centralDivisors_eq]
  have hle1 := card_posSqRootSet_le_one n
  have hle2 := card_posDoubleSqRootSet_le_one n
  have hdisj : (posSqRootSet n).card = 0 ∨ (posDoubleSqRootSet n).card = 0 := by
    rcases posSqRootSet_eq_empty_or_posDoubleSqRootSet_eq_empty n with h | h
    · exact Or.inl (Finset.card_eq_zero.mpr h)
    · exact Or.inr (Finset.card_eq_zero.mpr h)
  rw [Nat.odd_iff]
  omega

/-- The number of central divisors of `n` is even if and only if `n` is neither a positive square
nor twice a positive square. -/
theorem even_card_centralDivisors_iff (n : ℕ) :
    Even (centralDivisors n).card ↔
      (∀ x : ℕ, 1 ≤ x → n ≠ x ^ 2) ∧ (∀ x : ℕ, 1 ≤ x → n ≠ 2 * x ^ 2) := by
  rw [← Nat.not_odd_iff_even, odd_card_centralDivisors_iff]
  push Not
  rfl

/-! ### Alternating triangular divisor-progression identity -/

private def altTriangularIndexSet (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun m ↦ m * (m + 1) / 2 ≤ n ∧ m ∣ (n - m * (m + 1) / 2))

private lemma mem_altTriangularIndexSet_iff_mul {n m : ℕ} :
    m ∈ altTriangularIndexSet n ↔
      1 ≤ m ∧ m * (2 * n / m) = 2 * n ∧ m < 2 * n / m ∧ Odd (m + 2 * n / m) := by
  have h2dvd : 2 ∣ m * (m + 1) := Nat.two_dvd_mul_add_one m
  have htri : 2 * (m * (m + 1) / 2) = m * (m + 1) := Nat.mul_div_cancel' h2dvd
  simp only [altTriangularIndexSet, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hm1, _⟩, hle, k, hk⟩
    have h2n : 2 * n = m * (m + 2 * k + 1) := by
      have hn_eq : n = m * (m + 1) / 2 + m * k := by omega
      calc
        2 * n = 2 * (m * (m + 1) / 2) + 2 * (m * k) := by rw [hn_eq, Nat.mul_add]
        _ = m * (m + 1) + 2 * (m * k) := by rw [htri]
        _ = m * (m + 2 * k + 1) := by ring
    have hq : 2 * n / m = m + 2 * k + 1 := by
      rw [h2n]
      exact Nat.mul_div_right (m + 2 * k + 1) hm1
    refine ⟨hm1, by rw [hq, ← h2n], by omega, ?_⟩
    rw [hq]
    exact ⟨m + k, by ring⟩
  · rintro ⟨hm1, hmul, hlt, k, hk⟩
    have hq : 2 * n / m = m + 2 * (k - m) + 1 := by omega
    have h2n : 2 * n = m * (m + 1) + 2 * (m * (k - m)) := by
      calc
        2 * n = m * (2 * n / m) := hmul.symm
        _ = m * (m + 2 * (k - m) + 1) := by rw [hq]
        _ = m * (m + 1) + 2 * (m * (k - m)) := by ring
    have hm_le_tri : m ≤ m * (m + 1) / 2 := by
      have h2m : 2 * m ≤ m * (m + 1) := by
        calc
          2 * m = m * 2 := by ring
          _ ≤ m * (m + 1) := Nat.mul_le_mul_left m (by omega)
      omega
    exact ⟨⟨hm1, by omega⟩, by omega, ⟨k - m, by omega⟩⟩

private lemma odd_divisors_eq_ordCompl_divisors {n : ℕ} (hn : n ≠ 0) :
    n.divisors.filter Odd = (ordCompl[2] n).divisors := by
  have hM0 : ordCompl[2] n ≠ 0 := (Nat.ordCompl_pos 2 hn).ne'
  have hModd : Odd (ordCompl[2] n) :=
    Nat.not_even_iff_odd.mp
      (by rw [even_iff_two_dvd]; exact Nat.not_dvd_ordCompl Nat.prime_two hn)
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdn, _⟩, hdodd⟩
    refine ⟨?_, hM0⟩
    have hmul : d ∣ ordProj[2] n * ordCompl[2] n := by
      rwa [Nat.ordProj_mul_ordCompl_eq_self n 2]
    have hcop : Nat.Coprime d (ordProj[2] n) := by
      exact (hdodd.coprime_two_right).pow_right _
    exact hcop.dvd_of_dvd_mul_left hmul
  · rintro ⟨hdM, _⟩
    refine ⟨⟨hdM.trans (Nat.ordCompl_dvd n 2), hn⟩, ?_⟩
    rcases hdM with ⟨c, hc⟩
    exact (Nat.odd_mul.mp (hc ▸ hModd)).1

private lemma sum_altTriangular_eq_sum_ordCompl_divisors {n : ℕ} (hn : n ≠ 0) :
    (∑ m ∈ altTriangularIndexSet n, (-1 : ℤ) ^ (m + 1)) =
      ∑ d ∈ (ordCompl[2] n).divisors, if d * d < 2 * n then (1 : ℤ) else -1 := by
  rw [← odd_divisors_eq_ordCompl_divisors hn]
  refine Finset.sum_bij'
    (fun m _ ↦ if Odd m then m else 2 * n / m)
    (fun d _ ↦ min d (2 * n / d))
    ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨_, hmul, _, hodd_sum⟩ := mem_altTriangularIndexSet_iff_mul.mp hm
    by_cases hmodd : Odd m
    · rw [Finset.mem_filter, Nat.mem_divisors]
      split_ifs
      have hdvd2n : m ∣ n * 2 := ⟨2 * n / m, by omega⟩
      exact ⟨⟨(hmodd.coprime_two_right).dvd_of_dvd_mul_right hdvd2n, hn⟩, hmodd⟩
    · rw [Finset.mem_filter, Nat.mem_divisors]
      split_ifs
      have hmeven : Even m := Nat.not_odd_iff_even.mp hmodd
      have hqodd : Odd (2 * n / m) := (Nat.odd_add'.mp hodd_sum).mpr hmeven
      have hdvd2n : (2 * n / m) ∣ n * 2 :=
        ⟨m, (mul_comm n 2).trans (hmul.symm.trans (mul_comm m _))⟩
      exact ⟨⟨(hqodd.coprime_two_right).dvd_of_dvd_mul_right hdvd2n, hn⟩, hqodd⟩
  · intro d hd
    obtain ⟨hd_div, hdodd⟩ := Finset.mem_filter.mp hd
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd_div).1
    have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn)
    have hmul : d * (2 * n / d) = 2 * n := Nat.mul_div_cancel' (hdn.trans ⟨2, by ring⟩)
    have hq_eq : 2 * n / d = 2 * (n / d) := by
      have hn_eq : n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
      have h2n_eq : 2 * n = d * (2 * (n / d)) :=
        (congrArg (2 * ·) hn_eq).trans (by ring)
      exact Nat.div_eq_of_eq_mul_right hdpos h2n_eq
    have hqpos : 1 ≤ 2 * n / d := by
      rcases eq_or_ne (2 * n / d) 0 with h0 | h0
      · rw [h0, mul_zero] at hmul; omega
      · exact Nat.one_le_iff_ne_zero.mpr h0
    have hqeven : Even (2 * n / d) := ⟨n / d, by rw [hq_eq]; ring⟩
    have hneq : d ≠ 2 * n / d := fun heq ↦ Nat.not_even_iff_odd.mpr hdodd (heq ▸ hqeven)
    refine mem_altTriangularIndexSet_iff_mul.mpr ?_
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · rw [min_eq_left hlt.le]
      exact ⟨hdpos, hmul, hlt, (Nat.odd_add.mpr ⟨fun _ ↦ hqeven, fun _ ↦ hdodd⟩)⟩
    · rw [min_eq_right hgt.le]
      have hdiv_d : 2 * n / (2 * n / d) = d :=
        Nat.div_eq_of_eq_mul_right hqpos (hmul.symm.trans (mul_comm d _))
      rw [hdiv_d]
      exact ⟨hqpos, by rw [mul_comm, hmul], hgt,
        (Nat.odd_add'.mpr ⟨fun _ ↦ hqeven, fun _ ↦ hdodd⟩)⟩
  · intro m hm
    obtain ⟨hm1, hmul, hlt, _⟩ := mem_altTriangularIndexSet_iff_mul.mp hm
    by_cases hmodd : Odd m
    · simp only [hmodd, ↓reduceIte]
      exact min_eq_left hlt.le
    · simp only [hmodd, ↓reduceIte]
      have hqpos : 0 < 2 * n / m := by omega
      have hdiv_m : 2 * n / (2 * n / m) = m := by
        set q := 2 * n / m
        have hqm : q * m = 2 * n := by rw [mul_comm, hmul]
        rw [← hqm, Nat.mul_div_right m hqpos]
      rw [hdiv_m]
      exact min_eq_right hlt.le
  · intro d hd
    obtain ⟨hd_div, hdodd⟩ := Finset.mem_filter.mp hd
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd_div).1
    have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn)
    have hmul : d * (2 * n / d) = 2 * n := Nat.mul_div_cancel' (hdn.trans ⟨2, by ring⟩)
    have hq_eq : 2 * n / d = 2 * (n / d) := by
      have hn_eq : n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
      have h2n_eq : 2 * n = d * (2 * (n / d)) :=
        (congrArg (2 * ·) hn_eq).trans (by ring)
      exact Nat.div_eq_of_eq_mul_right hdpos h2n_eq
    have hqeven : Even (2 * n / d) := ⟨n / d, by rw [hq_eq]; ring⟩
    have hneq : d ≠ 2 * n / d := fun heq ↦ Nat.not_even_iff_odd.mpr hdodd (heq ▸ hqeven)
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · rw [min_eq_left hlt.le]
      split_ifs
      rfl
    · rw [min_eq_right hgt.le]
      have hnotodd : ¬Odd (2 * n / d) := Nat.not_odd_iff_even.mpr hqeven
      simp only [hnotodd, ↓reduceIte]
      have hqpos : 0 < 2 * n / d := by
        rcases eq_or_ne (2 * n / d) 0 with h0 | h0
        · rw [h0, mul_zero] at hmul; omega
        · exact Nat.pos_of_ne_zero h0
      exact Nat.div_eq_of_eq_mul_right hqpos (hmul.symm.trans (mul_comm d _))
  · intro m hm
    obtain ⟨hm1, hmul, hlt, hodd_sum⟩ := mem_altTriangularIndexSet_iff_mul.mp hm
    by_cases hmodd : Odd m
    · simp only [hmodd, ↓reduceIte]
      have hsq : m * m < 2 * n := by
        rw [← hmul]
        exact (Nat.mul_lt_mul_left hm1).mpr hlt
      simp only [hsq, ↓reduceIte]
      rcases hmodd with ⟨k, rfl⟩
      have hexp : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      rw [hexp, pow_mul, neg_one_sq, one_pow]
    · simp only [hmodd, ↓reduceIte]
      have hmeven : Even m := Nat.not_odd_iff_even.mp hmodd
      set q := 2 * n / m
      have hqpos : 0 < q := by omega
      have hsq : ¬q * q < 2 * n := by
        have hgt : 2 * n < q * q := by
          have hmq : q * m = 2 * n := by rw [mul_comm, hmul]
          rw [← hmq]
          exact (Nat.mul_lt_mul_left hqpos).mpr hlt
        omega
      simp only [hsq, ↓reduceIte]
      rcases hmeven with ⟨k, rfl⟩
      have hexp : k + k + 1 = 2 * k + 1 := by ring
      rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]

private lemma exists_pow_two_central {n d : ℕ} (hd : d * d < 2 * n) :
    ∀ k : ℕ, n ≤ 2 * ((2 ^ k * d) * (2 ^ k * d)) →
      ∃ r ≤ k, n ≤ 2 * ((2 ^ r * d) * (2 ^ r * d)) ∧ (2 ^ r * d) * (2 ^ r * d) < 2 * n
  | 0, h0 => ⟨0, le_rfl, h0, by simpa using hd⟩
  | k + 1, hk1 => by
    by_cases hk : n ≤ 2 * ((2 ^ k * d) * (2 ^ k * d))
    · obtain ⟨r, hrk, hlo, hhi⟩ := exists_pow_two_central hd k hk
      exact ⟨r, Nat.le_succ_of_le hrk, hlo, hhi⟩
    · refine ⟨k + 1, le_rfl, hk1, ?_⟩
      have hpow :
          (2 ^ (k + 1) * d) * (2 ^ (k + 1) * d) = 2 * (2 * ((2 ^ k * d) * (2 ^ k * d))) := by
        ring
      omega

private lemma card_unbalancedSmallOddDivisors_eq {n : ℕ} (hn : n ≠ 0) :
    (((ordCompl[2] n).divisors.filter (fun d ↦ d * d < 2 * n)).filter
      (fun d ↦ ¬(ordCompl[2] n / d) * (ordCompl[2] n / d) < 2 * n)).card =
      ((ordCompl[2] n).divisors.filter (fun d ↦ ¬d * d < 2 * n)).card := by
  set M := ordCompl[2] n
  have hM0 : M ≠ 0 := (Nat.ordCompl_pos 2 hn).ne'
  have hMle : M ≤ n := Nat.ordCompl_le n 2
  refine Finset.card_bij' (fun d _ ↦ M / d) (fun e _ ↦ M / e) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hdA, hnot⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdM, _⟩ := Finset.mem_filter.mp hdA
    have hdvd : d ∣ M := (Nat.mem_divisors.mp hdM).1
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hM0⟩, hnot⟩
  · intro e he
    obtain ⟨heM, hnot⟩ := Finset.mem_filter.mp he
    have hdvd : e ∣ M := (Nat.mem_divisors.mp heM).1
    have hdiv_div : M / (M / e) = e := Nat.div_div_self hdvd hM0
    have hlt : (M / e) * (M / e) < 2 * n := by
      by_contra hge
      have h1 : 2 * n ≤ (M / e) * (M / e) := Nat.le_of_not_lt hge
      have h2 : 2 * n ≤ e * e := Nat.le_of_not_lt hnot
      have hprod : (2 * n) * (2 * n) ≤ ((M / e) * e) * ((M / e) * e) := by
        calc
          (2 * n) * (2 * n) ≤ ((M / e) * (M / e)) * (e * e) := Nat.mul_le_mul h1 h2
          _ = ((M / e) * e) * ((M / e) * e) := by ring
      rw [Nat.div_mul_cancel hdvd] at hprod
      have hMn : M * M ≤ n * n := Nat.mul_le_mul hMle hMle
      have hnpos : 0 < n * n := Nat.mul_pos (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hn)
      have h4 : 4 * (n * n) = (2 * n) * (2 * n) := by ring
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hM0⟩, hlt⟩, ?_⟩
    rwa [hdiv_div]
  · intro d hd
    have hdvd : d ∣ M :=
      (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
    exact Nat.div_div_self hdvd hM0
  · intro e he
    have hdvd : e ∣ M := (Nat.mem_divisors.mp (Finset.mem_filter.mp he).1).1
    exact Nat.div_div_self hdvd hM0

private lemma ordCompl_mem_balancedOddDivisors {n x : ℕ} (hx : x ∈ centralDivisors n) :
    ordCompl[2] x ∈ ((ordCompl[2] n).divisors.filter (fun d ↦ d * d < 2 * n)).filter
      (fun d ↦ (ordCompl[2] n / d) * (ordCompl[2] n / d) < 2 * n) := by
  have hxpos : 0 < x := pos_of_mem_centralDivisors hx
  have hx0 : x ≠ 0 := hxpos.ne'
  obtain ⟨hdvd, hn, hlo, hhi⟩ := mem_centralDivisors.mp hx
  set M := ordCompl[2] n
  have hM0 : M ≠ 0 := (Nat.ordCompl_pos 2 hn).ne'
  have hModd : Odd M :=
    Nat.not_even_iff_odd.mp (by rw [even_iff_two_dvd]; exact Nat.not_dvd_ordCompl Nat.prime_two hn)
  set d := ordCompl[2] x
  have hd_le_x : d ≤ x := Nat.ordCompl_le x 2
  have hdodd : Odd d :=
    Nat.not_even_iff_odd.mp (by rw [even_iff_two_dvd]; exact Nat.not_dvd_ordCompl Nat.prime_two hx0)
  have hdM : d ∣ M := by
    have h1 : d ∣ ordProj[2] n * M := by
      rw [Nat.ordProj_mul_ordCompl_eq_self n 2]
      exact (Nat.ordCompl_dvd x 2).trans hdvd
    exact ((hdodd.coprime_two_right).pow_right _).dvd_of_dvd_mul_left h1
  have hd_sq : d * d < 2 * n := lt_of_le_of_lt (Nat.mul_le_mul hd_le_x hd_le_x) hhi
  have hMd_le : M / d ≤ n / x := by
    have hr_le : x.factorization 2 ≤ n.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn).mp
        ((Nat.ordProj_dvd x 2).trans hdvd)
    have hpow_pos : 0 < 2 ^ (n.factorization 2 - x.factorization 2) := Nat.two_pow_pos _
    have hx_fact : 2 ^ (x.factorization 2) * d = x := Nat.ordProj_mul_ordCompl_eq_self x 2
    have hnx_eq : x * (2 ^ (n.factorization 2 - x.factorization 2) * (M / d)) = n := by
      calc
        x * (2 ^ (n.factorization 2 - x.factorization 2) * (M / d))
          = (2 ^ (x.factorization 2) * d) *
              (2 ^ (n.factorization 2 - x.factorization 2) * (M / d)) :=
              congrArg (· * _) hx_fact.symm
        _ = (2 ^ (x.factorization 2) * 2 ^ (n.factorization 2 - x.factorization 2)) *
              (d * (M / d)) := by ring
        _ = 2 ^ (n.factorization 2) * M := by
              rw [← pow_add, Nat.add_sub_of_le hr_le, Nat.mul_div_cancel' hdM]
        _ = n := Nat.ordProj_mul_ordCompl_eq_self n 2
    rw [Nat.div_eq_of_eq_mul_right hxpos hnx_eq.symm]
    exact Nat.le_mul_of_pos_left (M / d) hpow_pos
  have hy_sq : (n / x) * (n / x) ≤ 2 * n := by
    have hmul : x * (n / x) = n := Nat.mul_div_cancel' hdvd
    have hy_le : n / x ≤ 2 * x := by
      have h2x : x * (n / x) ≤ x * (2 * x) := by
        calc
          x * (n / x) = n := hmul
          _ ≤ 2 * (x * x) := hlo
          _ = x * (2 * x) := by ring
      exact Nat.le_of_mul_le_mul_left h2x hxpos
    calc
      (n / x) * (n / x) ≤ (2 * x) * (n / x) := Nat.mul_le_mul_right (n / x) hy_le
      _ = 2 * (x * (n / x)) := by ring
      _ = 2 * n := by rw [hmul]
  have hMd_odd : Odd (M / d) :=
    (Nat.odd_mul.mp ((Nat.mul_div_cancel' hdM).symm ▸ hModd)).2
  have hMd_sq_le : (M / d) * (M / d) ≤ 2 * n := (Nat.mul_le_mul hMd_le hMd_le).trans hy_sq
  have hMd_sq_ne : (M / d) * (M / d) ≠ 2 * n := fun heq ↦
    Nat.not_even_iff_odd.mpr (Nat.odd_mul.mpr ⟨hMd_odd, hMd_odd⟩) ⟨n, by rw [heq]; ring⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdM, hM0⟩, hd_sq⟩,
      lt_of_le_of_ne hMd_sq_le hMd_sq_ne⟩

private lemma card_centralDivisors_eq_card_balancedOddDivisors {n : ℕ} (hn : n ≠ 0) :
    (centralDivisors n).card =
      (((ordCompl[2] n).divisors.filter (fun d ↦ d * d < 2 * n)).filter
        (fun d ↦ (ordCompl[2] n / d) * (ordCompl[2] n / d) < 2 * n)).card := by
  set M := ordCompl[2] n
  have hMpos : 0 < M := Nat.ordCompl_pos 2 hn
  have hModd : Odd M :=
    Nat.not_even_iff_odd.mp (by rw [even_iff_two_dvd]; exact Nat.not_dvd_ordCompl Nat.prime_two hn)
  refine Finset.card_bij (fun x _ ↦ ordCompl[2] x)
    (fun _ hx ↦ ordCompl_mem_balancedOddDivisors hx) ?_ ?_
  · intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨_, _, hlo₁, hhi₁⟩ := mem_centralDivisors.mp hx₁
    obtain ⟨_, _, hlo₂, hhi₂⟩ := mem_centralDivisors.mp hx₂
    have hx₁_eq : 2 ^ (x₁.factorization 2) * ordCompl[2] x₁ = x₁ :=
      Nat.ordProj_mul_ordCompl_eq_self x₁ 2
    have hx₂_eq : 2 ^ (x₂.factorization 2) * ordCompl[2] x₂ = x₂ :=
      Nat.ordProj_mul_ordCompl_eq_self x₂ 2
    rcases lt_trichotomy (x₁.factorization 2) (x₂.factorization 2) with hlt | hreq | hgt
    · exfalso
      have h2x : 2 * x₁ ≤ x₂ := by
        have hpow : 2 * 2 ^ (x₁.factorization 2) ≤ 2 ^ (x₂.factorization 2) := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) hlt
        calc
          2 * x₁ = 2 * (2 ^ (x₁.factorization 2) * ordCompl[2] x₁) :=
            congrArg (2 * ·) hx₁_eq.symm
          _ = (2 * 2 ^ (x₁.factorization 2)) * ordCompl[2] x₁ := by ring
          _ ≤ 2 ^ (x₂.factorization 2) * ordCompl[2] x₂ := by
            rw [heq]; exact Nat.mul_le_mul_right _ hpow
          _ = x₂ := hx₂_eq
      have h4 : 4 * (x₁ * x₁) ≤ x₂ * x₂ := by
        calc
          4 * (x₁ * x₁) = (2 * x₁) * (2 * x₁) := by ring
          _ ≤ x₂ * x₂ := Nat.mul_le_mul h2x h2x
      omega
    · calc
        x₁ = 2 ^ (x₁.factorization 2) * ordCompl[2] x₁ := hx₁_eq.symm
        _ = 2 ^ (x₂.factorization 2) * ordCompl[2] x₂ := by rw [heq, hreq]
        _ = x₂ := hx₂_eq
    · exfalso
      have h2x : 2 * x₂ ≤ x₁ := by
        have hpow : 2 * 2 ^ (x₂.factorization 2) ≤ 2 ^ (x₁.factorization 2) := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) hgt
        calc
          2 * x₂ = 2 * (2 ^ (x₂.factorization 2) * ordCompl[2] x₂) :=
            congrArg (2 * ·) hx₂_eq.symm
          _ = (2 * 2 ^ (x₂.factorization 2)) * ordCompl[2] x₂ := by ring
          _ ≤ 2 ^ (x₁.factorization 2) * ordCompl[2] x₁ := by
            rw [← heq]; exact Nat.mul_le_mul_right _ hpow
          _ = x₁ := hx₁_eq
      have h4 : 4 * (x₂ * x₂) ≤ x₁ * x₁ := by
        calc
          4 * (x₂ * x₂) = (2 * x₂) * (2 * x₂) := by ring
          _ ≤ x₁ * x₁ := Nat.mul_le_mul h2x h2x
      omega
  · intro d hd
    obtain ⟨hdA, hMd_sq⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdM_mem, hd_sq⟩ := Finset.mem_filter.mp hdA
    have hdM : d ∣ M := (Nat.mem_divisors.mp hdM_mem).1
    have hdodd : Odd d := (Nat.odd_mul.mp ((Nat.mul_div_cancel' hdM).symm ▸ hModd)).1
    set a := n.factorization 2
    have hn_eq : 2 ^ a * M = n := Nat.ordProj_mul_ordCompl_eq_self n 2
    have htop : n ≤ 2 * ((2 ^ a * d) * (2 ^ a * d)) := by
      have hqpos : 0 < M / d :=
        Nat.div_pos (Nat.le_of_dvd hMpos hdM) (Nat.pos_of_dvd_of_pos hdM hMpos)
      have hnq : (2 ^ a * d) * (M / d) = n := by
        calc
          (2 ^ a * d) * (M / d) = 2 ^ a * (d * (M / d)) := by ring
          _ = 2 ^ a * M := by rw [Nat.mul_div_cancel' hdM]
          _ = n := hn_eq
      have hqlt : M / d < 2 * (2 ^ a * d) := by
        have h2 : (M / d) * (M / d) < (2 * (2 ^ a * d)) * (M / d) := by
          calc
            (M / d) * (M / d) < 2 * n := hMd_sq
            _ = 2 * ((2 ^ a * d) * (M / d)) := by rw [hnq]
            _ = (2 * (2 ^ a * d)) * (M / d) := by ring
        exact (Nat.mul_lt_mul_right hqpos).mp h2
      calc
        n = (2 ^ a * d) * (M / d) := hnq.symm
        _ ≤ (2 ^ a * d) * (2 * (2 ^ a * d)) := Nat.mul_le_mul_left _ hqlt.le
        _ = 2 * ((2 ^ a * d) * (2 ^ a * d)) := by ring
    obtain ⟨r, hra, hlo, hhi⟩ := exists_pow_two_central hd_sq a htop
    refine ⟨2 ^ r * d, mem_centralDivisors.mpr ⟨?_, hn, hlo, hhi⟩, ?_⟩
    · rw [← hn_eq]
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 hra) hdM
    · exact Nat.ordCompl_pow_mul_of_not_dvd r Nat.prime_two hdodd.not_two_dvd_nat

/-- **Andrews–Chan–Kim–Osburn Alternating Triangular Divisor-Progression Identity**: for every
natural number `n`, the alternating sum of `(-1) ^ (m + 1)` over integers `1 ≤ m ≤ n` satisfying
`m * (m + 1) / 2 ≤ n` and `m ∣ (n - m * (m + 1) / 2)` equals the number of central divisors of
`n`. -/
theorem sum_altTriangularDivisors_eq_card_centralDivisors (n : ℕ) :
    (∑ m ∈ (Finset.Icc 1 n).filter
        (fun m ↦ m * (m + 1) / 2 ≤ n ∧ m ∣ (n - m * (m + 1) / 2)),
      (-1 : ℤ) ^ (m + 1)) = ((centralDivisors n).card : ℤ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  change (∑ m ∈ altTriangularIndexSet n, (-1 : ℤ) ^ (m + 1)) = ((centralDivisors n).card : ℤ)
  rw [sum_altTriangular_eq_sum_ordCompl_divisors hn]
  set M := ordCompl[2] n
  set A := M.divisors.filter (fun d ↦ d * d < 2 * n)
  set B := M.divisors.filter (fun d ↦ ¬d * d < 2 * n)
  have hsum_split :
      (∑ d ∈ M.divisors, if d * d < 2 * n then (1 : ℤ) else -1) = (A.card : ℤ) - (B.card : ℤ) := by
    have hdisj : Disjoint A B := Finset.disjoint_filter_filter_not M.divisors M.divisors _
    have hunion : A ∪ B = M.divisors := Finset.filter_union_filter_not_eq _ M.divisors
    rw [← hunion, Finset.sum_union hdisj]
    have hA : (∑ d ∈ A, if d * d < 2 * n then (1 : ℤ) else -1) = (A.card : ℤ) := by
      calc
        (∑ d ∈ A, if d * d < 2 * n then (1 : ℤ) else -1) = ∑ _d ∈ A, (1 : ℤ) :=
          Finset.sum_congr rfl fun d hd ↦ by
            simp only [(Finset.mem_filter.mp hd).2, ↓reduceIte]
        _ = (A.card : ℤ) := by simp
    have hB : (∑ d ∈ B, if d * d < 2 * n then (1 : ℤ) else -1) = -(B.card : ℤ) := by
      calc
        (∑ d ∈ B, if d * d < 2 * n then (1 : ℤ) else -1) = ∑ _d ∈ B, (-1 : ℤ) :=
          Finset.sum_congr rfl fun d hd ↦ by
            simp only [(Finset.mem_filter.mp hd).2, ↓reduceIte]
        _ = -(B.card : ℤ) := by simp
    rw [hA, hB, sub_eq_add_neg]
  rw [hsum_split]
  set S₁ := A.filter (fun d ↦ (M / d) * (M / d) < 2 * n)
  set S₂ := A.filter (fun d ↦ ¬(M / d) * (M / d) < 2 * n)
  have hA_part : S₁.card + S₂.card = A.card := Finset.card_filter_add_card_filter_not _
  have hS₂_eq_B : S₂.card = B.card := card_unbalancedSmallOddDivisors_eq hn
  have hS₁_eq_central : (centralDivisors n).card = S₁.card :=
    card_centralDivisors_eq_card_balancedOddDivisors hn
  omega

end Nat

namespace PowerSeries

/-- Formal power series form of the alternating triangular divisor-progression identity:
the shifted formal Lambert series $\sum_{m=1}^\infty (-1)^{m+1} X^{m(m+1)/2} (1 - X^m)^{-1}$
in $\mathbb{Z}\llbracket X \rrbracket$ equals
$\sum_{n=0}^\infty \lvert D_{\mathrm{cent}}(n) \rvert X^n$. -/
theorem shiftedLambertSeries_altTriangular_eq :
    shiftedLambertSeries (fun m ↦ (-1 : ℤ) ^ (m + 1)) (fun m ↦ m * (m + 1) / 2) =
      _root_.PowerSeries.mk (fun n ↦ ((PaperLib.Nat.centralDivisors n).card : ℤ)) := by
  ext n
  rw [coeff_shiftedLambertSeries, _root_.PowerSeries.coeff_mk]
  exact PaperLib.Nat.sum_altTriangularDivisors_eq_card_centralDivisors n

end PowerSeries

end PaperLib
