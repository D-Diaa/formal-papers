module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Three-Square Exceptional Numbers and the Dyadic Local Obstruction

This module defines three-square exceptional natural numbers $n = 4^k (8l + 7)$ and
representability as a sum of three squares over $\mathbb{N}$ and $\mathbb{Z}$, establishes the
equivalence with `QuadraticMap.weightedSumSquares` for unit weights $(1, 1, 1)$ over $\mathbb{Z}$,
and proves $4$-adic descent and the dyadic local obstruction preventing exceptional numbers from
being sums of three squares.

## Main declarations

- `Nat.IsThreeSquareExceptional`, `Nat.isThreeSquareExceptional_def`,
  `Nat.isThreeSquareExceptional_iff`, `Nat.isThreeSquareExceptional_of_mod_eight_eq_seven`,
  `Nat.isThreeSquareExceptional_iff_mod_eight_eq_seven`,
  `Nat.four_mul_isThreeSquareExceptional_iff`, `Nat.odd_sq_mul_isThreeSquareExceptional_iff`,
  `Nat.sq_mul_isThreeSquareExceptional_iff`, `Int.odd_sq_emod_eight`:
  three-square exceptional natural numbers $n = 4^k (8l + 7)$, their $2$-adic descent, congruence
  criteria modulo $4$ and $8$, and invariance under multiplication by nonzero squares.
- `Nat.IsSumThreeSquares`, `Nat.isSumThreeSquares_def`, `Nat.isSumThreeSquares_iff`,
  `Nat.isSumThreeSquares_iff_int`, `Nat.isSumThreeSquares_iff_weightedSumSquares`,
  `Nat.IsSumThreeSquares.sq_mul`, `Nat.four_mul_isSumThreeSquares_iff`,
  `Nat.IsThreeSquareExceptional.not_isSumThreeSquares`,
  `Int.not_exists_sq_add_sq_add_sq_of_isThreeSquareExceptional`:
  representability as $a^2 + b^2 + c^2 = n$ over $\mathbb{N}$ and $\mathbb{Z}$, equivalence with
  `QuadraticMap.weightedSumSquares` for unit weights $(1, 1, 1)$ over $\mathbb{Z}$, $4$-adic
  descent, and the dyadic local obstruction.
-/

@[expose] public section

section ExceptionalNumbers

namespace Int

/-- The square of every odd integer has Euclidean remainder $1$ modulo $8$. -/
theorem odd_sq_emod_eight {a : ℤ} (ha : Odd a) : a ^ 2 % 8 = 1 := by
  have := Int.eight_dvd_sq_sub_one_of_odd ha; omega

end Int

namespace Nat

/-- A natural number $n$ is three-square exceptional if $n = 4^k (8l + 7)$ for some
$k, l \in \mathbb{N}$. -/
def IsThreeSquareExceptional (n : ℕ) : Prop :=
  ∃ k l : ℕ, n = 4 ^ k * (8 * l + 7)

/-- Defining formula for `Nat.IsThreeSquareExceptional`. -/
theorem isThreeSquareExceptional_def (n : ℕ) :
    n.IsThreeSquareExceptional = (∃ k l : ℕ, n = 4 ^ k * (8 * l + 7)) := rfl

/-- Unfolding characterization of `Nat.IsThreeSquareExceptional`. -/
@[simp, grind =]
theorem isThreeSquareExceptional_iff (n : ℕ) :
    n.IsThreeSquareExceptional ↔ ∃ k l : ℕ, n = 4 ^ k * (8 * l + 7) := Iff.rfl

/-- Every three-square exceptional natural number is strictly positive. -/
theorem IsThreeSquareExceptional.pos {n : ℕ} (hn : n.IsThreeSquareExceptional) : 0 < n := by
  rcases hn with ⟨k, l, rfl⟩; positivity

/-- The natural number $0$ is not three-square exceptional. -/
theorem not_isThreeSquareExceptional_zero : ¬ IsThreeSquareExceptional 0 :=
  fun h ↦ Nat.lt_irrefl 0 h.pos

/-- Every natural number congruent to $7$ modulo $8$ is three-square exceptional. -/
theorem isThreeSquareExceptional_of_mod_eight_eq_seven {n : ℕ} (hn : n % 8 = 7) :
    n.IsThreeSquareExceptional :=
  ⟨0, n / 8, by omega⟩

/-- A natural number not divisible by $4$ is three-square exceptional if and only if it is
congruent to $7$ modulo $8$. -/
theorem isThreeSquareExceptional_iff_mod_eight_eq_seven {n : ℕ} (hn : ¬ 4 ∣ n) :
    n.IsThreeSquareExceptional ↔ n % 8 = 7 := by
  refine ⟨?_, isThreeSquareExceptional_of_mod_eight_eq_seven⟩
  rintro ⟨k, l, rfl⟩
  rcases k with _ | k
  · omega
  · exact (hn ⟨4 ^ k * (8 * l + 7), by rw [pow_succ']; ring⟩).elim

/-- For $n \in \mathbb{N}$, $4n$ is three-square exceptional if and only if $n$ is. -/
@[grind =]
theorem four_mul_isThreeSquareExceptional_iff (n : ℕ) :
    (4 * n).IsThreeSquareExceptional ↔ n.IsThreeSquareExceptional := by
  refine ⟨?_, fun ⟨k, l, h⟩ ↦ ⟨k + 1, l, by rw [h, pow_succ']; ring⟩⟩
  rintro ⟨k, l, h⟩
  rcases k with _ | k
  · omega
  · refine ⟨k, l, ?_⟩
    have h4 : 4 * n = 4 * (4 ^ k * (8 * l + 7)) := by rw [pow_succ'] at h; linarith
    exact Nat.mul_left_cancel (by decide : 0 < 4) h4

private lemma not_isThreeSquareExceptional_of_mod_eight_ne {n : ℕ}
    (h0 : n % 8 ≠ 0) (h4 : n % 8 ≠ 4) (h7 : n % 8 ≠ 7) :
    ¬ n.IsThreeSquareExceptional := by
  rw [isThreeSquareExceptional_iff_mod_eight_eq_seven (by omega)]; exact h7

/-- No natural number congruent to $1$ modulo $4$ is three-square exceptional. -/
theorem not_isThreeSquareExceptional_of_mod_four_eq_one {n : ℕ} (hn : n % 4 = 1) :
    ¬ n.IsThreeSquareExceptional :=
  not_isThreeSquareExceptional_of_mod_eight_ne (by omega) (by omega) (by omega)

/-- No natural number congruent to $2$ modulo $4$ is three-square exceptional. -/
theorem not_isThreeSquareExceptional_of_mod_four_eq_two {n : ℕ} (hn : n % 4 = 2) :
    ¬ n.IsThreeSquareExceptional :=
  not_isThreeSquareExceptional_of_mod_eight_ne (by omega) (by omega) (by omega)

/-- No natural number congruent to $3$ modulo $8$ is three-square exceptional. -/
theorem not_isThreeSquareExceptional_of_mod_eight_eq_three {n : ℕ} (hn : n % 8 = 3) :
    ¬ n.IsThreeSquareExceptional :=
  not_isThreeSquareExceptional_of_mod_eight_ne (by omega) (by omega) (by omega)

/-- The square of every odd natural number is congruent to $1$ modulo $8$. -/
theorem odd_sq_emod_eight {u : ℕ} (hu : Odd u) : u ^ 2 % 8 = 1 := by
  have hu_int : Odd (u : ℤ) := by rcases hu with ⟨m, rfl⟩; exact ⟨m, by push_cast; ring⟩
  exact_mod_cast Int.odd_sq_emod_eight hu_int

/-- For $n \in \mathbb{N}$ and odd $u \in \mathbb{N}$, $u^2 n$ is three-square exceptional if and
only if $n$ is. -/
theorem odd_sq_mul_isThreeSquareExceptional_iff {u : ℕ} (hu : Odd u) (n : ℕ) :
    (u ^ 2 * n).IsThreeSquareExceptional ↔ n.IsThreeSquareExceptional := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [mul_zero]
    · by_cases hn4 : 4 ∣ n
      · rcases hn4 with ⟨n', rfl⟩
        have hlt : n' < 4 * n' := by omega
        have hmul : u ^ 2 * (4 * n') = 4 * (u ^ 2 * n') := by ring
        rw [hmul, four_mul_isThreeSquareExceptional_iff, four_mul_isThreeSquareExceptional_iff,
          ih n' hlt]
      · have hu8 : u ^ 2 % 8 = 1 := odd_sq_emod_eight hu
        have hmod : (u ^ 2 * n) % 8 = n % 8 := by rw [Nat.mul_mod, hu8, one_mul, Nat.mod_mod]
        rw [isThreeSquareExceptional_iff_mod_eight_eq_seven (by omega),
          isThreeSquareExceptional_iff_mod_eight_eq_seven hn4, hmod]

/-- For $n \in \mathbb{N}$ and nonzero $d \in \mathbb{N}$, $d^2 n$ is three-square exceptional if
and only if $n$ is. -/
theorem sq_mul_isThreeSquareExceptional_iff {d : ℕ} (hd : d ≠ 0) (n : ℕ) :
    (d ^ 2 * n).IsThreeSquareExceptional ↔ n.IsThreeSquareExceptional := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases Nat.even_or_odd d with ⟨d', rfl⟩ | hodd
    · have hmul : (d' + d') ^ 2 * n = 4 * (d' ^ 2 * n) := by ring
      rw [hmul, four_mul_isThreeSquareExceptional_iff, ih d' (by omega) (by omega)]
    · exact odd_sq_mul_isThreeSquareExceptional_iff hodd n

/-- The natural number $7$ is three-square exceptional. -/
theorem isThreeSquareExceptional_seven : IsThreeSquareExceptional 7 :=
  isThreeSquareExceptional_of_mod_eight_eq_seven rfl

/-- There exists a three-square exceptional natural number. -/
theorem exists_isThreeSquareExceptional : ∃ n : ℕ, n.IsThreeSquareExceptional :=
  ⟨7, isThreeSquareExceptional_seven⟩

/-- There exists a natural number that is not three-square exceptional. -/
theorem exists_not_isThreeSquareExceptional : ∃ n : ℕ, ¬ n.IsThreeSquareExceptional :=
  ⟨3, not_isThreeSquareExceptional_of_mod_eight_eq_three rfl⟩

end Nat

end ExceptionalNumbers

section SumThreeSquares

namespace Nat

/-- A natural number $n$ is a sum of three squares if $n = a^2 + b^2 + c^2$ for some
$a, b, c \in \mathbb{N}$. -/
def IsSumThreeSquares (n : ℕ) : Prop :=
  ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = n

/-- Defining formula for `Nat.IsSumThreeSquares`. -/
theorem isSumThreeSquares_def (n : ℕ) :
    n.IsSumThreeSquares = (∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = n) := rfl

/-- Unfolding characterization of `Nat.IsSumThreeSquares`. -/
@[simp, grind =]
theorem isSumThreeSquares_iff (n : ℕ) :
    n.IsSumThreeSquares ↔ ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = n := Iff.rfl

/-- A natural number $n$ is a sum of three natural-number squares if and only if $(n : \mathbb{Z})$
is a sum of three integer squares. -/
theorem isSumThreeSquares_iff_int (n : ℕ) :
    n.IsSumThreeSquares ↔ ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) := by
  refine ⟨fun ⟨a, b, c, h⟩ ↦ ⟨a, b, c, by exact_mod_cast h⟩, fun ⟨x, y, z, h⟩ ↦ ?_⟩
  refine ⟨x.natAbs, y.natAbs, z.natAbs, (Nat.cast_inj (R := ℤ)).mp ?_⟩
  simpa only [Nat.cast_add, Nat.cast_pow, Int.natCast_natAbs, sq_abs] using h

/-- A natural number $n$ is a sum of three squares if and only if $(n : \mathbb{Z})$ lies in the
range of `QuadraticMap.weightedSumSquares ℤ (1 : Fin 3 → ℤ)`. -/
theorem isSumThreeSquares_iff_weightedSumSquares (n : ℕ) :
    n.IsSumThreeSquares ↔
      ∃ v : Fin 3 → ℤ, QuadraticMap.weightedSumSquares ℤ (1 : Fin 3 → ℤ) v = (n : ℤ) := by
  rw [isSumThreeSquares_iff_int]
  refine ⟨fun ⟨x, y, z, h⟩ ↦ ⟨![x, y, z], ?_⟩, fun ⟨v, h⟩ ↦ ⟨v 0, v 1, v 2, ?_⟩⟩
  · rw [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three]
    simp only [Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_smul, ← sq, h]
  · rw [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three] at h
    simpa only [Pi.one_apply, one_smul, ← sq] using h

/-- The natural number $0$ is a sum of three squares. -/
theorem isSumThreeSquares_zero : IsSumThreeSquares 0 := ⟨0, 0, 0, rfl⟩

/-- The natural number $1$ is a sum of three squares. -/
theorem isSumThreeSquares_one : IsSumThreeSquares 1 := ⟨1, 0, 0, rfl⟩

/-- The natural number $2$ is a sum of three squares. -/
theorem isSumThreeSquares_two : IsSumThreeSquares 2 := ⟨1, 1, 0, rfl⟩

/-- The natural number $3$ is a sum of three squares. -/
theorem isSumThreeSquares_three : IsSumThreeSquares 3 := ⟨1, 1, 1, rfl⟩

/-- Sums of three squares in $\mathbb{N}$ are closed under multiplication by arbitrary squares. -/
theorem IsSumThreeSquares.sq_mul {n : ℕ} (hn : n.IsSumThreeSquares) (d : ℕ) :
    (d ^ 2 * n).IsSumThreeSquares := by
  rcases hn with ⟨a, b, c, rfl⟩
  exact ⟨d * a, d * b, d * c, by ring⟩

/-- Every square of a natural number has remainder $0$, $1$, or $4$ modulo $8$. -/
theorem sq_emod_eight_mem (a : ℕ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  have hr : a = 4 * (a / 4) + a % 4 := (Nat.div_add_mod a 4).symm
  have hsq : a ^ 2 = 8 * (2 * (a / 4) ^ 2 + (a / 4) * (a % 4)) + (a % 4) ^ 2 := by
    conv_lhs => rw [hr]
    ring
  have hlt : a % 4 < 4 := Nat.mod_lt a (by decide)
  interval_cases a % 4 <;> norm_num at hsq <;> omega

/-- Every square of a natural number has remainder $0$ or $1$ modulo $4$. -/
theorem sq_emod_four_eq_zero_or_one (a : ℕ) : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
  have h8 := sq_emod_eight_mem a; omega

private lemma sq_mod_four (t : ℕ) : t ^ 2 % 4 = t % 2 := by
  exact_mod_cast Int.sq_emod_four (t : ℤ)

/-- For $n \in \mathbb{N}$, $4n$ is a sum of three squares if and only if $n$ is. -/
@[grind =]
theorem four_mul_isSumThreeSquares_iff (n : ℕ) :
    (4 * n).IsSumThreeSquares ↔ n.IsSumThreeSquares := by
  refine ⟨?_, fun h ↦ by simpa using h.sq_mul 2⟩
  rintro ⟨a, b, c, h⟩
  have ha4 := sq_mod_four a
  have hb4 := sq_mod_four b
  have hc4 := sq_mod_four c
  rcases Nat.dvd_of_mod_eq_zero (by omega : a % 2 = 0) with ⟨a', rfl⟩
  rcases Nat.dvd_of_mod_eq_zero (by omega : b % 2 = 0) with ⟨b', rfl⟩
  rcases Nat.dvd_of_mod_eq_zero (by omega : c % 2 = 0) with ⟨c', rfl⟩
  refine ⟨a', b', c', Nat.mul_left_cancel (by decide : 0 < 4) ?_⟩
  linarith [h, show (2 * a') ^ 2 + (2 * b') ^ 2 + (2 * c') ^ 2 =
    4 * (a' ^ 2 + b' ^ 2 + c' ^ 2) by ring]

/-- No natural number of the form $4^k (8l + 7)$ with $k, l \in \mathbb{N}$ is a sum of three
squares. -/
theorem IsThreeSquareExceptional.not_isSumThreeSquares {n : ℕ}
    (hn : n.IsThreeSquareExceptional) : ¬ n.IsSumThreeSquares := by
  rcases hn with ⟨k, l, rfl⟩
  induction k with
  | zero =>
    rintro ⟨a, b, c, h⟩
    have ha := sq_emod_eight_mem a
    have hb := sq_emod_eight_mem b
    have hc := sq_emod_eight_mem c
    omega
  | succ k ih => rwa [pow_succ', mul_assoc, four_mul_isSumThreeSquares_iff]

/-- There exists a natural number representable as a sum of three squares. -/
theorem exists_isSumThreeSquares : ∃ n : ℕ, n.IsSumThreeSquares := ⟨3, isSumThreeSquares_three⟩

/-- There exists a natural number not representable as a sum of three squares. -/
theorem exists_not_isSumThreeSquares : ∃ n : ℕ, ¬ n.IsSumThreeSquares :=
  ⟨7, isThreeSquareExceptional_seven.not_isSumThreeSquares⟩

end Nat

namespace Int

/-- If $n \in \mathbb{N}$ is three-square exceptional, then $(n : \mathbb{Z})$ is not a sum of
three integer squares. -/
theorem not_exists_sq_add_sq_add_sq_of_isThreeSquareExceptional {n : ℕ}
    (hn : n.IsThreeSquareExceptional) :
    ¬ ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) :=
  mt (Nat.isSumThreeSquares_iff_int n).mpr hn.not_isSumThreeSquares

end Int

end SumThreeSquares
