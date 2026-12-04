module

public import PaperLib.NumberTheory.Additive.PolygonalNumber.Defs
public import Mathlib.NumberTheory.Pell

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Triangular Number Multiples and Generalized Pell Recurrences

This module develops the arithmetic theory of ordinary triangular numbers $T(n) = n(n + 1)/2$ on
$\mathbb{N}$ and multiplicative Diophantine equations $k \, T(t) = T(\xi)$ via generalized Pell
equations $(2\xi + 1)^2 - k (2t + 1)^2 = 1 - k$. It establishes the square-completion criterion,
parity-normalized Pell actions, division-free forward Pell-step operators
`PaperLib.Nat.pellTriStepT` and `PaperLib.Nat.pellTriStepXi`, reflected (complement) Pell-step
operators `PaperLib.Int.pellTriReflectT`, `PaperLib.Int.pellTriReflectXi`,
`PaperLib.Nat.pellTriReflectT`, and `PaperLib.Nat.pellTriReflectXi` (at $(0, 0)$ and for
$v > 2(t + \xi + 1)$), existence of positive solutions with $\xi \equiv 0$, $k - 1$, and
$k - 1 - \xi_0 \pmod{k}$, the square vs. nonsquare finiteness dichotomy for $k > 1$, and
second-order linear and quadratic recurrence identities.

## Main declarations

- **Triangular numbers & Pell bridge**: `PaperLib.Nat.triangular`, `PaperLib.Nat.triangular_succ`,
  `PaperLib.Nat.two_mul_triangular`, `PaperLib.Nat.eight_mul_triangular_add_one`,
  `PaperLib.Nat.isSquare_eight_mul_add_one_iff`, `PaperLib.Nat.triangular_eq_polygonalNumber_three`,
  `PaperLib.Nat.coe_triangular`, `PaperLib.Nat.coe_triangular_eq_genPolygonal_three`,
  `PaperLib.Nat.triangular_strictMono`, `PaperLib.Nat.triangular_inj`,
  `PaperLib.Nat.mul_triangular_eq_triangular_iff`.
- **Parity-normalized Pell & forward step**: `PaperLib.Nat.pell_parity_norm`,
  `PaperLib.Nat.pellTriStepXi`, `PaperLib.Nat.pellTriStepT`,
  `PaperLib.Nat.mul_triangular_pellTriStep`, `PaperLib.Nat.pellTriStepXi_mod`,
  `PaperLib.Nat.lt_pellTriStepT`, `PaperLib.Nat.lt_pellTriStepXi`,
  `PaperLib.Nat.pellTriStepT_pos`, `PaperLib.Nat.pellTriStepXi_pos`.
- **Reflected Pell step**: `PaperLib.Int.pellTriReflectXi`, `PaperLib.Int.pellTriReflectT`,
  `PaperLib.Int.sq_sub_mul_sq_pellTriReflect`, `PaperLib.Int.pellTriReflectXi_add_add_one`,
  `PaperLib.Int.pellTriReflectT_nonneg`, `PaperLib.Int.pellTriReflectT_pos`,
  `PaperLib.Int.one_le_pellTriReflectXi`, `PaperLib.Int.pellTriReflectXi_pos`,
  `PaperLib.Int.pellTriReflectT_zero_pos`, `PaperLib.Int.pellTriReflectXi_zero_pos`,
  `PaperLib.Nat.pellTriReflectXi`, `PaperLib.Nat.pellTriReflectT`,
  `PaperLib.Nat.mul_triangular_pellTriReflect`, `PaperLib.Nat.pellTriReflectXi_mod`,
  `PaperLib.Nat.mul_triangular_pellTriReflect_zero`, `PaperLib.Nat.pellTriReflectXi_zero_mod`.
- **Existence, dichotomy & recurrences**: `PaperLib.Nat.exists_pos_pell_with_large_y`,
  `PaperLib.Nat.exists_pos_mul_triangular_eq_mod_zero`,
  `PaperLib.Nat.exists_pos_mul_triangular_eq_complement`,
  `PaperLib.Nat.exists_pos_mul_triangular_eq_mod_sub_one`,
  `PaperLib.Nat.infinite_setOf_mul_triangular_eq`,
  `PaperLib.Nat.finite_setOf_mul_triangular_eq_of_isSquare`,
  `PaperLib.Nat.infinite_setOf_mul_triangular_eq_iff`,
  `PaperLib.Int.triangular_recurrence_quadratic_invariant_base`,
  `PaperLib.Int.triangular_recurrence_quadratic_invariant_mul`,
  `PaperLib.Int.triangular_recurrence_quadratic_invariant`,
  `PaperLib.Int.triangular_recurrence_div_two`, `PaperLib.Int.triangular_recurrence_seq_div_two`,
  `PaperLib.Int.triangular_recurrence_xi_div_two`,
  `PaperLib.Int.triangular_recurrence_seq_xi_div_two`,
  `PaperLib.Int.triangular_recurrence_double_stride_sub`, `PaperLib.Nat.triangular_recurrence`,
  `PaperLib.Nat.triangular_recurrence_xi`, `PaperLib.Nat.pellTriStepT_two_step`,
  `PaperLib.Nat.pellTriStepXi_two_step`, `PaperLib.Nat.pellTriSeq`,
  `PaperLib.Nat.mul_triangular_pellTriSeq`, `PaperLib.Nat.pellTriSeq_fst_recurrence`,
  `PaperLib.Nat.pellTriSeq_snd_recurrence`, `PaperLib.Nat.pellTriSeq_fst_triangular_recurrence`,
  `PaperLib.Nat.pellTriSeq_snd_triangular_recurrence`.
-/

public section

namespace PaperLib

section TriangularBasics

namespace Nat

/-- The $n$-th ordinary triangular number $T(n) = \frac{n(n + 1)}{2}$ on $\mathbb{N}$. -/
@[expose] def triangular (n : ℕ) : ℕ := n * (n + 1) / 2

/-- Defining formula for `PaperLib.Nat.triangular`. -/
theorem triangular_def (n : ℕ) : triangular n = n * (n + 1) / 2 := rfl

/-- The $0$-th triangular number is $0$. -/
@[simp, grind =] theorem triangular_zero : triangular 0 = 0 := rfl

/-- The $1$-st triangular number is $1$. -/
@[simp, grind =] theorem triangular_one : triangular 1 = 1 := rfl

/-- The $2$-nd triangular number is $3$. -/
@[simp, grind =] theorem triangular_two : triangular 2 = 3 := rfl

/-- Successor recurrence $T(n + 1) = T(n) + (n + 1)$ for triangular numbers. -/
@[simp, grind =]
theorem triangular_succ (n : ℕ) : triangular (n + 1) = triangular n + (n + 1) := by
  rw [triangular_def, triangular_def,
    show (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) by ring,
    Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- Twice the $n$-th triangular number equals $n(n + 1)$. -/
@[simp, grind =]
theorem two_mul_triangular (n : ℕ) : 2 * triangular n = n * (n + 1) := by
  rw [triangular_def]; exact Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

/-- Square completion identity $8 T(n) + 1 = (2n + 1)^2$ for triangular numbers. -/
theorem eight_mul_triangular_add_one (n : ℕ) : 8 * triangular n + 1 = (2 * n + 1) ^ 2 := by
  have h := two_mul_triangular n; linear_combination 4 * h

/-- Squareness criterion: $8N + 1$ is a square if and only if $N$ is a triangular number. -/
theorem isSquare_eight_mul_add_one_iff (N : ℕ) :
    IsSquare (8 * N + 1) ↔ ∃ n : ℕ, triangular n = N := by
  refine ⟨?_, fun ⟨n, hn⟩ ↦ ⟨2 * n + 1, by rw [← hn, eight_mul_triangular_add_one, sq]⟩⟩
  rintro ⟨r, hr⟩
  rcases Nat.even_or_odd r with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · have : 8 * N + 1 = 4 * (n * n) := by linear_combination hr
    omega
  · have htri := eight_mul_triangular_add_one n; rw [sq] at htri
    have : 8 * N + 1 = 8 * triangular n + 1 := hr.trans htri.symm
    exact ⟨n, by omega⟩

/-- Identification of `PaperLib.Nat.triangular n` with `PaperLib.Nat.polygonalNumber 3 n`. -/
theorem triangular_eq_polygonalNumber_three (n : ℕ) : triangular n = polygonalNumber 3 n :=
  (polygonalNumber_three_left n).symm

/-- Integer cast formula $(T(n) : \mathbb{Z}) = \frac{n(n + 1)}{2}$. -/
theorem coe_triangular (n : ℕ) : (triangular n : ℤ) = (n : ℤ) * ((n : ℤ) + 1) / 2 := by
  have : (2 * triangular n : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
    exact_mod_cast two_mul_triangular n
  omega

/-- Identification of `(PaperLib.Nat.triangular n : ℤ)` with `PaperLib.Nat.genPolygonal 3 n`. -/
theorem coe_triangular_eq_genPolygonal_three (n : ℕ) :
    (triangular n : ℤ) = genPolygonal 3 n := by
  rw [triangular_eq_polygonalNumber_three, coe_polygonalNumber (by decide : 2 ≤ 3)]

/-- The triangular number sequence $n \mapsto T(n)$ is strictly increasing on $\mathbb{N}$. -/
theorem triangular_strictMono : StrictMono triangular :=
  strictMono_nat_of_lt_succ fun n ↦ by rw [triangular_succ]; omega

/-- The triangular number map $n \mapsto T(n)$ is injective on $\mathbb{N}$. -/
theorem triangular_inj : Function.Injective triangular := triangular_strictMono.injective

/-- Two triangular numbers are equal if and only if their indices are equal. -/
@[simp, grind =]
theorem triangular_eq_triangular_iff {m n : ℕ} : triangular m = triangular n ↔ m = n :=
  triangular_inj.eq_iff

/-- A triangular number $T(n)$ vanishes if and only if $n = 0$. -/
@[simp, grind =]
theorem triangular_eq_zero_iff {n : ℕ} : triangular n = 0 ↔ n = 0 :=
  ⟨fun h ↦ triangular_inj (h.trans triangular_zero.symm), fun h ↦ by simp [h]⟩

/-- A triangular number $T(n)$ is positive if and only if $n > 0$. -/
@[simp, grind =]
theorem triangular_pos_iff {n : ℕ} : 0 < triangular n ↔ 0 < n :=
  ⟨fun h ↦ triangular_strictMono.lt_iff_lt.mp (by simpa using h),
    fun h ↦ by simpa using triangular_strictMono h⟩

end Nat

end TriangularBasics

section PellBridge

namespace Nat

/-- Equivalence between $k \, T(t) = T(\xi)$ and $(2\xi + 1)^2 - k (2t + 1)^2 = 1 - k$. -/
theorem mul_triangular_eq_triangular_iff (k t ξ : ℕ) :
    k * triangular t = triangular ξ ↔
      (2 * (ξ : ℤ) + 1) ^ 2 - (k : ℤ) * (2 * (t : ℤ) + 1) ^ 2 = 1 - (k : ℤ) := by
  have ht : (2 * triangular t : ℤ) = (t : ℤ) * ((t : ℤ) + 1) := by
    exact_mod_cast two_mul_triangular t
  have hxi : (2 * triangular ξ : ℤ) = (ξ : ℤ) * ((ξ : ℤ) + 1) := by
    exact_mod_cast two_mul_triangular ξ
  have hid : (2 * (ξ : ℤ) + 1) ^ 2 - (k : ℤ) * (2 * (t : ℤ) + 1) ^ 2 - (1 - (k : ℤ)) =
      8 * ((triangular ξ : ℤ) - (k : ℤ) * (triangular t : ℤ)) := by
    linear_combination -4 * hxi + 4 * (k : ℤ) * ht
  have hcast : k * triangular t = triangular ξ ↔
      (k : ℤ) * (triangular t : ℤ) = (triangular ξ : ℤ) := by exact_mod_cast Iff.rfl
  rw [hcast]; omega

/-- Degenerate case $k = 0$: $0 \cdot T(t) = T(\xi)$ if and only if $\xi = 0$. -/
theorem zero_mul_triangular_eq_triangular_iff (t ξ : ℕ) :
    0 * triangular t = triangular ξ ↔ ξ = 0 := by
  rw [zero_mul, eq_comm, triangular_eq_zero_iff]

/-- Degenerate case $k = 1$: $1 \cdot T(t) = T(\xi)$ if and only if $t = \xi$. -/
theorem one_mul_triangular_eq_triangular_iff (t ξ : ℕ) :
    1 * triangular t = triangular ξ ↔ t = ξ := by
  rw [one_mul, triangular_eq_triangular_iff]

end Nat

end PellBridge

section ForwardPellStep

namespace Nat

/-- Parity-normalized Pell pair $(u^2 + k v^2, 2uv)$ satisfies $(u')^2 - k(v')^2 = 1$,
$u' \equiv 1 \pmod{2k}$, and $2 \mid v'$. -/
theorem pell_parity_norm {k u v : ℕ} (hk : 0 < k)
    (hpell : (u : ℤ) ^ 2 - (k : ℤ) * (v : ℤ) ^ 2 = 1) :
    ((u ^ 2 + k * v ^ 2 : ℕ) : ℤ) ^ 2 - (k : ℤ) * ((2 * u * v : ℕ) : ℤ) ^ 2 = 1 ∧
      (u ^ 2 + k * v ^ 2) % (2 * k) = 1 ∧ (2 * u * v) % 2 = 0 := by
  refine ⟨by push_cast; linear_combination ((u : ℤ) ^ 2 - (k : ℤ) * (v : ℤ) ^ 2 + 1) * hpell,
    ?_, by rw [mul_assoc, Nat.mul_mod_right]⟩
  have heq : u ^ 2 + k * v ^ 2 = 1 + (2 * k) * v ^ 2 := by zify; linear_combination hpell
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Division-free forward Pell-step operator on the $\xi$-coordinate for $k \, T(t) = T(\xi)$. -/
@[expose] def pellTriStepXi (k u v t ξ : ℕ) : ℕ :=
  ξ + k * v * (v * (2 * ξ + 1) + u * (2 * t + 1))

/-- Division-free forward Pell-step operator on the $t$-coordinate for $k \, T(t) = T(\xi)$. -/
@[expose] def pellTriStepT (k u v t ξ : ℕ) : ℕ :=
  t + v * (u * (2 * ξ + 1) + k * v * (2 * t + 1))

/-- Defining formula for `PaperLib.Nat.pellTriStepXi`. -/
theorem pellTriStepXi_def (k u v t ξ : ℕ) :
    pellTriStepXi k u v t ξ = ξ + k * v * (v * (2 * ξ + 1) + u * (2 * t + 1)) := rfl

/-- Defining formula for `PaperLib.Nat.pellTriStepT`. -/
theorem pellTriStepT_def (k u v t ξ : ℕ) :
    pellTriStepT k u v t ξ = t + v * (u * (2 * ξ + 1) + k * v * (2 * t + 1)) := rfl

/-- Linear transformation of $2\xi + 1$ under `PaperLib.Nat.pellTriStepXi`. -/
theorem two_mul_pellTriStepXi_add_one (k u v t ξ : ℕ) :
    2 * (pellTriStepXi k u v t ξ : ℤ) + 1 =
      (1 + 2 * (k : ℤ) * (v : ℤ) ^ 2) * (2 * (ξ : ℤ) + 1) +
        2 * (k : ℤ) * (u : ℤ) * (v : ℤ) * (2 * (t : ℤ) + 1) := by
  rw [pellTriStepXi_def]; push_cast; ring

/-- Linear transformation of $2t + 1$ under `PaperLib.Nat.pellTriStepT`. -/
theorem two_mul_pellTriStepT_add_one (k u v t ξ : ℕ) :
    2 * (pellTriStepT k u v t ξ : ℤ) + 1 =
      2 * (u : ℤ) * (v : ℤ) * (2 * (ξ : ℤ) + 1) +
        (1 + 2 * (k : ℤ) * (v : ℤ) ^ 2) * (2 * (t : ℤ) + 1) := by
  rw [pellTriStepT_def]; push_cast; ring

/-- The forward Pell-step operators preserve $k \, T(t) = T(\xi)$ whenever $u^2 - k v^2 = 1$. -/
theorem mul_triangular_pellTriStep {k u v t ξ : ℕ}
    (hpell : (u : ℤ) ^ 2 - (k : ℤ) * (v : ℤ) ^ 2 = 1) (hsol : k * triangular t = triangular ξ) :
    k * triangular (pellTriStepT k u v t ξ) = triangular (pellTriStepXi k u v t ξ) := by
  rw [mul_triangular_eq_triangular_iff] at hsol ⊢
  rw [two_mul_pellTriStepXi_add_one, two_mul_pellTriStepT_add_one]
  linear_combination
    ((1 + 2 * (k : ℤ) * (v : ℤ) ^ 2) ^ 2 - 4 * (k : ℤ) * (u : ℤ) ^ 2 * (v : ℤ) ^ 2) * hsol -
      4 * (k : ℤ) * (v : ℤ) ^ 2 * (1 - (k : ℤ)) * hpell

/-- Invariance of residue class $\mathrm{pellTriStepXi}(k, u, v, t, \xi) \bmod k = \xi \bmod k$. -/
theorem pellTriStepXi_mod (k u v t ξ : ℕ) :
    pellTriStepXi k u v t ξ % k = ξ % k := by
  rw [pellTriStepXi_def, mul_assoc, Nat.add_mul_mod_self_left]

/-- Strict growth $t < \mathrm{pellTriStepT}(k, u, v, t, \xi)$ whenever $u, v > 0$. -/
theorem lt_pellTriStepT {k u v : ℕ} (hu : 0 < u) (hv : 0 < v) (t ξ : ℕ) :
    t < pellTriStepT k u v t ξ := by
  rw [pellTriStepT_def]; have : 0 < v * (u * (2 * ξ + 1) + k * v * (2 * t + 1)) := by positivity
  omega

/-- Strict growth $\xi < \mathrm{pellTriStepXi}(k, u, v, t, \xi)$ whenever $k, v > 0$. -/
theorem lt_pellTriStepXi {k u v : ℕ} (hk : 0 < k) (hv : 0 < v) (t ξ : ℕ) :
    ξ < pellTriStepXi k u v t ξ := by
  rw [pellTriStepXi_def]; have : 0 < k * v * (v * (2 * ξ + 1) + u * (2 * t + 1)) := by positivity
  omega

/-- Positivity of `PaperLib.Nat.pellTriStepT` when $u, v > 0$. -/
theorem pellTriStepT_pos {k u v : ℕ} (hu : 0 < u) (hv : 0 < v) (t ξ : ℕ) :
    0 < pellTriStepT k u v t ξ :=
  Nat.zero_lt_of_lt (lt_pellTriStepT hu hv t ξ)

/-- Positivity of `PaperLib.Nat.pellTriStepXi` when $k, v > 0$. -/
theorem pellTriStepXi_pos {k u v : ℕ} (hk : 0 < k) (hv : 0 < v) (t ξ : ℕ) :
    0 < pellTriStepXi k u v t ξ :=
  Nat.zero_lt_of_lt (lt_pellTriStepXi hk hv t ξ)

end Nat

end ForwardPellStep

section ReflectedPellStep

namespace Int

private lemma lt_of_sq_sub_sq_pos {a b : ℤ} (ha : 0 < a) (h : 0 < a ^ 2 - b ^ 2) : b < a := by
  by_contra! hle
  have hsq : a ^ 2 ≤ b ^ 2 := by rw [sq, sq]; exact mul_self_le_mul_self ha.le hle
  omega

/-- Reflected (complement) Pell-step operator on the $\xi$-coordinate over $\mathbb{Z}$. -/
@[expose] def pellTriReflectXi (k u v t ξ : ℤ) : ℤ :=
  k * v * (u * (2 * t + 1) - v * (2 * ξ + 1)) - ξ - 1

/-- Reflected (complement) Pell-step operator on the $t$-coordinate over $\mathbb{Z}$. -/
@[expose] def pellTriReflectT (k u v t ξ : ℤ) : ℤ :=
  t + v * (k * v * (2 * t + 1) - u * (2 * ξ + 1))

/-- Defining formula for `PaperLib.Int.pellTriReflectXi`. -/
theorem pellTriReflectXi_def (k u v t ξ : ℤ) :
    pellTriReflectXi k u v t ξ = k * v * (u * (2 * t + 1) - v * (2 * ξ + 1)) - ξ - 1 := rfl

/-- Defining formula for `PaperLib.Int.pellTriReflectT`. -/
theorem pellTriReflectT_def (k u v t ξ : ℤ) :
    pellTriReflectT k u v t ξ = t + v * (k * v * (2 * t + 1) - u * (2 * ξ + 1)) := rfl

/-- Linear expression for $2\,\mathrm{pellTriReflectXi}(k, u, v, t, \xi) + 1$. -/
theorem two_mul_pellTriReflectXi_add_one (k u v t ξ : ℤ) :
    2 * pellTriReflectXi k u v t ξ + 1 =
      2 * k * u * v * (2 * t + 1) - (1 + 2 * k * v ^ 2) * (2 * ξ + 1) := by
  rw [pellTriReflectXi_def]; ring

/-- Linear expression for $2\,\mathrm{pellTriReflectT}(k, u, v, t, \xi) + 1$. -/
theorem two_mul_pellTriReflectT_add_one (k u v t ξ : ℤ) :
    2 * pellTriReflectT k u v t ξ + 1 =
      (1 + 2 * k * v ^ 2) * (2 * t + 1) - 2 * u * v * (2 * ξ + 1) := by
  rw [pellTriReflectT_def]; ring

/-- Preservation of $(2\xi + 1)^2 - k(2t + 1)^2 = 1 - k$ under the reflected Pell step. -/
theorem sq_sub_mul_sq_pellTriReflect {k u v t ξ : ℤ}
    (hpell : u ^ 2 - k * v ^ 2 = 1) (hsol : (2 * ξ + 1) ^ 2 - k * (2 * t + 1) ^ 2 = 1 - k) :
    (2 * pellTriReflectXi k u v t ξ + 1) ^ 2 -
      k * (2 * pellTriReflectT k u v t ξ + 1) ^ 2 = 1 - k := by
  rw [two_mul_pellTriReflectXi_add_one, two_mul_pellTriReflectT_add_one]
  linear_combination ((1 + 2 * k * v ^ 2) ^ 2 - 4 * k * u ^ 2 * v ^ 2) * hsol -
    4 * k * v ^ 2 * (1 - k) * hpell

/-- Exact complement relation
$\mathrm{pellTriReflectXi}(k, u, v, t, \xi) + \xi + 1 = k v (u(2t + 1) - v(2\xi + 1))$. -/
theorem pellTriReflectXi_add_add_one (k u v t ξ : ℤ) :
    pellTriReflectXi k u v t ξ + ξ + 1 = k * (v * (u * (2 * t + 1) - v * (2 * ξ + 1))) := by
  rw [pellTriReflectXi_def]; ring

/-- Quadratic norm difference
$(u(2t + 1))^2 - (v(2\xi + 1))^2 = (2t + 1)^2 + (k - 1) v^2$ for Pell solutions. -/
theorem mul_add_one_sq_sub_mul_add_one_sq {k u v t ξ : ℤ}
    (hpell : u ^ 2 - k * v ^ 2 = 1) (hsol : (2 * ξ + 1) ^ 2 - k * (2 * t + 1) ^ 2 = 1 - k) :
    (u * (2 * t + 1)) ^ 2 - (v * (2 * ξ + 1)) ^ 2 = (2 * t + 1) ^ 2 + (k - 1) * v ^ 2 := by
  linear_combination (2 * t + 1) ^ 2 * hpell - v ^ 2 * hsol

/-- Inequality $v(2\xi + 1) < u(2t + 1)$ for $k \ge 2$, $u \ge 1$, and $t \ge 0$. -/
theorem v_mul_lt_u_mul_of_pell {k u v t ξ : ℤ} (hk : 2 ≤ k) (hu : 1 ≤ u) (ht : 0 ≤ t)
    (hpell : u ^ 2 - k * v ^ 2 = 1) (hsol : (2 * ξ + 1) ^ 2 - k * (2 * t + 1) ^ 2 = 1 - k) :
    v * (2 * ξ + 1) < u * (2 * t + 1) := by
  have hsq := mul_add_one_sq_sub_mul_add_one_sq hpell hsol
  have : 0 ≤ (k - 1) * v ^ 2 := mul_nonneg (by omega) (sq_nonneg v)
  have : 0 < (2 * t + 1) ^ 2 := by positivity
  have hpos : 0 < (u * (2 * t + 1)) ^ 2 - (v * (2 * ξ + 1)) ^ 2 := by rw [hsq]; omega
  exact lt_of_sq_sub_sq_pos (mul_pos (by omega) (by omega)) hpos

/-- Nonnegativity $0 \le \mathrm{pellTriReflectT}(k, u, v, t, \xi)$ for $k \ge 2$ and $t \ge 0$. -/
theorem pellTriReflectT_nonneg {k u v t ξ : ℤ} (hk : 2 ≤ k) (ht : 0 ≤ t)
    (hpell : u ^ 2 - k * v ^ 2 = 1) (hsol : (2 * ξ + 1) ^ 2 - k * (2 * t + 1) ^ 2 = 1 - k) :
    0 ≤ pellTriReflectT k u v t ξ := by
  have h2 := two_mul_pellTriReflectT_add_one k u v t ξ
  have hsq : ((1 + 2 * k * v ^ 2) * (2 * t + 1)) ^ 2 - (2 * u * v * (2 * ξ + 1)) ^ 2 =
      (2 * t + 1) ^ 2 + 4 * (k - 1) * u ^ 2 * v ^ 2 := by
    linear_combination -4 * k * v ^ 2 * (2 * t + 1) ^ 2 * hpell - 4 * u ^ 2 * v ^ 2 * hsol
  have : 0 ≤ k - 1 := by omega
  have : 0 ≤ 4 * (k - 1) * u ^ 2 * v ^ 2 := by positivity
  have : 0 < (2 * t + 1) ^ 2 := by positivity
  have hpos : 0 < ((1 + 2 * k * v ^ 2) * (2 * t + 1)) ^ 2 - (2 * u * v * (2 * ξ + 1)) ^ 2 := by
    rw [hsq]; omega
  have : 0 ≤ k := by omega
  have hlt := lt_of_sq_sub_sq_pos (mul_pos (by positivity) (by omega)) hpos
  omega

/-- Second quadratic norm difference
$(k v (2t + 1))^2 - (u (2\xi + 1))^2 = k(k - 1)v^2 - k(2t + 1)^2 + (k - 1)$. -/
theorem mul_pell_sq_sub_mul_sq {k u v t ξ : ℤ}
    (hpell : u ^ 2 - k * v ^ 2 = 1) (hsol : (2 * ξ + 1) ^ 2 - k * (2 * t + 1) ^ 2 = 1 - k) :
    (k * v * (2 * t + 1)) ^ 2 - (u * (2 * ξ + 1)) ^ 2 =
      k * (k - 1) * v ^ 2 - k * (2 * t + 1) ^ 2 + (k - 1) := by
  linear_combination -(2 * ξ + 1) ^ 2 * hpell - (1 + k * v ^ 2) * hsol

/-- Strict positivity $0 < \mathrm{pellTriReflectT}(k, u, v, t, \xi)$ when $k \ge 2$,
$t \ge 0$, $\xi \ge 0$, and $v > 2(t + \xi + 1)$. -/
theorem pellTriReflectT_pos {k u v t ξ : ℤ} (hk : 2 ≤ k) (ht : 0 ≤ t) (hxi : 0 ≤ ξ)
    (hpell : u ^ 2 - k * v ^ 2 = 1) (hsol : (2 * ξ + 1) ^ 2 - k * (2 * t + 1) ^ 2 = 1 - k)
    (hv : 2 * (t + ξ + 1) < v) : 0 < pellTriReflectT k u v t ξ := by
  have hv_pos : 0 < v := by omega
  have hvt_sq : (2 * t + 1) ^ 2 < v ^ 2 := by
    rw [sq, sq]; exact mul_self_lt_mul_self (by omega) (by omega)
  have hk_pos : 0 < k := by omega
  have : 0 ≤ k - 2 := by omega
  have hk_sq : 0 ≤ k * (k - 1) * v ^ 2 - k * v ^ 2 := by
    rw [show k * (k - 1) * v ^ 2 - k * v ^ 2 = k * (k - 2) * v ^ 2 by ring]; positivity
  have hk_lt : k * (2 * t + 1) ^ 2 < k * v ^ 2 := mul_lt_mul_of_pos_left hvt_sq hk_pos
  have hsq := mul_pell_sq_sub_mul_sq hpell hsol
  have hdiff_pos : 0 < (k * v * (2 * t + 1)) ^ 2 - (u * (2 * ξ + 1)) ^ 2 := by rw [hsq]; omega
  have hlt := lt_of_sq_sub_sq_pos (mul_pos (mul_pos hk_pos hv_pos) (by omega)) hdiff_pos
  have hprod : 0 < v * (k * v * (2 * t + 1) - u * (2 * ξ + 1)) := mul_pos hv_pos (by omega)
  rw [pellTriReflectT_def]; omega

/-- Lower bound $1 \le \mathrm{pellTriReflectXi}(k, u, v, t, \xi)$ when $k \ge 2$, $u \ge 1$,
$t \ge 0$, $\xi \ge 0$, and $v > 2(t + \xi + 1)$. -/
theorem one_le_pellTriReflectXi {k u v t ξ : ℤ} (hk : 2 ≤ k) (hu : 1 ≤ u) (ht : 0 ≤ t)
    (hxi : 0 ≤ ξ) (hpell : u ^ 2 - k * v ^ 2 = 1)
    (hsol : (2 * ξ + 1) ^ 2 - k * (2 * t + 1) ^ 2 = 1 - k) (hv : 2 * (t + ξ + 1) < v) :
    1 ≤ pellTriReflectXi k u v t ξ := by
  have ht'_pos := pellTriReflectT_pos hk ht hxi hpell hsol hv
  have hv_pos : 0 < v := by omega
  have hk_pos : 0 < k := by omega
  have hvv : v ≤ v * v := by
    simpa using mul_le_mul_of_nonneg_left (by omega : (1 : ℤ) ≤ v) hv_pos.le
  have hU : k * (2 * t + 1) < 1 + 2 * k * v ^ 2 := by
    have h1 : k * (2 * t + 1) < k * v := mul_lt_mul_of_pos_left (by omega) hk_pos
    have h2 : k * v ≤ k * v ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hvv hk_pos.le
    have h3 : k * v ^ 2 ≤ 2 * k * v ^ 2 := by linarith only [show 0 ≤ k * v ^ 2 by positivity]
    omega
  have hU_sq : (k * (2 * t + 1)) ^ 2 < (1 + 2 * k * v ^ 2) ^ 2 := by
    rw [sq, sq]; exact mul_self_lt_mul_self (mul_pos hk_pos (by omega)).le hU
  have : 0 ≤ k - 1 := by omega
  have : 0 ≤ k - 2 := by omega
  have hk_sq : 0 ≤ (k * (2 * t + 1)) ^ 2 - k * (2 * t + 1) ^ 2 := by
    rw [show (k * (2 * t + 1)) ^ 2 - k * (2 * t + 1) ^ 2 = k * (k - 1) * (2 * t + 1) ^ 2 by ring]
    positivity
  have hkU_sq : 0 ≤ (k - 1) * (1 + 2 * k * v ^ 2) ^ 2 - (1 + 2 * k * v ^ 2) ^ 2 := by
    rw [show (k - 1) * (1 + 2 * k * v ^ 2) ^ 2 - (1 + 2 * k * v ^ 2) ^ 2 =
      (k - 2) * (1 + 2 * k * v ^ 2) ^ 2 by ring]; positivity
  have hsq_xi : (2 * k * u * v * (2 * t + 1)) ^ 2 - ((1 + 2 * k * v ^ 2) * (2 * ξ + 1)) ^ 2 =
      (k - 1) * (1 + 2 * k * v ^ 2) ^ 2 - k * (2 * t + 1) ^ 2 := by
    linear_combination
      4 * k ^ 2 * v ^ 2 * (2 * t + 1) ^ 2 * hpell - (1 + 2 * k * v ^ 2) ^ 2 * hsol
  have hdiff_xi :
      0 < (2 * k * u * v * (2 * t + 1)) ^ 2 - ((1 + 2 * k * v ^ 2) * (2 * ξ + 1)) ^ 2 := by
    rw [hsq_xi]; omega
  have hkuv_pos : 0 < 2 * k * u * v * (2 * t + 1) :=
    mul_pos (mul_pos (mul_pos (by omega) (by omega)) hv_pos) (by omega)
  have h2xi_pos : 0 < 2 * pellTriReflectXi k u v t ξ + 1 := by
    rw [two_mul_pellTriReflectXi_add_one]
    exact sub_pos.mpr
      (lt_of_sq_sub_sq_pos (b := (1 + 2 * k * v ^ 2) * (2 * ξ + 1)) hkuv_pos hdiff_xi)
  have hsol' := sq_sub_mul_sq_pellTriReflect hpell hsol
  have ht'_sq : 9 ≤ (2 * pellTriReflectT k u v t ξ + 1) ^ 2 := by nlinarith only [ht'_pos]
  have hk_mul : 9 * k ≤ k * (2 * pellTriReflectT k u v t ξ + 1) ^ 2 := by
    nlinarith only [ht'_sq, hk]
  have hxi'_gt : 1 < (2 * pellTriReflectXi k u v t ξ + 1) ^ 2 := by omega
  have h2xi_gt : 1 < 2 * pellTriReflectXi k u v t ξ + 1 :=
    lt_of_sq_sub_sq_pos h2xi_pos (by simpa using sub_pos.mpr hxi'_gt)
  omega

/-- Strict positivity $0 < \mathrm{pellTriReflectXi}(k, u, v, t, \xi)$ when $k \ge 2$,
$u \ge 1$, $t \ge 0$, $\xi \ge 0$, and $v > 2(t + \xi + 1)$. -/
theorem pellTriReflectXi_pos {k u v t ξ : ℤ} (hk : 2 ≤ k) (hu : 1 ≤ u) (ht : 0 ≤ t) (hxi : 0 ≤ ξ)
    (hpell : u ^ 2 - k * v ^ 2 = 1) (hsol : (2 * ξ + 1) ^ 2 - k * (2 * t + 1) ^ 2 = 1 - k)
    (hv : 2 * (t + ξ + 1) < v) : 0 < pellTriReflectXi k u v t ξ := by
  have := one_le_pellTriReflectXi hk hu ht hxi hpell hsol hv; omega

/-- Positivity of `PaperLib.Int.pellTriReflectT` at $(0, 0)$ for any $k \ge 2$ and $v \ge 1$. -/
theorem pellTriReflectT_zero_pos {k u v : ℤ} (hk : 2 ≤ k) (hv : 1 ≤ v)
    (hpell : u ^ 2 - k * v ^ 2 = 1) : 0 < pellTriReflectT k u v 0 0 := by
  have hdiff : (k * v) ^ 2 - u ^ 2 = (k ^ 2 - k) * v ^ 2 - 1 := by linear_combination -hpell
  have hk2 : 2 ≤ k ^ 2 - k := by nlinarith only [hk]
  have hv2 : 1 ≤ v ^ 2 := by nlinarith only [hv]
  have hpos : 0 < (k * v) ^ 2 - u ^ 2 := by nlinarith only [hdiff, hk2, hv2]
  have hlt : u < k * v := lt_of_sq_sub_sq_pos (mul_pos (by omega) hv) hpos
  rw [pellTriReflectT_def]; nlinarith only [hv, hlt]

/-- Positivity of `PaperLib.Int.pellTriReflectXi` at $(0, 0)$ for any $k \ge 2$, $u \ge 1$,
$v \ge 1$. -/
theorem pellTriReflectXi_zero_pos {k u v : ℤ} (hk : 2 ≤ k) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hpell : u ^ 2 - k * v ^ 2 = 1) : 0 < pellTriReflectXi k u v 0 0 := by
  have hdiff : u ^ 2 - v ^ 2 = (k - 1) * v ^ 2 + 1 := by linear_combination hpell
  have hlt : v < u := lt_of_sq_sub_sq_pos hu (by nlinarith only [hdiff, hk, hv])
  have hkv : 2 ≤ k * v := by nlinarith only [hk, hv]
  have huv : 1 ≤ u - v := by omega
  rw [pellTriReflectXi_def]; nlinarith only [hkv, huv]

end Int

namespace Nat

/-- Natural-number lift of the reflected Pell-step operator on the $\xi$-coordinate. -/
@[expose] def pellTriReflectXi (k u v t ξ : ℕ) : ℕ := (Int.pellTriReflectXi k u v t ξ).toNat

/-- Natural-number lift of the reflected Pell-step operator on the $t$-coordinate. -/
@[expose] def pellTriReflectT (k u v t ξ : ℕ) : ℕ := (Int.pellTriReflectT k u v t ξ).toNat

/-- Defining formula for `PaperLib.Nat.pellTriReflectXi`. -/
theorem pellTriReflectXi_def (k u v t ξ : ℕ) :
    pellTriReflectXi k u v t ξ = (Int.pellTriReflectXi k u v t ξ).toNat := rfl

/-- Defining formula for `PaperLib.Nat.pellTriReflectT`. -/
theorem pellTriReflectT_def (k u v t ξ : ℕ) :
    pellTriReflectT k u v t ξ = (Int.pellTriReflectT k u v t ξ).toNat := rfl

/-- Integer cast of `PaperLib.Nat.pellTriReflectXi` when $k \ge 2$ and $v > 2(t + \xi + 1)$. -/
theorem coe_pellTriReflectXi {k u v t ξ : ℕ} (hk : 1 < k) (hu : 0 < u) (hv : 2 * (t + ξ + 1) < v)
    (hpell : (u : ℤ) ^ 2 - (k : ℤ) * (v : ℤ) ^ 2 = 1) (hsol : k * triangular t = triangular ξ) :
    (pellTriReflectXi k u v t ξ : ℤ) = Int.pellTriReflectXi k u v t ξ :=
  Int.toNat_of_nonneg (Int.pellTriReflectXi_pos (by omega) (by omega) (Nat.cast_nonneg t)
    (Nat.cast_nonneg ξ) hpell ((mul_triangular_eq_triangular_iff k t ξ).mp hsol)
    (by exact_mod_cast hv)).le

/-- Integer cast of `PaperLib.Nat.pellTriReflectT` when $k \ge 2$ and $v > 2(t + \xi + 1)$. -/
theorem coe_pellTriReflectT {k u v t ξ : ℕ} (hk : 1 < k) (hv : 2 * (t + ξ + 1) < v)
    (hpell : (u : ℤ) ^ 2 - (k : ℤ) * (v : ℤ) ^ 2 = 1) (hsol : k * triangular t = triangular ξ) :
    (pellTriReflectT k u v t ξ : ℤ) = Int.pellTriReflectT k u v t ξ :=
  Int.toNat_of_nonneg (Int.pellTriReflectT_pos (by omega) (Nat.cast_nonneg t)
    (Nat.cast_nonneg ξ) hpell ((mul_triangular_eq_triangular_iff k t ξ).mp hsol)
    (by exact_mod_cast hv)).le

/-- Positivity of `PaperLib.Nat.pellTriReflectT` when $k \ge 2$ and $v > 2(t + \xi + 1)$. -/
theorem pellTriReflectT_pos {k u v t ξ : ℕ} (hk : 1 < k) (hv : 2 * (t + ξ + 1) < v)
    (hpell : (u : ℤ) ^ 2 - (k : ℤ) * (v : ℤ) ^ 2 = 1) (hsol : k * triangular t = triangular ξ) :
    0 < pellTriReflectT k u v t ξ := by
  rw [pellTriReflectT_def, Int.lt_toNat]
  exact Int.pellTriReflectT_pos (by omega) (Nat.cast_nonneg t) (Nat.cast_nonneg ξ)
    hpell ((mul_triangular_eq_triangular_iff k t ξ).mp hsol) (by exact_mod_cast hv)

/-- Positivity of `PaperLib.Nat.pellTriReflectXi` when $k \ge 2$, $u > 0$, and
$v > 2(t + \xi + 1)$. -/
theorem pellTriReflectXi_pos {k u v t ξ : ℕ} (hk : 1 < k) (hu : 0 < u) (hv : 2 * (t + ξ + 1) < v)
    (hpell : (u : ℤ) ^ 2 - (k : ℤ) * (v : ℤ) ^ 2 = 1) (hsol : k * triangular t = triangular ξ) :
    0 < pellTriReflectXi k u v t ξ := by
  rw [pellTriReflectXi_def, Int.lt_toNat]
  exact Int.pellTriReflectXi_pos (by omega) (by omega) (Nat.cast_nonneg t) (Nat.cast_nonneg ξ)
    hpell ((mul_triangular_eq_triangular_iff k t ξ).mp hsol) (by exact_mod_cast hv)

/-- Preservation of $k \, T(t) = T(\xi)$ under the natural-number reflected Pell step. -/
theorem mul_triangular_pellTriReflect {k u v t ξ : ℕ}
    (hk : 1 < k) (hu : 0 < u) (hv : 2 * (t + ξ + 1) < v)
    (hpell : (u : ℤ) ^ 2 - (k : ℤ) * (v : ℤ) ^ 2 = 1) (hsol : k * triangular t = triangular ξ) :
    k * triangular (pellTriReflectT k u v t ξ) = triangular (pellTriReflectXi k u v t ξ) := by
  have hxi := coe_pellTriReflectXi hk hu hv hpell hsol
  have ht := coe_pellTriReflectT hk hv hpell hsol
  rw [mul_triangular_eq_triangular_iff] at hsol ⊢
  rw [hxi, ht]; exact Int.sq_sub_mul_sq_pellTriReflect hpell hsol

/-- Modular complement law
$\mathrm{pellTriReflectXi}(k, u, v, t, \xi) \bmod k = k - 1 - \xi \bmod k$
for $k \ge 2$ and $v > 2(t + \xi + 1)$. -/
theorem pellTriReflectXi_mod {k u v t ξ : ℕ} (hk : 1 < k) (hu : 0 < u) (hv : 2 * (t + ξ + 1) < v)
    (hpell : (u : ℤ) ^ 2 - (k : ℤ) * (v : ℤ) ^ 2 = 1) (hsol : k * triangular t = triangular ξ) :
    pellTriReflectXi k u v t ξ % k = k - 1 - ξ % k := by
  have hk_pos : 0 < k := by omega
  have hcoe := coe_pellTriReflectXi hk hu hv hpell hsol
  have hcomp := Int.pellTriReflectXi_add_add_one (k : ℤ) u v t ξ
  set M : ℤ := (v : ℤ) * ((u : ℤ) * (2 * (t : ℤ) + 1) - (v : ℤ) * (2 * (ξ : ℤ) + 1))
  have hdiv : (ξ : ℤ) = (k : ℤ) * ((ξ / k : ℕ) : ℤ) + ((ξ % k : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod ξ k).symm
  have hmod_lt : ξ % k < k := Nat.mod_lt ξ hk_pos
  have hrem_coe : ((k - 1 - ξ % k : ℕ) : ℤ) = (k : ℤ) - 1 - ((ξ % k : ℕ) : ℤ) := by omega
  have hdecomp : (pellTriReflectXi k u v t ξ : ℤ) =
      ((k - 1 - ξ % k : ℕ) : ℤ) + (k : ℤ) * (M - ((ξ / k : ℕ) : ℤ) - 1) := by
    rw [hcoe]; linear_combination hcomp - hdiv - hrem_coe
  have heq_mod : ((pellTriReflectXi k u v t ξ % k : ℕ) : ℤ) = ((k - 1 - ξ % k : ℕ) : ℤ) := by
    rw [Int.natCast_emod, hdecomp, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
  exact Nat.cast_inj.mp heq_mod

/-- Integer cast of `PaperLib.Nat.pellTriReflectT` at $(0, 0)$ for $k \ge 2$ and $v \ge 1$. -/
theorem coe_pellTriReflectT_zero {k u v : ℕ} (hk : 1 < k) (hv : 0 < v)
    (hpell : (u : ℤ) ^ 2 - (k : ℤ) * (v : ℤ) ^ 2 = 1) :
    (pellTriReflectT k u v 0 0 : ℤ) = Int.pellTriReflectT k u v 0 0 :=
  Int.toNat_of_nonneg (Int.pellTriReflectT_zero_pos (by omega) (by omega) hpell).le

/-- Integer cast of `PaperLib.Nat.pellTriReflectXi` at $(0, 0)$ for $k \ge 2$, $u \ge 1$,
$v \ge 1$. -/
theorem coe_pellTriReflectXi_zero {k u v : ℕ} (hk : 1 < k) (hu : 0 < u) (hv : 0 < v)
    (hpell : (u : ℤ) ^ 2 - (k : ℤ) * (v : ℤ) ^ 2 = 1) :
    (pellTriReflectXi k u v 0 0 : ℤ) = Int.pellTriReflectXi k u v 0 0 :=
  Int.toNat_of_nonneg (Int.pellTriReflectXi_zero_pos (by omega) (by omega) (by omega) hpell).le

/-- Positivity of `PaperLib.Nat.pellTriReflectT` at $(0, 0)$ for $k \ge 2$ and $v \ge 1$. -/
theorem pellTriReflectT_zero_pos {k u v : ℕ} (hk : 1 < k) (hv : 0 < v)
    (hpell : (u : ℤ) ^ 2 - (k : ℤ) * (v : ℤ) ^ 2 = 1) : 0 < pellTriReflectT k u v 0 0 := by
  rw [pellTriReflectT_def, Int.lt_toNat]
  exact Int.pellTriReflectT_zero_pos (by omega) (by omega) hpell

/-- Positivity of `PaperLib.Nat.pellTriReflectXi` at $(0, 0)$ for $k \ge 2$, $u \ge 1$,
$v \ge 1$. -/
theorem pellTriReflectXi_zero_pos {k u v : ℕ} (hk : 1 < k) (hu : 0 < u) (hv : 0 < v)
    (hpell : (u : ℤ) ^ 2 - (k : ℤ) * (v : ℤ) ^ 2 = 1) : 0 < pellTriReflectXi k u v 0 0 := by
  rw [pellTriReflectXi_def, Int.lt_toNat]
  exact Int.pellTriReflectXi_zero_pos (by omega) (by omega) (by omega) hpell

/-- Preservation of $k \, T(t) = T(\xi)$ at $(0, 0)$ for any positive Pell solution $(u, v)$. -/
theorem mul_triangular_pellTriReflect_zero {k u v : ℕ} (hk : 1 < k) (hu : 0 < u) (hv : 0 < v)
    (hpell : (u : ℤ) ^ 2 - (k : ℤ) * (v : ℤ) ^ 2 = 1) :
    k * triangular (pellTriReflectT k u v 0 0) = triangular (pellTriReflectXi k u v 0 0) := by
  rw [mul_triangular_eq_triangular_iff, coe_pellTriReflectXi_zero hk hu hv hpell,
    coe_pellTriReflectT_zero hk hv hpell]
  exact Int.sq_sub_mul_sq_pellTriReflect hpell (by ring)

/-- Residue $\mathrm{pellTriReflectXi}(k, u, v, 0, 0) \bmod k = k - 1$ for $k \ge 2$ and
$u, v \ge 1$. -/
theorem pellTriReflectXi_zero_mod {k u v : ℕ} (hk : 1 < k) (hu : 0 < u) (hv : 0 < v)
    (hpell : (u : ℤ) ^ 2 - (k : ℤ) * (v : ℤ) ^ 2 = 1) :
    pellTriReflectXi k u v 0 0 % k = k - 1 := by
  have hcoe := coe_pellTriReflectXi_zero hk hu hv hpell
  have hcomp := Int.pellTriReflectXi_add_add_one (k : ℤ) u v 0 0
  have hrem : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have hdecomp : (pellTriReflectXi k u v 0 0 : ℤ) =
      ((k - 1 : ℕ) : ℤ) + (k : ℤ) * ((v : ℤ) * ((u : ℤ) - (v : ℤ)) - 1) := by
    rw [hcoe]; linear_combination hcomp - hrem
  have heq_mod : ((pellTriReflectXi k u v 0 0 % k : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) := by
    rw [Int.natCast_emod, hdecomp, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
  exact Nat.cast_inj.mp heq_mod

end Nat

end ReflectedPellStep

section ExistenceAndInfinitude

namespace Nat

/-- For every nonsquare integer $k > 1$ and bound $B \in \mathbb{N}$, there exists a positive Pell
solution $(u, v) \in \mathbb{N}^2$ to $u^2 - k v^2 = 1$ with $v > B$. -/
theorem exists_pos_pell_with_large_y (k B : ℕ) (hk : 1 < k) (hnsq : ¬IsSquare k) :
    ∃ u v : ℕ, 0 < u ∧ B < v ∧ (u : ℤ) ^ 2 - (k : ℤ) * (v : ℤ) ^ 2 = 1 := by
  have hk_pos : (0 : ℤ) < k := by omega
  have hk_nsq : ¬IsSquare (k : ℤ) := by
    rintro ⟨m, hm⟩
    refine hnsq ⟨m.natAbs, (@Nat.cast_inj ℤ _ _ _ _).mp ?_⟩
    rw [Nat.cast_mul, ← sq, Int.natCast_natAbs, sq_abs, sq]; exact hm
  obtain ⟨a, ha⟩ := Pell.IsFundamental.exists_of_not_isSquare hk_pos hk_nsq
  have hmono : ∀ n : ℕ, (n : ℤ) ≤ (a ^ (n : ℤ)).y := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hlt : (a ^ (n : ℤ)).y < (a ^ ((n + 1 : ℕ) : ℤ)).y := ha.y_strictMono (by omega)
      omega
  let b : Pell.Solution₁ (k : ℤ) := a ^ ((B + 1 : ℕ) : ℤ)
  have hbx : 0 < b.x := Pell.Solution₁.x_zpow_pos ha.x_pos ((B + 1 : ℕ) : ℤ)
  have hby_ge : (B : ℤ) + 1 ≤ b.y := by dsimp [b]; exact_mod_cast hmono (B + 1)
  have hby : 0 < b.y := by omega
  refine ⟨b.x.toNat, b.y.toNat, by omega, by omega, ?_⟩
  rw [Int.toNat_of_nonneg hbx.le, Int.toNat_of_nonneg hby.le]; exact b.prop

/-- For every nonsquare $k > 1$, there exist positive integers $t, \xi > 0$ such that
$k \, T(t) = T(\xi)$ and $\xi \equiv 0 \pmod{k}$. -/
theorem exists_pos_mul_triangular_eq_mod_zero {k : ℕ} (hk : 1 < k) (hnsq : ¬IsSquare k) :
    ∃ t ξ : ℕ, 0 < t ∧ 0 < ξ ∧ k * triangular t = triangular ξ ∧ ξ % k = 0 := by
  obtain ⟨u, v, hu, hv, hpell⟩ := exists_pos_pell_with_large_y k 0 hk hnsq
  have hk_pos : 0 < k := by omega
  refine ⟨pellTriStepT k u v 0 0, pellTriStepXi k u v 0 0,
    pellTriStepT_pos hu hv 0 0, pellTriStepXi_pos hk_pos hv 0 0,
    mul_triangular_pellTriStep hpell (by simp), ?_⟩
  rw [pellTriStepXi_mod, Nat.zero_mod]

/-- For every nonsquare $k > 1$ and any solution $(t, \xi) \in \mathbb{N}^2$ to
$k \, T(t) = T(\xi)$, there exists a positive solution $(t', \xi')$ with
$\xi' \bmod k = k - 1 - \xi \bmod k$. -/
theorem exists_pos_mul_triangular_eq_complement {k t ξ : ℕ} (hk : 1 < k) (hnsq : ¬IsSquare k)
    (hsol : k * triangular t = triangular ξ) :
    ∃ t' ξ' : ℕ, 0 < t' ∧ 0 < ξ' ∧ k * triangular t' = triangular ξ' ∧
      ξ' % k = k - 1 - ξ % k := by
  obtain ⟨u, v, hu, hv, hpell⟩ := exists_pos_pell_with_large_y k (2 * (t + ξ + 1)) hk hnsq
  exact ⟨pellTriReflectT k u v t ξ, pellTriReflectXi k u v t ξ,
    pellTriReflectT_pos hk hv hpell hsol, pellTriReflectXi_pos hk hu hv hpell hsol,
    mul_triangular_pellTriReflect hk hu hv hpell hsol, pellTriReflectXi_mod hk hu hv hpell hsol⟩

/-- For every nonsquare $k > 1$, there exist positive integers $t, \xi > 0$ such that
$k \, T(t) = T(\xi)$ and $\xi \equiv k - 1 \pmod{k}$. -/
theorem exists_pos_mul_triangular_eq_mod_sub_one {k : ℕ} (hk : 1 < k) (hnsq : ¬IsSquare k) :
    ∃ t ξ : ℕ, 0 < t ∧ 0 < ξ ∧ k * triangular t = triangular ξ ∧ ξ % k = k - 1 := by
  obtain ⟨u, v, hu, hv, hpell⟩ := exists_pos_pell_with_large_y k 0 hk hnsq
  exact ⟨pellTriReflectT k u v 0 0, pellTriReflectXi k u v 0 0,
    pellTriReflectT_zero_pos hk hv hpell, pellTriReflectXi_zero_pos hk hu hv hpell,
    mul_triangular_pellTriReflect_zero hk hu hv hpell, pellTriReflectXi_zero_mod hk hu hv hpell⟩

/-- For every nonsquare $k > 1$, there are infinitely many positive pairs
$(t, \xi) \in \mathbb{N}^2$ satisfying $k \, T(t) = T(\xi)$. -/
theorem infinite_setOf_mul_triangular_eq {k : ℕ} (hk : 1 < k) (hnsq : ¬IsSquare k) :
    {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ k * triangular p.1 = triangular p.2}.Infinite := by
  obtain ⟨u, v, hu, hv, hpell⟩ := exists_pos_pell_with_large_y k 0 hk hnsq
  have hk_pos : 0 < k := by omega
  let step : ℕ × ℕ → ℕ × ℕ := fun p ↦ (pellTriStepT k u v p.1 p.2, pellTriStepXi k u v p.1 p.2)
  let seq : ℕ → ℕ × ℕ := Nat.rec (step (0, 0)) fun _ p ↦ step p
  have hmem : ∀ n : ℕ,
      seq n ∈ {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ k * triangular p.1 = triangular p.2} := by
    intro n; induction n with
    | zero => exact ⟨pellTriStepT_pos hu hv 0 0, pellTriStepXi_pos hk_pos hv 0 0,
        mul_triangular_pellTriStep hpell (by simp)⟩
    | succ n ih => exact ⟨pellTriStepT_pos hu hv _ _, pellTriStepXi_pos hk_pos hv _ _,
        mul_triangular_pellTriStep hpell ih.2.2⟩
  have hmono : StrictMono fun n ↦ (seq n).1 :=
    strictMono_nat_of_lt_succ fun n ↦ lt_pellTriStepT hu hv (seq n).1 (seq n).2
  exact Set.infinite_of_injective_forall_mem
    (fun m n h ↦ hmono.injective (congrArg Prod.fst h)) hmem

/-- For every square integer $k > 1$, only finitely many pairs $(t, \xi) \in \mathbb{N}^2$ satisfy
$k \, T(t) = T(\xi)$. -/
theorem finite_setOf_mul_triangular_eq_of_isSquare {k : ℕ} (hk : 1 < k) (hsq : IsSquare k) :
    {p : ℕ × ℕ | k * triangular p.1 = triangular p.2}.Finite := by
  rcases hsq with ⟨m, rfl⟩
  have hm : 1 < m := by nlinarith only [hk]
  refine ((Finset.Iic (m * m) ×ˢ Finset.Iic (m * m)).finite_toSet).subset ?_
  rintro ⟨t, ξ⟩ (hsol : (m * m) * triangular t = triangular ξ)
  have hsol_z := (mul_triangular_eq_triangular_iff (m * m) t ξ).mp hsol
  set a : ℤ := 2 * (ξ : ℤ) + 1
  set b : ℤ := (m : ℤ) * (2 * (t : ℤ) + 1)
  have hprod : (b - a) * (b + a) = (m : ℤ) ^ 2 - 1 := by
    push_cast at hsol_z ⊢; linear_combination -hsol_z
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := mul_pos (by omega) (by omega)
  have hsub_pos : 0 < b - a := by nlinarith only [hprod, ha_pos, hb_pos, hm]
  have ha_lt : 2 * (ξ : ℤ) + 1 < ((m * m : ℕ) : ℤ) := by
    push_cast; nlinarith only [hprod, ha_pos, hsub_pos]
  have hxi_le : ξ ≤ m * m := by omega
  have ht_le : t ≤ m * m := by
    by_contra! hgt
    have htri_lt : triangular (m * m) < triangular t := triangular_strictMono hgt
    have htri_xi : triangular ξ ≤ triangular (m * m) := triangular_strictMono.monotone hxi_le
    nlinarith only [htri_lt, htri_xi, hk, hsol]
  exact Finset.mem_coe.mpr (Finset.mem_product.mpr
    ⟨Finset.mem_Iic.mpr ht_le, Finset.mem_Iic.mpr hxi_le⟩)

/-- For every integer $k > 1$, there are infinitely many positive pairs
$(t, \xi) \in \mathbb{N}^2$ with $k \, T(t) = T(\xi)$ if and only if $k$ is not a square. -/
theorem infinite_setOf_mul_triangular_eq_iff {k : ℕ} (hk : 1 < k) :
    {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ k * triangular p.1 = triangular p.2}.Infinite ↔
      ¬IsSquare k := by
  refine ⟨fun hinf hsq ↦ ?_, infinite_setOf_mul_triangular_eq hk⟩
  have hsub : {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ k * triangular p.1 = triangular p.2} ⊆
      {p : ℕ × ℕ | k * triangular p.1 = triangular p.2} := fun _ h ↦ h.2.2
  exact (finite_setOf_mul_triangular_eq_of_isSquare hk hsq).not_infinite (hinf.mono hsub)

end Nat

end ExistenceAndInfinitude

section RecurrenceIdentities

namespace Int

private lemma two_mul_self_mul_succ_ediv_two (x : ℤ) :
    2 * (x * (x + 1) / 2) = x * (x + 1) := by
  refine Int.mul_ediv_cancel' ?_
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

/-- Linear odd-shift step: if $t_2 = 2(\kappa + 1)t_1 - t_0 + \kappa$, then
$2t_2 + 1 = 2(\kappa + 1)(2t_1 + 1) - (2t_0 + 1)$. -/
theorem triangular_recurrence_step {t₀ t₁ t₂ κ : ℤ} (ht : t₂ = 2 * (κ + 1) * t₁ - t₀ + κ) :
    2 * t₂ + 1 = 2 * (κ + 1) * (2 * t₁ + 1) - (2 * t₀ + 1) := by linear_combination 2 * ht

/-- Single-step invariance of
$(2t_1 + 1)^2 - 2(\kappa + 1)(2t_1 + 1)(2t_0 + 1) + (2t_0 + 1)^2$ under
$t_2 = 2(\kappa + 1)t_1 - t_0 + \kappa$. -/
theorem triangular_recurrence_quadratic_invariant_step {t₀ t₁ t₂ κ : ℤ}
    (ht : t₂ = 2 * (κ + 1) * t₁ - t₀ + κ) :
    (2 * t₂ + 1) ^ 2 - 2 * (κ + 1) * (2 * t₂ + 1) * (2 * t₁ + 1) + (2 * t₁ + 1) ^ 2 =
      (2 * t₁ + 1) ^ 2 - 2 * (κ + 1) * (2 * t₁ + 1) * (2 * t₀ + 1) + (2 * t₀ + 1) ^ 2 := by
  have hlin := triangular_recurrence_step ht
  linear_combination (2 * t₂ + 1 - (2 * t₀ + 1)) * hlin

/-- Base-step evaluation of the quadratic invariant at $t_0 = 0$, $\kappa = t_1 + t_0$, and
$\gamma = t_0 t_1$. -/
theorem triangular_recurrence_quadratic_invariant_base (t₁ : ℤ) :
    (2 * t₁ + 1) ^ 2 - 2 * (t₁ + 0 + 1) * (2 * t₁ + 1) * (2 * (0 : ℤ) + 1) +
      (2 * (0 : ℤ) + 1) ^ 2 = -2 * (t₁ + 0) - 4 * ((0 : ℤ) * t₁) := by ring

/-- Inductive propagation of the quadratic invariant along arithmetic progressions $m + q r$. -/
theorem triangular_recurrence_quadratic_invariant_add_mul {t : ℕ → ℤ} {κ : ℤ}
    (r : ℕ) (hstep : ∀ m, t (m + 2 * r) = 2 * (κ + 1) * t (m + r) - t m + κ) (m q : ℕ) :
    (2 * t (m + (q + 1) * r) + 1) ^ 2 -
      2 * (κ + 1) * (2 * t (m + (q + 1) * r) + 1) * (2 * t (m + q * r) + 1) +
      (2 * t (m + q * r) + 1) ^ 2 =
    (2 * t (m + r) + 1) ^ 2 -
      2 * (κ + 1) * (2 * t (m + r) + 1) * (2 * t m + 1) + (2 * t m + 1) ^ 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : m + (q + 1 + 1) * r = (m + q * r) + 2 * r := by ring
    have h2 : m + (q + 1) * r = (m + q * r) + r := by ring
    rw [h1, h2, triangular_recurrence_quadratic_invariant_step (hstep (m + q * r)), ← h2, ih]

/-- Inductive propagation of the quadratic invariant along multiples $(q + 1)r, q r$ from
$(r, 0)$. -/
theorem triangular_recurrence_quadratic_invariant_mul {t : ℕ → ℤ} {κ γ : ℤ}
    (r : ℕ) (hstep : ∀ m, t (m + 2 * r) = 2 * (κ + 1) * t (m + r) - t m + κ)
    (hbase : (2 * t r + 1) ^ 2 - 2 * (κ + 1) * (2 * t r + 1) * (2 * t 0 + 1) +
      (2 * t 0 + 1) ^ 2 = -2 * κ - 4 * γ) (q : ℕ) :
    (2 * t ((q + 1) * r) + 1) ^ 2 -
      2 * (κ + 1) * (2 * t ((q + 1) * r) + 1) * (2 * t (q * r) + 1) +
      (2 * t (q * r) + 1) ^ 2 = -2 * κ - 4 * γ := by
  simpa [hbase] using triangular_recurrence_quadratic_invariant_add_mul r hstep 0 q

/-- Inductive propagation of the quadratic invariant for stride $r = 1$ across all $(n + 1, n)$. -/
theorem triangular_recurrence_quadratic_invariant_succ {t : ℕ → ℤ} {κ γ : ℤ}
    (hstep : ∀ m, t (m + 2) = 2 * (κ + 1) * t (m + 1) - t m + κ)
    (hbase : (2 * t 1 + 1) ^ 2 - 2 * (κ + 1) * (2 * t 1 + 1) * (2 * t 0 + 1) +
      (2 * t 0 + 1) ^ 2 = -2 * κ - 4 * γ) (n : ℕ) :
    (2 * t (n + 1) + 1) ^ 2 - 2 * (κ + 1) * (2 * t (n + 1) + 1) * (2 * t n + 1) +
      (2 * t n + 1) ^ 2 = -2 * κ - 4 * γ := by
  simpa [add_comm] using
    triangular_recurrence_quadratic_invariant_mul 1 (by simpa using hstep) hbase n

/-- Inductive propagation of the quadratic invariant to all steps $(t_{n+r}, t_n)$ for $r > 0$. -/
theorem triangular_recurrence_quadratic_invariant {t : ℕ → ℤ} {κ γ : ℤ} {r : ℕ} (hr : 0 < r)
    (hstep : ∀ m, t (m + 2 * r) = 2 * (κ + 1) * t (m + r) - t m + κ)
    (hbase : ∀ m < r, (2 * t (m + r) + 1) ^ 2 -
      2 * (κ + 1) * (2 * t (m + r) + 1) * (2 * t m + 1) +
      (2 * t m + 1) ^ 2 = -2 * κ - 4 * γ) (n : ℕ) :
    (2 * t (n + r) + 1) ^ 2 -
      2 * (κ + 1) * (2 * t (n + r) + 1) * (2 * t n + 1) +
      (2 * t n + 1) ^ 2 = -2 * κ - 4 * γ := by
  set q := n / r; set rem := n % r
  have hdiv : n = rem + q * r := by rw [add_comm, mul_comm]; exact (Nat.div_add_mod n r).symm
  have hdiv_r : n + r = rem + (q + 1) * r := by rw [hdiv]; ring
  rw [hdiv_r, hdiv, triangular_recurrence_quadratic_invariant_add_mul r hstep rem q]
  exact hbase rem (Nat.mod_lt n hr)

/-- Second-order triangular recurrence over $\mathbb{Z}$ for $x \mapsto x(x + 1)/2$. -/
theorem triangular_recurrence_div_two {t₀ t₁ t₂ κ γ : ℤ}
    (hstep : t₂ = 2 * (κ + 1) * t₁ - t₀ + κ)
    (hinv : (2 * t₁ + 1) ^ 2 - 2 * (κ + 1) * (2 * t₁ + 1) * (2 * t₀ + 1) +
      (2 * t₀ + 1) ^ 2 = -2 * κ - 4 * γ) :
    t₂ * (t₂ + 1) / 2 =
      (4 * (κ + 1) ^ 2 - 2) * (t₁ * (t₁ + 1) / 2) - t₀ * (t₀ + 1) / 2 +
        (κ * (κ + 1) / 2 - γ) := by
  have hlin := triangular_recurrence_step hstep
  have ht2 := two_mul_self_mul_succ_ediv_two t₂
  have ht1 := two_mul_self_mul_succ_ediv_two t₁
  have ht0 := two_mul_self_mul_succ_ediv_two t₀
  have hk := two_mul_self_mul_succ_ediv_two κ
  have h8 : 8 * (t₂ * (t₂ + 1) / 2) = 8 * ((4 * (κ + 1) ^ 2 - 2) * (t₁ * (t₁ + 1) / 2) -
      t₀ * (t₀ + 1) / 2 + (κ * (κ + 1) / 2 - γ)) := by
    linear_combination 4 * ht2 - 4 * (4 * (κ + 1) ^ 2 - 2) * ht1 + 4 * ht0 - 4 * hk +
      ((2 * t₂ + 1) + (2 * (κ + 1) * (2 * t₁ + 1) - (2 * t₀ + 1))) * hlin + 2 * hinv
  omega

/-- Sequence-indexed second-order recurrence for $t_m(t_m + 1)/2$ along stride $r > 0$. -/
theorem triangular_recurrence_seq_div_two {t : ℕ → ℤ} {κ γ : ℤ} {r : ℕ} (hr : 0 < r)
    (hstep : ∀ m, t (m + 2 * r) = 2 * (κ + 1) * t (m + r) - t m + κ)
    (hbase : ∀ m < r, (2 * t (m + r) + 1) ^ 2 -
      2 * (κ + 1) * (2 * t (m + r) + 1) * (2 * t m + 1) +
      (2 * t m + 1) ^ 2 = -2 * κ - 4 * γ) (n : ℕ) :
    t (n + 2 * r) * (t (n + 2 * r) + 1) / 2 =
      (4 * (κ + 1) ^ 2 - 2) * (t (n + r) * (t (n + r) + 1) / 2) -
        t n * (t n + 1) / 2 + (κ * (κ + 1) / 2 - γ) := by
  have h2r : n + 2 * r = (n + r) + r := by omega
  rw [h2r]; exact triangular_recurrence_div_two (by simpa [h2r] using hstep n)
    (triangular_recurrence_quadratic_invariant hr hstep hbase n)

/-- Associated second-order recurrence for $\xi_m(\xi_m + 1)/2$ when
$k \cdot t_m(t_m + 1)/2 = \xi_m(\xi_m + 1)/2$. -/
theorem triangular_recurrence_xi_div_two {k t₀ t₁ t₂ ξ₀ ξ₁ ξ₂ κ γ : ℤ}
    (h₀ : k * (t₀ * (t₀ + 1) / 2) = ξ₀ * (ξ₀ + 1) / 2)
    (h₁ : k * (t₁ * (t₁ + 1) / 2) = ξ₁ * (ξ₁ + 1) / 2)
    (h₂ : k * (t₂ * (t₂ + 1) / 2) = ξ₂ * (ξ₂ + 1) / 2)
    (htrec : t₂ * (t₂ + 1) / 2 =
      (4 * (κ + 1) ^ 2 - 2) * (t₁ * (t₁ + 1) / 2) - t₀ * (t₀ + 1) / 2 +
        (κ * (κ + 1) / 2 - γ)) :
    ξ₂ * (ξ₂ + 1) / 2 =
      (4 * (κ + 1) ^ 2 - 2) * (ξ₁ * (ξ₁ + 1) / 2) - ξ₀ * (ξ₀ + 1) / 2 +
        k * (κ * (κ + 1) / 2 - γ) := by
  linear_combination -h₂ + (4 * (κ + 1) ^ 2 - 2) * h₁ - h₀ + k * htrec

/-- Sequence-indexed second-order recurrence for $\xi_m(\xi_m + 1)/2$ along stride $r > 0$. -/
theorem triangular_recurrence_seq_xi_div_two {t ξ : ℕ → ℤ} {k κ γ : ℤ} {r : ℕ} (hr : 0 < r)
    (hsol : ∀ m, k * (t m * (t m + 1) / 2) = ξ m * (ξ m + 1) / 2)
    (hstep : ∀ m, t (m + 2 * r) = 2 * (κ + 1) * t (m + r) - t m + κ)
    (hbase : ∀ m < r, (2 * t (m + r) + 1) ^ 2 -
      2 * (κ + 1) * (2 * t (m + r) + 1) * (2 * t m + 1) +
      (2 * t m + 1) ^ 2 = -2 * κ - 4 * γ) (n : ℕ) :
    ξ (n + 2 * r) * (ξ (n + 2 * r) + 1) / 2 =
      (4 * (κ + 1) ^ 2 - 2) * (ξ (n + r) * (ξ (n + r) + 1) / 2) -
        ξ n * (ξ n + 1) / 2 + k * (κ * (κ + 1) / 2 - γ) :=
  triangular_recurrence_xi_div_two (hsol n) (hsol (n + r)) (hsol (n + 2 * r))
    (triangular_recurrence_seq_div_two hr hstep hbase n)

/-- Algebraic double-stride difference identity: when $t_0 = 0$ and $\kappa = t_r + t_{r-1}$,
we have $t_{2r} - t_{r-1} = (2\kappa + 3) t_r$. -/
theorem triangular_recurrence_double_stride_sub {t₀ t₁ t₂ s κ : ℤ}
    (ht2 : t₂ = 2 * (κ + 1) * t₁ - t₀ + κ) (ht0 : t₀ = 0) (hκ : κ = t₁ + s) :
    t₂ - s = (2 * κ + 3) * t₁ := by linear_combination ht2 - ht0 + hκ

/-- Algebraic sequence-indexed double-stride difference identity for stride $r \ge 1$. -/
theorem triangular_recurrence_seq_double_stride_sub {t : ℕ → ℤ} {κ : ℤ} {r : ℕ}
    (hr : 1 ≤ r) (hstep : t (2 * r) = 2 * (κ + 1) * t r - t 0 + κ) (ht0 : t 0 = 0)
    (hκ : κ = t r + t (r - 1)) :
    t (2 * r) - t (r - 1) = (2 * κ + 3) * t r := by
  have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
  have hκ' : κ = t (r - 1 + 1) + t (r - 1) := by simpa [hr1] using hκ
  have hstep' : t (2 * (r - 1 + 1)) = 2 * (κ + 1) * t (r - 1 + 1) - t 0 + κ := by
    simpa [hr1] using hstep
  simpa [hr1] using triangular_recurrence_double_stride_sub hstep' ht0 hκ'

end Int

namespace Nat

/-- Natural-number version of the second-order triangular recurrence for
`PaperLib.Nat.triangular`. -/
theorem triangular_recurrence {t₀ t₁ t₂ κ : ℕ} {γ : ℤ}
    (hstep : (t₂ : ℤ) = 2 * ((κ : ℤ) + 1) * (t₁ : ℤ) - (t₀ : ℤ) + (κ : ℤ))
    (hinv : (2 * (t₁ : ℤ) + 1) ^ 2 -
      2 * ((κ : ℤ) + 1) * (2 * (t₁ : ℤ) + 1) * (2 * (t₀ : ℤ) + 1) +
      (2 * (t₀ : ℤ) + 1) ^ 2 = -2 * (κ : ℤ) - 4 * γ) :
    (triangular t₂ : ℤ) =
      (4 * ((κ : ℤ) + 1) ^ 2 - 2) * (triangular t₁ : ℤ) -
        (triangular t₀ : ℤ) + ((triangular κ : ℤ) - γ) := by
  rw [coe_triangular t₂, coe_triangular t₁, coe_triangular t₀, coe_triangular κ]
  exact Int.triangular_recurrence_div_two hstep hinv

/-- Natural-number version of the associated second-order recurrence for $\xi$-triangular
numbers when $k \, T(t_m) = T(\xi_m)$. -/
theorem triangular_recurrence_xi {k t₀ t₁ t₂ ξ₀ ξ₁ ξ₂ κ : ℕ} {γ : ℤ}
    (h₀ : k * triangular t₀ = triangular ξ₀) (h₁ : k * triangular t₁ = triangular ξ₁)
    (h₂ : k * triangular t₂ = triangular ξ₂)
    (htrec : (triangular t₂ : ℤ) =
      (4 * ((κ : ℤ) + 1) ^ 2 - 2) * (triangular t₁ : ℤ) -
        (triangular t₀ : ℤ) + ((triangular κ : ℤ) - γ)) :
    (triangular ξ₂ : ℤ) =
      (4 * ((κ : ℤ) + 1) ^ 2 - 2) * (triangular ξ₁ : ℤ) -
        (triangular ξ₀ : ℤ) + (k : ℤ) * ((triangular κ : ℤ) - γ) := by
  have h₀' : (k : ℤ) * (triangular t₀ : ℤ) = (triangular ξ₀ : ℤ) := by exact_mod_cast h₀
  have h₁' : (k : ℤ) * (triangular t₁ : ℤ) = (triangular ξ₁ : ℤ) := by exact_mod_cast h₁
  have h₂' : (k : ℤ) * (triangular t₂ : ℤ) = (triangular ξ₂ : ℤ) := by exact_mod_cast h₂
  linear_combination -h₂' + (4 * ((κ : ℤ) + 1) ^ 2 - 2) * h₁' - h₀' + (k : ℤ) * htrec

/-- Equivalence between $u^2 + k v^2 - 1$ and $2 k v^2$ when $u^2 - k v^2 = 1$. -/
theorem pellTriKappa_eq {k u v : ℕ} (hpell : (u : ℤ) ^ 2 - (k : ℤ) * (v : ℤ) ^ 2 = 1) :
    (u : ℤ) ^ 2 + (k : ℤ) * (v : ℤ) ^ 2 - 1 = ((2 * k * v ^ 2 : ℕ) : ℤ) := by
  push_cast; linear_combination hpell

/-- Natural-number addition form of the two-step recurrence for `PaperLib.Nat.pellTriStepT`. -/
theorem pellTriStepT_two_step_add {k u v : ℕ}
    (hpell : (u : ℤ) ^ 2 - (k : ℤ) * (v : ℤ) ^ 2 = 1) (t₀ ξ₀ : ℕ) :
    let t₁ := pellTriStepT k u v t₀ ξ₀
    let ξ₁ := pellTriStepXi k u v t₀ ξ₀
    let t₂ := pellTriStepT k u v t₁ ξ₁
    t₂ + t₀ = 2 * (2 * k * v ^ 2 + 1) * t₁ + 2 * k * v ^ 2 := by
  dsimp only; zify; rw [pellTriStepT_def, pellTriStepT_def, pellTriStepXi_def]; push_cast
  linear_combination 2 * (k : ℤ) * (v : ℤ) ^ 2 * (2 * (t₀ : ℤ) + 1) * hpell

/-- Natural-number addition form of the two-step recurrence for `PaperLib.Nat.pellTriStepXi`. -/
theorem pellTriStepXi_two_step_add {k u v : ℕ}
    (hpell : (u : ℤ) ^ 2 - (k : ℤ) * (v : ℤ) ^ 2 = 1) (t₀ ξ₀ : ℕ) :
    let t₁ := pellTriStepT k u v t₀ ξ₀
    let ξ₁ := pellTriStepXi k u v t₀ ξ₀
    let ξ₂ := pellTriStepXi k u v t₁ ξ₁
    ξ₂ + ξ₀ = 2 * (2 * k * v ^ 2 + 1) * ξ₁ + 2 * k * v ^ 2 := by
  dsimp only; zify; rw [pellTriStepXi_def, pellTriStepXi_def, pellTriStepT_def]; push_cast
  linear_combination 2 * (k : ℤ) * (v : ℤ) ^ 2 * (2 * (ξ₀ : ℤ) + 1) * hpell

/-- Two-step linear recurrence $t_2 = 2(\kappa + 1)t_1 - t_0 + \kappa$ for
`PaperLib.Nat.pellTriStepT` with $\kappa = u^2 + k v^2 - 1 = 2 k v^2$. -/
theorem pellTriStepT_two_step {k u v : ℕ}
    (hpell : (u : ℤ) ^ 2 - (k : ℤ) * (v : ℤ) ^ 2 = 1) (t₀ ξ₀ : ℕ) :
    let t₁ := pellTriStepT k u v t₀ ξ₀
    let ξ₁ := pellTriStepXi k u v t₀ ξ₀
    let t₂ := pellTriStepT k u v t₁ ξ₁
    let κ : ℤ := (u : ℤ) ^ 2 + (k : ℤ) * (v : ℤ) ^ 2 - 1
    (t₂ : ℤ) = 2 * (κ + 1) * (t₁ : ℤ) - (t₀ : ℤ) + κ := by
  dsimp only
  have hadd : (pellTriStepT k u v (pellTriStepT k u v t₀ ξ₀) (pellTriStepXi k u v t₀ ξ₀) : ℤ) +
      (t₀ : ℤ) = 2 * (((2 * k * v ^ 2 : ℕ) : ℤ) + 1) * (pellTriStepT k u v t₀ ξ₀ : ℤ) +
      ((2 * k * v ^ 2 : ℕ) : ℤ) := by exact_mod_cast pellTriStepT_two_step_add hpell t₀ ξ₀
  rw [pellTriKappa_eq hpell]; omega

/-- Two-step linear recurrence $\xi_2 = 2(\kappa + 1)\xi_1 - \xi_0 + \kappa$ for
`PaperLib.Nat.pellTriStepXi` with $\kappa = u^2 + k v^2 - 1 = 2 k v^2$. -/
theorem pellTriStepXi_two_step {k u v : ℕ}
    (hpell : (u : ℤ) ^ 2 - (k : ℤ) * (v : ℤ) ^ 2 = 1) (t₀ ξ₀ : ℕ) :
    let t₁ := pellTriStepT k u v t₀ ξ₀
    let ξ₁ := pellTriStepXi k u v t₀ ξ₀
    let ξ₂ := pellTriStepXi k u v t₁ ξ₁
    let κ : ℤ := (u : ℤ) ^ 2 + (k : ℤ) * (v : ℤ) ^ 2 - 1
    (ξ₂ : ℤ) = 2 * (κ + 1) * (ξ₁ : ℤ) - (ξ₀ : ℤ) + κ := by
  dsimp only
  have hadd : (pellTriStepXi k u v (pellTriStepT k u v t₀ ξ₀) (pellTriStepXi k u v t₀ ξ₀) : ℤ) +
      (ξ₀ : ℤ) = 2 * (((2 * k * v ^ 2 : ℕ) : ℤ) + 1) * (pellTriStepXi k u v t₀ ξ₀ : ℤ) +
      ((2 * k * v ^ 2 : ℕ) : ℤ) := by exact_mod_cast pellTriStepXi_two_step_add hpell t₀ ξ₀
  rw [pellTriKappa_eq hpell]; omega

/-- Sequence obtained by iterating `(pellTriStepT, pellTriStepXi)` from `(t₀, ξ₀)`. -/
@[expose] def pellTriSeq (k u v t₀ ξ₀ : ℕ) : ℕ → ℕ × ℕ
  | 0 => (t₀, ξ₀)
  | m + 1 =>
    let p := pellTriSeq k u v t₀ ξ₀ m
    (pellTriStepT k u v p.1 p.2, pellTriStepXi k u v p.1 p.2)

/-- Defining equations for `PaperLib.Nat.pellTriSeq`. -/
theorem pellTriSeq_def (k u v t₀ ξ₀ : ℕ) :
    pellTriSeq k u v t₀ ξ₀ =
      Nat.rec (t₀, ξ₀) fun _ p ↦ (pellTriStepT k u v p.1 p.2, pellTriStepXi k u v p.1 p.2) := by
  funext m; induction m with | zero => rfl | succ m ih => simp [pellTriSeq, ih]

/-- Initial value `PaperLib.Nat.pellTriSeq k u v t₀ ξ₀ 0 = (t₀, ξ₀)`. -/
@[simp, grind =]
theorem pellTriSeq_zero (k u v t₀ ξ₀ : ℕ) : pellTriSeq k u v t₀ ξ₀ 0 = (t₀, ξ₀) := rfl

/-- Step equation for `PaperLib.Nat.pellTriSeq k u v t₀ ξ₀ (m + 1)`. -/
@[simp, grind =]
theorem pellTriSeq_succ (k u v t₀ ξ₀ m : ℕ) :
    pellTriSeq k u v t₀ ξ₀ (m + 1) =
      (pellTriStepT k u v (pellTriSeq k u v t₀ ξ₀ m).1 (pellTriSeq k u v t₀ ξ₀ m).2,
        pellTriStepXi k u v (pellTriSeq k u v t₀ ξ₀ m).1 (pellTriSeq k u v t₀ ξ₀ m).2) := rfl

/-- Every iterate `(t_m, ξ_m)` of `PaperLib.Nat.pellTriSeq` satisfies $k \, T(t_m) = T(\xi_m)$. -/
theorem mul_triangular_pellTriSeq {k u v t₀ ξ₀ : ℕ}
    (hpell : (u : ℤ) ^ 2 - (k : ℤ) * (v : ℤ) ^ 2 = 1)
    (hsol : k * triangular t₀ = triangular ξ₀) (m : ℕ) :
    k * triangular (pellTriSeq k u v t₀ ξ₀ m).1 = triangular (pellTriSeq k u v t₀ ξ₀ m).2 := by
  induction m with
  | zero => simpa using hsol
  | succ m ih => exact mul_triangular_pellTriStep hpell ih

/-- Second-order linear recurrence for the $t$-coordinate along `PaperLib.Nat.pellTriSeq`. -/
theorem pellTriSeq_fst_recurrence {k u v : ℕ}
    (hpell : (u : ℤ) ^ 2 - (k : ℤ) * (v : ℤ) ^ 2 = 1) (t₀ ξ₀ m : ℕ) :
    let κ : ℤ := (u : ℤ) ^ 2 + (k : ℤ) * (v : ℤ) ^ 2 - 1
    ((pellTriSeq k u v t₀ ξ₀ (m + 2)).1 : ℤ) =
      2 * (κ + 1) * ((pellTriSeq k u v t₀ ξ₀ (m + 1)).1 : ℤ) -
        ((pellTriSeq k u v t₀ ξ₀ m).1 : ℤ) + κ := by
  simpa [pellTriSeq_succ] using
    pellTriStepT_two_step hpell (pellTriSeq k u v t₀ ξ₀ m).1 (pellTriSeq k u v t₀ ξ₀ m).2

/-- Second-order linear recurrence for the $\xi$-coordinate along `PaperLib.Nat.pellTriSeq`. -/
theorem pellTriSeq_snd_recurrence {k u v : ℕ}
    (hpell : (u : ℤ) ^ 2 - (k : ℤ) * (v : ℤ) ^ 2 = 1) (t₀ ξ₀ m : ℕ) :
    let κ : ℤ := (u : ℤ) ^ 2 + (k : ℤ) * (v : ℤ) ^ 2 - 1
    ((pellTriSeq k u v t₀ ξ₀ (m + 2)).2 : ℤ) =
      2 * (κ + 1) * ((pellTriSeq k u v t₀ ξ₀ (m + 1)).2 : ℤ) -
        ((pellTriSeq k u v t₀ ξ₀ m).2 : ℤ) + κ := by
  simpa [pellTriSeq_succ] using
    pellTriStepXi_two_step hpell (pellTriSeq k u v t₀ ξ₀ m).1 (pellTriSeq k u v t₀ ξ₀ m).2

/-- Second-order recurrence for $T(t_m)$ along `PaperLib.Nat.pellTriSeq`. -/
theorem pellTriSeq_fst_triangular_recurrence {k u v t₀ ξ₀ : ℕ}
    (hpell : (u : ℤ) ^ 2 - (k : ℤ) * (v : ℤ) ^ 2 = 1)
    (hsol : k * triangular t₀ = triangular ξ₀) (m : ℕ) :
    let κ : ℤ := (u : ℤ) ^ 2 + (k : ℤ) * (v : ℤ) ^ 2 - 1
    (triangular (pellTriSeq k u v t₀ ξ₀ (m + 2)).1 : ℤ) =
      (4 * (κ + 1) ^ 2 - 2) * (triangular (pellTriSeq k u v t₀ ξ₀ (m + 1)).1 : ℤ) -
        (triangular (pellTriSeq k u v t₀ ξ₀ m).1 : ℤ) +
        ((k : ℤ) + 1) * (u : ℤ) ^ 2 * (v : ℤ) ^ 2 := by
  dsimp only
  set κ : ℤ := (u : ℤ) ^ 2 + (k : ℤ) * (v : ℤ) ^ 2 - 1
  set γ : ℤ := (k : ℤ) * ((k : ℤ) - 1) * (v : ℤ) ^ 4 - (v : ℤ) ^ 2
  have hsol0 := (mul_triangular_eq_triangular_iff k t₀ ξ₀).mp hsol
  have hbase :
      (2 * ((pellTriSeq k u v t₀ ξ₀ 1).1 : ℤ) + 1) ^ 2 -
        2 * (κ + 1) * (2 * ((pellTriSeq k u v t₀ ξ₀ 1).1 : ℤ) + 1) *
          (2 * ((pellTriSeq k u v t₀ ξ₀ 0).1 : ℤ) + 1) +
        (2 * ((pellTriSeq k u v t₀ ξ₀ 0).1 : ℤ) + 1) ^ 2 = -2 * κ - 4 * γ := by
    simp only [pellTriSeq_zero, pellTriSeq_succ, two_mul_pellTriStepT_add_one]
    linear_combination
      (4 * (1 - (k : ℤ)) * (v : ℤ) ^ 2 + 2 - 2 * (2 * (t₀ : ℤ) + 1) ^ 2 -
        4 * (u : ℤ) * (v : ℤ) * (2 * (ξ₀ : ℤ) + 1) * (2 * (t₀ : ℤ) + 1)) * hpell +
      4 * (u : ℤ) ^ 2 * (v : ℤ) ^ 2 * hsol0
  have hinv := Int.triangular_recurrence_quadratic_invariant_succ
    (t := fun n ↦ ((pellTriSeq k u v t₀ ξ₀ n).1 : ℤ))
    (fun n ↦ pellTriSeq_fst_recurrence hpell t₀ ξ₀ n) hbase m
  have hdiv := Int.triangular_recurrence_div_two (pellTriSeq_fst_recurrence hpell t₀ ξ₀ m) hinv
  have hconst : κ * (κ + 1) / 2 - γ = ((k : ℤ) + 1) * (u : ℤ) ^ 2 * (v : ℤ) ^ 2 := by
    have h2 := Int.two_mul_self_mul_succ_ediv_two κ
    have h2eq : 2 * (κ * (κ + 1) / 2 - γ) =
        2 * (((k : ℤ) + 1) * (u : ℤ) ^ 2 * (v : ℤ) ^ 2) := by
      linear_combination h2 + ((u : ℤ) ^ 2 + (k : ℤ) * (v : ℤ) ^ 2 - 2 * (v : ℤ) ^ 2) * hpell
    omega
  rw [coe_triangular _, coe_triangular _, coe_triangular _, hdiv, hconst]

/-- Second-order recurrence for $T(\xi_m)$ along `PaperLib.Nat.pellTriSeq`. -/
theorem pellTriSeq_snd_triangular_recurrence {k u v t₀ ξ₀ : ℕ}
    (hpell : (u : ℤ) ^ 2 - (k : ℤ) * (v : ℤ) ^ 2 = 1)
    (hsol : k * triangular t₀ = triangular ξ₀) (m : ℕ) :
    let κ : ℤ := (u : ℤ) ^ 2 + (k : ℤ) * (v : ℤ) ^ 2 - 1
    (triangular (pellTriSeq k u v t₀ ξ₀ (m + 2)).2 : ℤ) =
      (4 * (κ + 1) ^ 2 - 2) * (triangular (pellTriSeq k u v t₀ ξ₀ (m + 1)).2 : ℤ) -
        (triangular (pellTriSeq k u v t₀ ξ₀ m).2 : ℤ) +
        (k : ℤ) * ((k : ℤ) + 1) * (u : ℤ) ^ 2 * (v : ℤ) ^ 2 := by
  dsimp only
  have hm0 : (k : ℤ) * (triangular (pellTriSeq k u v t₀ ξ₀ m).1 : ℤ) =
      (triangular (pellTriSeq k u v t₀ ξ₀ m).2 : ℤ) := by
    exact_mod_cast mul_triangular_pellTriSeq hpell hsol m
  have hm1 : (k : ℤ) * (triangular (pellTriSeq k u v t₀ ξ₀ (m + 1)).1 : ℤ) =
      (triangular (pellTriSeq k u v t₀ ξ₀ (m + 1)).2 : ℤ) := by
    exact_mod_cast mul_triangular_pellTriSeq hpell hsol (m + 1)
  have hm2 : (k : ℤ) * (triangular (pellTriSeq k u v t₀ ξ₀ (m + 2)).1 : ℤ) =
      (triangular (pellTriSeq k u v t₀ ξ₀ (m + 2)).2 : ℤ) := by
    exact_mod_cast mul_triangular_pellTriSeq hpell hsol (m + 2)
  have htrec := pellTriSeq_fst_triangular_recurrence hpell hsol m
  linear_combination
    -hm2 + (4 * ((u : ℤ) ^ 2 + (k : ℤ) * (v : ℤ) ^ 2 - 1 + 1) ^ 2 - 2) * hm1 - hm0 +
      (k : ℤ) * htrec

end Nat

end RecurrenceIdentities

end PaperLib
