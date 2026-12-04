module

public import PaperLib.NumberTheory.Additive.PolygonalNumber.Defs

import PaperLib.NumberTheory.Additive.PolygonalNumber.Universal
import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.GaussLegendre
import Mathlib.NumberTheory.SumFourSquares

/-!
# Polygonal Number Theorems of Legendre and Cauchy

This module establishes Cauchy's 4-term lemma relating odd pairs $(a, b)$ with
$3a \le b^2 < 4a$ to sums of four squares with prescribed linear sum and to sums of four ordinary
$(m + 2)$-gonal numbers, deduces **Legendre's polygonal number theorem** for all $m \ge 3$ and
$N \ge 28 m^3$ (four terms when $m$ is odd; five terms with the fifth equal to $0$ or $1$ when $m$
is even), and proves the full **Fermat–Cauchy polygonal number theorem** showing that every natural
number is a sum of $k$ ordinary $k$-gonal numbers for all $k \ge 3$, together with the sharp
optimality witness $2k - 1$ for $k - 1$ summands.

## Main declarations

* `PaperLib.Nat.exists_sum_four_sq_sum_eq_of_odd`: Cauchy's 4-term lemma producing
  $x_1, x_2, x_3, x_4 \in \mathbb{N}$ with $\sum x_i = b$ and $\sum x_i^2 = a$ from odd $a, b$
  satisfying $3a \le b^2 < 4a$.
* `PaperLib.Nat.exists_sum_four_polygonalNumber_of_odd_pair`: representation of
  $m \cdot \frac{a - b}{2} + b$ as a sum of four ordinary $(m + 2)$-gonal numbers for any odd
  pair $a, b$ with $3a \le b^2 < 4a$.
* `PaperLib.Nat.exists_sum_four_polygonalNumber_of_odd`: **Legendre's polygonal number theorem
  (odd $m$)**: for odd $m \ge 3$ and $N \ge 28m^3$, $N$ is a sum of four ordinary $(m + 2)$-gonal
  numbers.
* `PaperLib.Nat.exists_sum_five_polygonalNumber_of_even`: **Legendre's polygonal number theorem
  (even $m$)**: for even $m \ge 3$ and $N \ge 28m^3$, $N$ is a sum of five ordinary $(m + 2)$-gonal
  numbers whose fifth term is $0$ or $1$.
* `PaperLib.Nat.exists_sum_polygonalNumber_of_ge_three`: **Fermat–Cauchy polygonal number
  theorem**: for every $k \ge 3$, every natural number $n \in \mathbb{N}$ is a sum of $k$ ordinary
  $k$-gonal numbers.
* `PaperLib.Nat.not_exists_sum_pred_polygonalNumber_two_mul_sub_one`: sharp optimality witness
  showing that $2k - 1$ cannot be written as a sum of $k - 1$ ordinary $k$-gonal numbers for any
  $k \ge 3$.

## References

* [E. Grosswald, *Representations of Integers as Sums of Squares*][grosswald_1985_sums_of_squares],
  Springer, 1985.
* [G. H. Hardy and E. M. Wright, *An Introduction to the Theory of
Numbers*][hardy_wright_2008_numbers],
  6th ed., Oxford University Press, 2008.
* [M. B. Nathanson, *Additive Number Theory*][nathanson_1996_additive_bases], Springer, 1996.
* [R. K. Guy, *Every Number is Expressible as the Sum of How Many Polygonal
  Numbers?*][guy_1994_polygonal_numbers], Amer. Math. Monthly 101 (1994), 169–172.
-/

public section

namespace PaperLib.Nat

section CauchyFourTermLemma

private lemma odd_sq_mod_eight {n : ℕ} (hn : Odd n) : n ^ 2 % 8 = 1 := by
  rcases hn with ⟨t, rfl⟩
  have hev : 2 ∣ t * (t + 1) := (_root_.Nat.even_mul_succ_self t).two_dvd
  have _hmul : 2 * (t * (t + 1) / 2) = t * (t + 1) := _root_.Nat.mul_div_cancel' hev
  have hexp : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
  omega

/-- **Cauchy's 4-term lemma**: given odd natural numbers $a, b$ satisfying $3a \le b^2 < 4a$, there
exist $x_1, x_2, x_3, x_4 \in \mathbb{N}$ such that $x_1 + x_2 + x_3 + x_4 = b$ and
$x_1^2 + x_2^2 + x_3^2 + x_4^2 = a$. -/
theorem exists_sum_four_sq_sum_eq_of_odd {a b : ℕ} (ha : Odd a) (hb : Odd b)
    (hlo : b ^ 2 < 4 * a) (hhi : 3 * a ≤ b ^ 2) :
    ∃ x₁ x₂ x₃ x₄ : ℕ, x₁ + x₂ + x₃ + x₄ = b ∧ x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 = a := by
  have ha8 : 4 * a % 8 = 4 := by
    have ha2 : a % 2 = 1 := _root_.Nat.odd_iff.mp ha
    omega
  have hb8 : b ^ 2 % 8 = 1 := odd_sq_mod_eight hb
  have hsub8 : (4 * a - b ^ 2) % 8 = 3 := by omega
  set k : ℕ := (4 * a - b ^ 2) / 8
  have hsub_eq : 4 * a - b ^ 2 = 8 * k + 3 := by omega
  have h4a_sub : 4 * (a : ℤ) - (b : ℤ) ^ 2 = 8 * (k : ℤ) + 3 := by
    have hle : b ^ 2 ≤ 4 * a := hlo.le
    have hcast : ((4 * a - b ^ 2 : ℕ) : ℤ) = (4 * a : ℤ) - (b ^ 2 : ℤ) := _root_.Nat.cast_sub hle
    have hcast_eq : ((4 * a - b ^ 2 : ℕ) : ℤ) = ((8 * k + 3 : ℕ) : ℤ) :=
      congrArg _root_.Nat.cast hsub_eq
    push_cast at hcast hcast_eq
    linarith only [hcast, hcast_eq]
  obtain ⟨y₁₀, y₂, y₃, hy₁₀, hy₂, hy₃, hsum⟩ :=
    _root_.Nat.exists_odd_sq_add_sq_add_sq_eq_eight_mul_add_three k
  set y₁ : ℤ := if ((b : ℤ) + y₁₀ + y₂ + y₃) % 4 = 0 then y₁₀ else -y₁₀
  have hy₁ : Odd y₁ := by
    dsimp only [y₁]
    split_ifs
    · exact hy₁₀
    · exact hy₁₀.neg
  have hy₁_sq : y₁ ^ 2 = y₁₀ ^ 2 := by
    dsimp only [y₁]
    split_ifs <;> ring
  have hysq : y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 = 4 * (a : ℤ) - (b : ℤ) ^ 2 := by
    linarith only [hy₁_sq, hsum, h4a_sub]
  have hb2 : (b : ℤ) % 2 = 1 := by exact_mod_cast _root_.Nat.odd_iff.mp hb
  have hy₁₀2 : y₁₀ % 2 = 1 := _root_.Int.odd_iff.mp hy₁₀
  have hy₁2 : y₁ % 2 = 1 := _root_.Int.odd_iff.mp hy₁
  have hy₂2 : y₂ % 2 = 1 := _root_.Int.odd_iff.mp hy₂
  have hy₃2 : y₃ % 2 = 1 := _root_.Int.odd_iff.mp hy₃
  have hdiv4 : ((b : ℤ) + y₁ + y₂ + y₃) % 4 = 0 := by
    dsimp only [y₁]
    split_ifs with h0
    · exact h0
    · omega
  set n₁ : ℤ := (b : ℤ) + y₁ + y₂ + y₃
  set n₂ : ℤ := (b : ℤ) + y₁ - y₂ - y₃
  set n₃ : ℤ := (b : ℤ) - y₁ + y₂ - y₃
  set n₄ : ℤ := (b : ℤ) - y₁ - y₂ + y₃
  have _hn₁_mod : n₁ % 4 = 0 := hdiv4
  have hn₂_mod : n₂ % 4 = 0 := by dsimp only [n₁, n₂] at *; omega
  have hn₃_mod : n₃ % 4 = 0 := by dsimp only [n₁, n₃] at *; omega
  have hn₄_mod : n₄ % 4 = 0 := by dsimp only [n₁, n₄] at *; omega
  have hcs : (|y₁| + |y₂| + |y₃|) ^ 2 ≤ 3 * (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2) := by
    have hid : (|y₁| + |y₂| + |y₃|) ^ 2 +
        ((|y₁| - |y₂|) ^ 2 + (|y₂| - |y₃|) ^ 2 + (|y₃| - |y₁|) ^ 2) =
        3 * (|y₁| ^ 2 + |y₂| ^ 2 + |y₃| ^ 2) := by ring
    rw [sq_abs, sq_abs, sq_abs] at hid
    have hnn : 0 ≤ (|y₁| - |y₂|) ^ 2 + (|y₂| - |y₃|) ^ 2 + (|y₃| - |y₁|) ^ 2 := by positivity
    linarith only [hid, hnn]
  have h3a : 3 * (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2) ≤ (b : ℤ) ^ 2 := by
    have hhi_z : 3 * (a : ℤ) ≤ (b : ℤ) ^ 2 := by exact_mod_cast hhi
    linarith only [hysq, hhi_z]
  have hle_b : |y₁| + |y₂| + |y₃| ≤ (b : ℤ) := by
    have hsq_le : (|y₁| + |y₂| + |y₃|) ^ 2 ≤ (b : ℤ) ^ 2 := le_trans hcs h3a
    have hsum_nn : 0 ≤ |y₁| + |y₂| + |y₃| := by positivity
    have hb_nn : (0 : ℤ) ≤ (b : ℤ) := _root_.Nat.cast_nonneg b
    nlinarith only [hsq_le, hsum_nn, hb_nn]
  have hy_bounds : -|y₁| ≤ y₁ ∧ y₁ ≤ |y₁| ∧ -|y₂| ≤ y₂ ∧ y₂ ≤ |y₂| ∧ -|y₃| ≤ y₃ ∧ y₃ ≤ |y₃| :=
    ⟨neg_abs_le y₁, le_abs_self y₁, neg_abs_le y₂, le_abs_self y₂, neg_abs_le y₃, le_abs_self y₃⟩
  have hn₁_nn : 0 ≤ n₁ := by dsimp only [n₁]; linarith only [hle_b, hy_bounds]
  have hn₂_nn : 0 ≤ n₂ := by dsimp only [n₂]; linarith only [hle_b, hy_bounds]
  have hn₃_nn : 0 ≤ n₃ := by dsimp only [n₃]; linarith only [hle_b, hy_bounds]
  have hn₄_nn : 0 ≤ n₄ := by dsimp only [n₄]; linarith only [hle_b, hy_bounds]
  set z₁ : ℤ := n₁ / 4
  set z₂ : ℤ := n₂ / 4
  set z₃ : ℤ := n₃ / 4
  set z₄ : ℤ := n₄ / 4
  have hz₁ : 4 * z₁ = n₁ ∧ 0 ≤ z₁ := ⟨by dsimp only [z₁]; omega, by dsimp only [z₁]; omega⟩
  have hz₂ : 4 * z₂ = n₂ ∧ 0 ≤ z₂ := ⟨by dsimp only [z₂]; omega, by dsimp only [z₂]; omega⟩
  have hz₃ : 4 * z₃ = n₃ ∧ 0 ≤ z₃ := ⟨by dsimp only [z₃]; omega, by dsimp only [z₃]; omega⟩
  have hz₄ : 4 * z₄ = n₄ ∧ 0 ≤ z₄ := ⟨by dsimp only [z₄]; omega, by dsimp only [z₄]; omega⟩
  refine ⟨z₁.toNat, z₂.toNat, z₃.toNat, z₄.toNat, ?_, ?_⟩
  · have hsum_z : z₁ + z₂ + z₃ + z₄ = (b : ℤ) := by
      dsimp only [n₁, n₂, n₃, n₄] at hz₁ hz₂ hz₃ hz₄
      linarith only [hz₁.1, hz₂.1, hz₃.1, hz₄.1]
    have hcast : ((z₁.toNat + z₂.toNat + z₃.toNat + z₄.toNat : ℕ) : ℤ) = (b : ℤ) := by
      push_cast
      rw [_root_.Int.toNat_of_nonneg hz₁.2, _root_.Int.toNat_of_nonneg hz₂.2,
        _root_.Int.toNat_of_nonneg hz₃.2,
        _root_.Int.toNat_of_nonneg hz₄.2]
      exact hsum_z
    exact_mod_cast hcast
  · have hsq_z : z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2 + z₄ ^ 2 = (a : ℤ) := by
      have hid : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 + n₄ ^ 2 =
          4 * ((b : ℤ) ^ 2 + y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2) := by
        dsimp only [n₁, n₂, n₃, n₄]
        ring
      have h16 : 16 * (z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2 + z₄ ^ 2) =
          (4 * z₁) ^ 2 + (4 * z₂) ^ 2 + (4 * z₃) ^ 2 + (4 * z₄) ^ 2 := by ring
      rw [hz₁.1, hz₂.1, hz₃.1, hz₄.1, hid] at h16
      linarith only [h16, hysq]
    have hcast : ((z₁.toNat ^ 2 + z₂.toNat ^ 2 + z₃.toNat ^ 2 + z₄.toNat ^ 2 : ℕ) : ℤ) =
        (a : ℤ) := by
      push_cast
      rw [_root_.Int.toNat_of_nonneg hz₁.2, _root_.Int.toNat_of_nonneg hz₂.2,
        _root_.Int.toNat_of_nonneg hz₃.2,
        _root_.Int.toNat_of_nonneg hz₄.2]
      exact hsq_z
    exact_mod_cast hcast

/-- Given odd natural numbers $a, b$ satisfying $3a \le b^2 < 4a$, the integer
$m \cdot \frac{a - b}{2} + b$ is a sum of four ordinary $(m + 2)$-gonal numbers. -/
theorem exists_sum_four_polygonalNumber_of_odd_pair (m : ℕ) {a b : ℕ} (ha : Odd a)
    (hb : Odd b) (hlo : b ^ 2 < 4 * a) (hhi : 3 * a ≤ b ^ 2) :
    ∃ x₁ x₂ x₃ x₄ : ℕ,
      polygonalNumber (m + 2) x₁ + polygonalNumber (m + 2) x₂ +
        polygonalNumber (m + 2) x₃ + polygonalNumber (m + 2) x₄ = m * ((a - b) / 2) + b := by
  obtain ⟨x₁, x₂, x₃, x₄, hsum, hsq⟩ := exists_sum_four_sq_sum_eq_of_odd ha hb hlo hhi
  have hle_sq : ∀ x : ℕ, x ≤ x ^ 2 := fun x ↦ by nlinarith only
  have hba : b ≤ a := by
    have h1 := hle_sq x₁
    have h2 := hle_sq x₂
    have h3 := hle_sq x₃
    have h4 := hle_sq x₄
    omega
  have ha2 : a % 2 = 1 := _root_.Nat.odd_iff.mp ha
  have hb2 : b % 2 = 1 := _root_.Nat.odd_iff.mp hb
  have hhalf : 2 * (((a - b) / 2 : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := by
    have : 2 * ((a - b) / 2) + b = a := by omega
    exact_mod_cast (by omega : 2 * ((a - b) / 2 : ℤ) = (a : ℤ) - (b : ℤ))
  have hpoly : ∀ x : ℕ, 2 * (polygonalNumber (m + 2) x : ℤ) =
      (m : ℤ) * ((x : ℤ) ^ 2 - (x : ℤ)) + 2 * (x : ℤ) := by
    intro x
    rw [coe_polygonalNumber (by omega : 2 ≤ m + 2), two_mul_genPolygonal]
    push_cast
    ring
  refine ⟨x₁, x₂, x₃, x₄, ?_⟩
  have h1 := hpoly x₁
  have h2 := hpoly x₂
  have h3 := hpoly x₃
  have h4 := hpoly x₄
  have hsum_z : (x₁ : ℤ) + x₂ + x₃ + x₄ = (b : ℤ) := by exact_mod_cast hsum
  have hsq_z : (x₁ : ℤ) ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 = (a : ℤ) := by exact_mod_cast hsq
  have hsum_m : (m : ℤ) * (((x₁ : ℤ) ^ 2 - (x₁ : ℤ)) + ((x₂ : ℤ) ^ 2 - (x₂ : ℤ)) +
      ((x₃ : ℤ) ^ 2 - (x₃ : ℤ)) + ((x₄ : ℤ) ^ 2 - (x₄ : ℤ))) =
      (m : ℤ) * ((a : ℤ) - (b : ℤ)) := by
    have hfac : ((x₁ : ℤ) ^ 2 - (x₁ : ℤ)) + ((x₂ : ℤ) ^ 2 - (x₂ : ℤ)) +
        ((x₃ : ℤ) ^ 2 - (x₃ : ℤ)) + ((x₄ : ℤ) ^ 2 - (x₄ : ℤ)) =
        ((x₁ : ℤ) ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) - ((x₁ : ℤ) + x₂ + x₃ + x₄) := by ring
    rw [hfac, hsq_z, hsum_z]
  have h2lhs : 2 * ((polygonalNumber (m + 2) x₁ : ℤ) + polygonalNumber (m + 2) x₂ +
      polygonalNumber (m + 2) x₃ + polygonalNumber (m + 2) x₄) =
      (m : ℤ) * ((a : ℤ) - (b : ℤ)) + 2 * (b : ℤ) := by
    linarith only [h1, h2, h3, h4, hsum_m, hsum_z]
  have h2rhs : 2 * ((m : ℤ) * (((a - b) / 2 : ℕ) : ℤ) + (b : ℤ)) =
      (m : ℤ) * ((a : ℤ) - (b : ℤ)) + 2 * (b : ℤ) := by
    linear_combination (m : ℤ) * hhalf
  have heq_z : (polygonalNumber (m + 2) x₁ : ℤ) + polygonalNumber (m + 2) x₂ +
      polygonalNumber (m + 2) x₃ + polygonalNumber (m + 2) x₄ =
      (m : ℤ) * (((a - b) / 2 : ℕ) : ℤ) + (b : ℤ) := by
    linarith only [h2lhs, h2rhs]
  exact_mod_cast heq_z

end CauchyFourTermLemma

section LegendrePolygonalTheorem

private lemma exists_odd_modEq_of_even {m N : ℕ} (hm : 0 < m) (heven : Even m)
    (hN_odd : Odd N) :
    ∃ b₀ : ℕ, 1 ≤ b₀ ∧ b₀ ≤ 2 * m ∧ Odd b₀ ∧ b₀ % m = N % m := by
  rcases heven.two_dvd with ⟨t, rfl⟩
  have hdiv : N = 2 * (t * (N / (2 * t))) + N % (2 * t) := by
    have := _root_.Nat.div_add_mod N (2 * t)
    linarith only [this]
  have hmod_2 : N % 2 = (N % (2 * t)) % 2 := by
    conv_lhs => rw [hdiv, _root_.Nat.mul_add_mod]
  have hN2 : N % 2 = 1 := _root_.Nat.odd_iff.mp hN_odd
  have hmod_odd : Odd (N % (2 * t)) := _root_.Nat.odd_iff.mpr (by omega)
  have hlt : N % (2 * t) < 2 * t := _root_.Nat.mod_lt N hm
  exact ⟨N % (2 * t), hmod_odd.pos, by omega, hmod_odd, _root_.Nat.mod_mod _ _⟩

private lemma exists_odd_modEq_of_odd {m N : ℕ} (hm : 0 < m) (hm_odd : Odd m) :
    ∃ b₀ : ℕ, 1 ≤ b₀ ∧ b₀ ≤ 2 * m ∧ Odd b₀ ∧ b₀ % m = N % m := by
  by_cases hmod : Odd (N % m)
  · exact ⟨N % m, hmod.pos, le_of_lt (lt_of_lt_of_le (_root_.Nat.mod_lt N hm) (by omega)),
      hmod, _root_.Nat.mod_mod _ _⟩
  · have hev : Even (N % m) := _root_.Nat.not_odd_iff_even.mp hmod
    refine ⟨N % m + m, by omega, by have := _root_.Nat.mod_lt N hm; omega, hev.add_odd hm_odd, ?_⟩
    rw [_root_.Nat.add_mod_right, _root_.Nat.mod_mod]

private lemma exists_max_odd_step {m N b₀ : ℕ} (hm : 3 ≤ m) (hb₀_le : b₀ ≤ 2 * m)
    (hN : 28 * m ^ 3 - 1 ≤ N) :
    ∃ k : ℕ,
      m * (b₀ + 2 * m * k) ^ 2 < 8 * N + 4 * (m - 2) * (b₀ + 2 * m * k) ∧
      8 * N + 4 * (m - 2) * (b₀ + 2 * m * (k + 1)) ≤ m * (b₀ + 2 * m * (k + 1)) ^ 2 := by
  classical
  let P : ℕ → Prop := fun k ↦
    m * (b₀ + 2 * m * k) ^ 2 < 8 * N + 4 * (m - 2) * (b₀ + 2 * m * k)
  have hm3 : 27 ≤ m ^ 3 := _root_.Nat.pow_le_pow_left hm 3
  have hP0 : P 0 := by
    dsimp only [P]
    simp only [mul_zero, add_zero]
    have hsq : b₀ ^ 2 ≤ 4 * m ^ 2 := by
      have : b₀ ^ 2 ≤ (2 * m) ^ 2 := _root_.Nat.pow_le_pow_left hb₀_le 2
      linarith only [this]
    have hmb : m * b₀ ^ 2 ≤ 4 * m ^ 3 := by
      have : m * b₀ ^ 2 ≤ m * (4 * m ^ 2) := _root_.Nat.mul_le_mul_left m hsq
      linarith only [this, show m * (4 * m ^ 2) = 4 * m ^ 3 by ring]
    omega
  have hPN1 : ¬ P (N + 1) := by
    dsimp only [P]
    set X : ℕ := b₀ + 2 * m * (N + 1)
    have hmul3 : 3 * (N + 1) ≤ m * (N + 1) := _root_.Nat.mul_le_mul_right (N + 1) hm
    have h2m : 2 * m * (N + 1) = 2 * (m * (N + 1)) := by ring
    have hX : 4 ≤ X := by dsimp only [X]; omega
    have hXN : N < X := by dsimp only [X]; omega
    have hdiff : 8 * (X : ℤ) ≤ (m : ℤ) * (X : ℤ) ^ 2 - 4 * ((m : ℤ) - 2) * (X : ℤ) := by
      have hid : (m : ℤ) * (X : ℤ) ^ 2 - 4 * ((m : ℤ) - 2) * (X : ℤ) - 8 * (X : ℤ) =
          (X : ℤ) * (m : ℤ) * ((X : ℤ) - 4) := by ring
      have hnn : 0 ≤ (X : ℤ) * (m : ℤ) * ((X : ℤ) - 4) := by
        have hX4 : (0 : ℤ) ≤ (X : ℤ) - 4 := by omega
        positivity
      linarith only [hid, hnn]
    have hcast : 8 * (N : ℤ) + 4 * ((m : ℤ) - 2) * (X : ℤ) ≤ (m : ℤ) * (X : ℤ) ^ 2 := by
      have hXN_z : (N : ℤ) < (X : ℤ) := by exact_mod_cast hXN
      linarith only [hdiff, hXN_z]
    have hnat : 8 * N + 4 * (m - 2) * X ≤ m * X ^ 2 := by
      have hm2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
      rw [← hm2] at hcast
      exact_mod_cast hcast
    omega
  let S : Finset ℕ := (Finset.range (N + 2)).filter P
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP0⟩⟩
  set k : ℕ := S.max' hS_ne
  have hk_mem : k ∈ S := Finset.max'_mem S hS_ne
  have hk_range : k < N + 2 := (Finset.mem_filter.mp hk_mem).1 |> Finset.mem_range.mp
  have hk_P : P k := (Finset.mem_filter.mp hk_mem).2
  have hk_not_P : ¬ P (k + 1) := by
    intro hPk1
    have hkne : k ≠ N + 1 := by
      intro hkeq
      rw [hkeq] at hk_P
      exact hPN1 hk_P
    have hk1_mem : k + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hPk1⟩
    have hle : k + 1 ≤ k := Finset.le_max' S (k + 1) hk1_mem
    omega
  exact ⟨k, hk_P, _root_.Nat.not_lt.mp hk_not_P⟩

private lemma quadratic_bound_of_max_step {m N b : ℕ} (hm : 3 ≤ m)
    (hN : 28 * m ^ 3 - 1 ≤ N)
    (hPk1 : 8 * N + 4 * (m - 2) * (b + 2 * m) ≤ m * (b + 2 * m) ^ 2) :
    1293 * m ≤ 100 * b ∧ 6 * N + 3 * (m - 2) * b ≤ m * b ^ 2 := by
  have hm_pos : 0 < m := by omega
  have hm3 : 27 ≤ m ^ 3 := _root_.Nat.pow_le_pow_left hm 3
  set c : ℕ := b + 2 * m
  have hb1293 : 1293 * m ≤ 100 * b := by
    by_contra hlt
    have _h100b : 100 * b < 1293 * m := by omega
    have h100c : 100 * c < 1493 * m := by dsimp only [c]; omega
    have hsq : (100 * c) ^ 2 < (1493 * m) ^ 2 := by nlinarith only [h100c]
    have hmul : m * (100 * c) ^ 2 < m * (1493 * m) ^ 2 :=
      _root_.Nat.mul_lt_mul_of_pos_left hsq hm_pos
    have hmc_sq : 10000 * (m * c ^ 2) < 2229049 * m ^ 3 := by
      have hid1 : 10000 * (m * c ^ 2) = m * (100 * c) ^ 2 := by ring
      have hid2 : m * (1493 * m) ^ 2 = 2229049 * m ^ 3 := by ring
      linarith only [hmul, hid1, hid2]
    have h80N : 2229049 * m ^ 3 < 80000 * N := by
      have h28 : 28 * m ^ 3 ≤ N + 1 := by omega
      omega
    have hmc_lt : m * c ^ 2 < 8 * N := by omega
    have hmc_le : 8 * N ≤ m * c ^ 2 := le_trans (_root_.Nat.le_add_right _ _) hPk1
    exact absurd hmc_lt (_root_.Nat.not_lt.mpr hmc_le)
  have hm2_z : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
  have hhi_z : 6 * (N : ℤ) + 3 * ((m : ℤ) - 2) * (b : ℤ) ≤ (m : ℤ) * (b : ℤ) ^ 2 := by
    have hc_z : (c : ℤ) = (b : ℤ) + 2 * (m : ℤ) := by dsimp only [c]; push_cast; rfl
    have hPk1_z : 8 * (N : ℤ) + 4 * ((m : ℤ) - 2) * (c : ℤ) ≤ (m : ℤ) * (c : ℤ) ^ 2 := by
      rw [← hm2_z]
      exact_mod_cast hPk1
    have hid : 10000 * (4 * ((m : ℤ) * (b : ℤ) ^ 2 - 3 * ((m : ℤ) - 2) * (b : ℤ)) -
        3 * ((m : ℤ) * (c : ℤ) ^ 2 - 4 * ((m : ℤ) - 2) * (c : ℤ))) =
        (m : ℤ) * ((100 * (b : ℤ) - 600 * (m : ℤ)) ^ 2 - 480000 * (m : ℤ) ^ 2 +
          240000 * (m : ℤ) - 480000) := by
      rw [hc_z]
      ring
    have hb_z : 693 * (m : ℤ) ≤ 100 * (b : ℤ) - 600 * (m : ℤ) := by
      have : (1293 * m : ℤ) ≤ (100 * b : ℤ) := by exact_mod_cast hb1293
      linarith only [this]
    have hm_z : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hsq_ge : (693 * (m : ℤ)) ^ 2 ≤ (100 * (b : ℤ) - 600 * (m : ℤ)) ^ 2 := by
      nlinarith only [hb_z, hm_z]
    have hfac_nn : 0 ≤ (100 * (b : ℤ) - 600 * (m : ℤ)) ^ 2 - 480000 * (m : ℤ) ^ 2 +
        240000 * (m : ℤ) - 480000 := by
      have h480249 : (693 * (m : ℤ)) ^ 2 = 480249 * (m : ℤ) ^ 2 := by ring
      have hm2_nn : 0 ≤ 249 * (m : ℤ) ^ 2 + 240000 * ((m : ℤ) - 2) := by
        have : (0 : ℤ) ≤ (m : ℤ) - 2 := by omega
        positivity
      linarith only [hsq_ge, h480249, hm2_nn]
    have hprod_nn : 0 ≤ (m : ℤ) * ((100 * (b : ℤ) - 600 * (m : ℤ)) ^ 2 -
        480000 * (m : ℤ) ^ 2 + 240000 * (m : ℤ) - 480000) :=
      mul_nonneg (by omega) hfac_nn
    linarith only [hPk1_z, hid, hprod_nn]
  rw [← hm2_z] at hhi_z
  exact ⟨hb1293, by exact_mod_cast hhi_z⟩

private lemma exists_odd_pair_of_large {m N b₀ : ℕ} (hm : 3 ≤ m)
    (hb₀_le : b₀ ≤ 2 * m) (hb₀_odd : Odd b₀) (hb₀_mod : b₀ % m = N % m)
    (hN : 28 * m ^ 3 - 1 ≤ N) :
    ∃ a b : ℕ, Odd a ∧ Odd b ∧ b ^ 2 < 4 * a ∧ 3 * a ≤ b ^ 2 ∧ m * ((a - b) / 2) + b = N := by
  have hm_pos : 0 < m := by omega
  obtain ⟨k, hPk_ineq, hPk1_ineq⟩ := exists_max_odd_step hm hb₀_le hN
  set b : ℕ := b₀ + 2 * m * k
  have hc_eq : b + 2 * m = b₀ + 2 * m * (k + 1) := by dsimp only [b]; ring
  rw [← hc_eq] at hPk1_ineq
  obtain ⟨hb1293, hhi_nat⟩ := quadratic_bound_of_max_step hm hN hPk1_ineq
  have hb_odd : Odd b := by
    dsimp only [b]
    rw [_root_.Nat.odd_iff] at hb₀_odd ⊢
    rw [show b₀ + 2 * m * k = b₀ + 2 * (m * k) by ring]
    omega
  have hb_mod : b % m = N % m := by
    dsimp only [b]
    rw [show b₀ + 2 * m * k = b₀ + m * (2 * k) by ring, _root_.Nat.add_mul_mod_self_left, hb₀_mod]
  have hb39 : 39 ≤ b := by omega
  have hb_lt_N : b < N := by
    have hm2_z : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
    have hlo_z : (m : ℤ) * (b : ℤ) ^ 2 < 8 * (N : ℤ) + 4 * ((m : ℤ) - 2) * (b : ℤ) := by
      rw [← hm2_z]
      exact_mod_cast hPk_ineq
    have h8b : 8 * (b : ℤ) ≤ (m : ℤ) * (b : ℤ) ^ 2 - 4 * ((m : ℤ) - 2) * (b : ℤ) := by
      have hid : (m : ℤ) * (b : ℤ) ^ 2 - 4 * ((m : ℤ) - 2) * (b : ℤ) - 8 * (b : ℤ) =
          (b : ℤ) * (m : ℤ) * ((b : ℤ) - 4) := by ring
      have hnn : 0 ≤ (b : ℤ) * (m : ℤ) * ((b : ℤ) - 4) := by
        have _hm_z : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
        have hb4_z : (0 : ℤ) ≤ (b : ℤ) - 4 := by omega
        positivity
      linarith only [hid, hnn]
    exact_mod_cast (by linarith only [hlo_z, h8b] : (b : ℤ) < (N : ℤ))
  have hdiv_m : m ∣ N - b := by
    have hN_eq : N = m * (N / m) + N % m := (_root_.Nat.div_add_mod N m).symm
    have hb_eq : b = m * (b / m) + b % m := (_root_.Nat.div_add_mod b m).symm
    have hq_le : b / m ≤ N / m := by
      by_contra hlt
      have h1 : N / m + 1 ≤ b / m := by omega
      have hmul : m * (N / m) + m ≤ m * (b / m) := by
        have h := _root_.Nat.mul_le_mul_left m h1
        rwa [mul_add, mul_one] at h
      have hN_rem : N % m < m := _root_.Nat.mod_lt N hm_pos
      linarith only [hmul, hN_eq, hb_eq, hN_rem, hb_lt_N, _root_.Nat.zero_le (b % m)]
    refine ⟨N / m - b / m, ?_⟩
    zify [hb_lt_N.le, hq_le] at hN_eq hb_eq hb_mod ⊢
    linarith only [hN_eq, hb_eq, hb_mod]
  set q : ℕ := (N - b) / m
  have hmq_add : m * q + b = N := by
    have hmq : m * q = N - b := _root_.Nat.mul_div_cancel' hdiv_m
    omega
  set a : ℕ := 2 * q + b
  have ha_odd : Odd a := by dsimp only [a]; rw [_root_.Nat.odd_iff] at hb_odd ⊢; omega
  have ha_half : (a - b) / 2 = q := by dsimp only [a]; omega
  have h2b : (m - 2) * b + 2 * b = m * b := by
    have : m = (m - 2) + 2 := by omega
    calc (m - 2) * b + 2 * b = ((m - 2) + 2) * b := by ring
      _ = m * b := by rw [← this]
  have h4ma : 4 * m * a = 8 * N + 4 * (m - 2) * b := by
    have h1 : 4 * m * a = 8 * (m * q) + 4 * m * b := by dsimp only [a]; ring
    linarith only [h1, hmq_add, h2b]
  have h3ma : 3 * m * a = 6 * N + 3 * (m - 2) * b := by
    have h1 : 3 * m * a = 6 * (m * q) + 3 * m * b := by dsimp only [a]; ring
    linarith only [h1, hmq_add, h2b]
  have hlo_ab : b ^ 2 < 4 * a := _root_.Nat.lt_of_mul_lt_mul_left <| by
    rw [show m * (4 * a) = 4 * m * a by ring, h4ma]; exact hPk_ineq
  have hhi_ab : 3 * a ≤ b ^ 2 := _root_.Nat.le_of_mul_le_mul_left (by
    rw [show m * (3 * a) = 3 * m * a by ring, h3ma]; exact hhi_nat) hm_pos
  exact ⟨a, b, ha_odd, hb_odd, hlo_ab, hhi_ab, by rw [ha_half, hmq_add]⟩

/-- **Legendre's polygonal number theorem (odd $m$)**: for every odd integer $m \ge 3$ and every
$N \ge 28m^3$, $N$ is a sum of four ordinary $(m + 2)$-gonal numbers. -/
theorem exists_sum_four_polygonalNumber_of_odd {m N : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    (hN : 28 * m ^ 3 ≤ N) :
    ∃ x : Fin 4 → ℕ, ∑ i, polygonalNumber (m + 2) (x i) = N := by
  obtain ⟨b₀, _, hb₀_le, hb₀_odd, hb₀_mod⟩ := exists_odd_modEq_of_odd (by omega) hodd
  obtain ⟨a, b, ha, hb, hlo, hhi, hsum⟩ :=
    exists_odd_pair_of_large hm hb₀_le hb₀_odd hb₀_mod (le_trans (_root_.Nat.sub_le _ 1) hN)
  obtain ⟨x₁, x₂, x₃, x₄, hx⟩ := exists_sum_four_polygonalNumber_of_odd_pair m ha hb hlo hhi
  refine ⟨![x₁, x₂, x₃, x₄], ?_⟩
  rw [Fin.sum_univ_four]
  simpa [hsum] using hx

/-- **Legendre's polygonal number theorem (even $m$)**: for every even integer $m \ge 3$ and every
$N \ge 28m^3$, $N$ is a sum of five ordinary $(m + 2)$-gonal numbers whose fifth summand is $0$ or
$1$. -/
theorem exists_sum_five_polygonalNumber_of_even {m N : ℕ} (hm : 3 ≤ m) (heven : Even m)
    (hN : 28 * m ^ 3 ≤ N) :
    ∃ x : Fin 5 → ℕ,
      (polygonalNumber (m + 2) (x 4) = 0 ∨ polygonalNumber (m + 2) (x 4) = 1) ∧
        ∑ i, polygonalNumber (m + 2) (x i) = N := by
  have hm3 : 27 ≤ m ^ 3 := _root_.Nat.pow_le_pow_left hm 3
  have hN_pos : 1 ≤ N := by omega
  rcases _root_.Nat.even_or_odd N with hNeven | hNodd
  · have hN1_odd : Odd (N - 1) := by
      obtain ⟨t, rfl⟩ := hNeven
      rw [_root_.Nat.odd_iff]
      omega
    obtain ⟨b₀, _, hb₀_le, hb₀_odd, hb₀_mod⟩ :=
      exists_odd_modEq_of_even (by omega) heven hN1_odd
    obtain ⟨a, b, ha, hb, hlo, hhi, hsum⟩ :=
      exists_odd_pair_of_large hm hb₀_le hb₀_odd hb₀_mod (_root_.Nat.sub_le_sub_right hN 1)
    obtain ⟨x₁, x₂, x₃, x₄, hx⟩ := exists_sum_four_polygonalNumber_of_odd_pair m ha hb hlo hhi
    refine ⟨![x₁, x₂, x₃, x₄, 1], Or.inr (polygonalNumber_one (m + 2)), ?_⟩
    rw [Fin.sum_univ_five]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      polygonalNumber_one]
    have _h4 : polygonalNumber (m + 2) x₁ + polygonalNumber (m + 2) x₂ +
        polygonalNumber (m + 2) x₃ + polygonalNumber (m + 2) x₄ = N - 1 := by
      rw [hx, hsum]
    omega
  · obtain ⟨b₀, _, hb₀_le, hb₀_odd, hb₀_mod⟩ :=
      exists_odd_modEq_of_even (by omega) heven hNodd
    obtain ⟨a, b, ha, hb, hlo, hhi, hsum⟩ :=
      exists_odd_pair_of_large hm hb₀_le hb₀_odd hb₀_mod (le_trans (_root_.Nat.sub_le _ 1) hN)
    obtain ⟨x₁, x₂, x₃, x₄, hx⟩ := exists_sum_four_polygonalNumber_of_odd_pair m ha hb hlo hhi
    refine ⟨![x₁, x₂, x₃, x₄, 0], Or.inl (polygonalNumber_zero (m + 2)), ?_⟩
    rw [Fin.sum_univ_five]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      polygonalNumber_zero, add_zero]
    rw [hx, hsum]

end LegendrePolygonalTheorem

section FermatCauchyPolygonalTheorem

private lemma exists_sum_polygonalNumber_of_le {m n : ℕ} (hn : n ≤ m + 2) (c : Fin n → ℕ) :
    ∃ x : Fin (m + 2) → ℕ,
      ∑ i, polygonalNumber (m + 2) (x i) = ∑ j, polygonalNumber (m + 2) (c j) := by
  refine ⟨fun i ↦ if hi : i.val < n then c ⟨i.val, hi⟩ else 0, ?_⟩
  obtain ⟨d, hd⟩ := _root_.Nat.exists_eq_add_of_le hn
  let e : Fin (n + d) ≃ Fin (m + 2) := finCongr hd.symm
  rw [← e.sum_comp (fun i ↦ polygonalNumber (m + 2) (if hi : i.val < n then c ⟨i.val, hi⟩ else 0)),
    Fin.sum_univ_add]
  have hright : ∑ j : Fin d, polygonalNumber (m + 2)
      (if hi : (e (Fin.natAdd n j)).val < n then c ⟨(e (Fin.natAdd n j)).val, hi⟩ else 0) =
      0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hval : (e (Fin.natAdd n j)).val = n + j.val := rfl
    simp [hval]
  rw [hright, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hval : (e (Fin.castAdd d j)).val = j.val := rfl
  simp [hval]

private lemma exists_sum_polygonalNumber_of_odd_pair_add {m a b r : ℕ} (hm : 3 ≤ m)
    (ha : Odd a) (hb : Odd b) (hlo : b ^ 2 < 4 * a) (hhi : 3 * a ≤ b ^ 2) (hr : r ≤ m - 2) :
    ∃ x : Fin (m + 2) → ℕ,
      ∑ i, polygonalNumber (m + 2) (x i) = m * ((a - b) / 2) + b + r := by
  obtain ⟨x₁, x₂, x₃, x₄, hx⟩ := exists_sum_four_polygonalNumber_of_odd_pair m ha hb hlo hhi
  let c : Fin (4 + r) → ℕ := Fin.addCases ![x₁, x₂, x₃, x₄] (fun _ ↦ 1)
  obtain ⟨x, hsum⟩ := exists_sum_polygonalNumber_of_le (by omega : 4 + r ≤ m + 2) c
  refine ⟨x, ?_⟩
  rw [hsum, Fin.sum_univ_add]
  have hleft : ∑ j : Fin 4, polygonalNumber (m + 2) (c (Fin.castAdd r j)) =
      m * ((a - b) / 2) + b := by
    rw [Fin.sum_univ_four]
    simpa [c] using hx
  have hright : ∑ j : Fin r, polygonalNumber (m + 2) (c (Fin.natAdd 4 j)) = r := by
    simp [c]
  rw [hleft, hright]

private lemma exists_sum_polygonalNumber_of_odd_pair_add_succ {m a b r : ℕ} (hm : 3 ≤ m)
    (ha : Odd a) (hb : Odd b) (hlo : b ^ 2 < 4 * a) (hhi : 3 * a ≤ b ^ 2) (hr : r ≤ m - 3) :
    ∃ x : Fin (m + 2) → ℕ,
      ∑ i, polygonalNumber (m + 2) (x i) = m * ((a - b) / 2) + b + (m + 2) + r := by
  obtain ⟨x₁, x₂, x₃, x₄, hx⟩ := exists_sum_four_polygonalNumber_of_odd_pair m ha hb hlo hhi
  let c : Fin (5 + r) → ℕ := Fin.addCases ![x₁, x₂, x₃, x₄, 2] (fun _ ↦ 1)
  obtain ⟨x, hsum⟩ := exists_sum_polygonalNumber_of_le (by omega : 5 + r ≤ m + 2) c
  refine ⟨x, ?_⟩
  rw [hsum, Fin.sum_univ_add]
  have hleft : ∑ j : Fin 5, polygonalNumber (m + 2) (c (Fin.castAdd r j)) =
      m * ((a - b) / 2) + b + (m + 2) := by
    rw [Fin.sum_univ_five]
    simp only [c, Fin.addCases_left, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      polygonalNumber_two (by omega : 2 ≤ m + 2)]
    linarith only [hx]
  have hright : ∑ j : Fin r, polygonalNumber (m + 2) (c (Fin.natAdd 5 j)) = r := by
    simp [c]
  rw [hleft, hright]

private lemma exists_sum_polygonalNumber_of_block {m : ℕ} (b k_min k_max : ℕ) {N : ℕ}
    (hm : 3 ≤ m) (hb : Odd b)
    (hlo : b ^ 2 < 4 * (b + 2 * k_min)) (hhi : 3 * (b + 2 * k_max) ≤ b ^ 2)
    (hN_lo : (k_min + 1) * m + b ≤ N) (hN_hi : N ≤ (k_max + 1) * m + b - 1) :
    ∃ x : Fin (m + 2) → ℕ, ∑ i, polygonalNumber (m + 2) (x i) = N := by
  have hb_le_N : b ≤ N := by omega
  set t : ℕ := (N - b) / m
  set s : ℕ := (N - b) % m
  have hN_eq : N = m * t + b + s := by
    have hdiv : m * t + s = N - b := _root_.Nat.div_add_mod (N - b) m
    omega
  have hs_lt : s < m := _root_.Nat.mod_lt (N - b) (by omega)
  have hb_pos : 1 ≤ b := hb.pos
  have hkm_pos : 1 ≤ (k_max + 1) * m := _root_.Nat.mul_pos (_root_.Nat.succ_pos _) (by omega)
  have ht_lo : k_min + 1 ≤ t := (_root_.Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have ht_hi : t ≤ k_max := by
    have hlt : t < k_max + 1 := (_root_.Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    omega
  by_cases hs : s ≤ m - 2
  · set a : ℕ := b + 2 * t
    have ha : Odd a := by
      dsimp only [a]
      rw [_root_.Nat.odd_iff] at hb ⊢
      omega
    have hlo_a : b ^ 2 < 4 * a := by dsimp only [a]; omega
    have hhi_a : 3 * a ≤ b ^ 2 := by dsimp only [a]; omega
    have ha_half : (a - b) / 2 = t := by dsimp only [a]; omega
    obtain ⟨x, hx⟩ := exists_sum_polygonalNumber_of_odd_pair_add hm ha hb hlo_a hhi_a hs
    rw [ha_half, ← hN_eq] at hx
    exact ⟨x, hx⟩
  · have hs_eq : s = m - 1 := by omega
    set q : ℕ := t - 1
    have hq_lo : k_min ≤ q := by omega
    have hq_hi : q ≤ k_max := by omega
    set a : ℕ := b + 2 * q
    have ha : Odd a := by
      dsimp only [a]
      rw [_root_.Nat.odd_iff] at hb ⊢
      omega
    have hlo_a : b ^ 2 < 4 * a := by dsimp only [a]; omega
    have hhi_a : 3 * a ≤ b ^ 2 := by dsimp only [a]; omega
    have ha_half : (a - b) / 2 = q := by dsimp only [a]; omega
    obtain ⟨x, hx⟩ :=
      exists_sum_polygonalNumber_of_odd_pair_add_succ hm ha hb hlo_a hhi_a (le_refl (m - 3))
    rw [ha_half] at hx
    have hsum_N : m * q + b + (m + 2) + (m - 3) = N := by
      have ht_q : t = q + 1 := by omega
      have hmul : m * (q + 1) = m * q + m := by ring
      rw [hN_eq, ht_q, hmul, hs_eq]
      omega
    rw [hsum_N] at hx
    exact ⟨x, hx⟩

private lemma polygonalNumber_add_two_three (m : ℕ) :
    polygonalNumber (m + 2) 3 = 3 * m + 3 := by
  rw [polygonalNumber_def]
  simp only [_root_.Nat.add_sub_cancel]
  ring

private lemma polygonalNumber_add_two_four (m : ℕ) :
    polygonalNumber (m + 2) 4 = 6 * m + 4 := by
  rw [polygonalNumber_def]
  simp only [_root_.Nat.add_sub_cancel]
  ring

private lemma polygonalNumber_add_two_five (m : ℕ) :
    polygonalNumber (m + 2) 5 = 10 * m + 5 := by
  rw [polygonalNumber_def]
  simp only [_root_.Nat.add_sub_cancel]
  ring

private lemma polygonalNumber_add_two_six (m : ℕ) :
    polygonalNumber (m + 2) 6 = 15 * m + 6 := by
  rw [polygonalNumber_def]
  simp only [_root_.Nat.add_sub_cancel]
  ring

private lemma exists_sum_polygonalNumber_tuple5 {m N : ℕ} (hm : 3 ≤ m)
    (c₀ c₁ c₂ c₃ c₄ : ℕ)
    (hval : polygonalNumber (m + 2) c₀ + polygonalNumber (m + 2) c₁ +
      polygonalNumber (m + 2) c₂ + polygonalNumber (m + 2) c₃ +
      polygonalNumber (m + 2) c₄ = N) :
    ∃ x : Fin (m + 2) → ℕ, ∑ i, polygonalNumber (m + 2) (x i) = N := by
  obtain ⟨x, hx⟩ := exists_sum_polygonalNumber_of_le (by omega : 5 ≤ m + 2) ![c₀, c₁, c₂, c₃, c₄]
  refine ⟨x, ?_⟩
  rw [hx, Fin.sum_univ_five]
  exact hval

private lemma exists_sum_polygonalNumber_small_low {m N : ℕ} (hm : 3 ≤ m) (hN : N ≤ 6 * m + 8) :
    ∃ x : Fin (m + 2) → ℕ, ∑ i, polygonalNumber (m + 2) (x i) = N := by
  have hp2 : polygonalNumber (m + 2) 2 = m + 2 := polygonalNumber_two (by omega)
  have h_le : N = 0 ∨ N = 1 ∨ N = 2 ∨ (3 ≤ N ∧ N ≤ m + 1) ∨ N = m + 2 ∨ N = m + 3 ∨
      N = m + 4 ∨ (m + 5 ≤ N ∧ N ≤ 2 * m + 3) ∨ N = 2 * m + 4 ∨ N = 2 * m + 5 ∨ N = 2 * m + 6 ∨
      (2 * m + 7 ≤ N ∧ N ≤ 3 * m + 4) ∨ N = 3 * m + 5 ∨ N = 3 * m + 6 ∨
      (3 * m + 7 ≤ N ∧ N ≤ 4 * m + 5) ∨ N = 4 * m + 6 ∨ (4 * m + 7 ≤ N ∧ N ≤ 5 * m + 6) ∨
      N = 5 * m + 7 ∨ N = 5 * m + 8 ∨ (5 * m + 9 ≤ N ∧ N ≤ 6 * m + 6) ∨
      N = 6 * m + 7 ∨ N = 6 * m + 8 := by omega
  rcases h_le with rfl | rfl | rfl | h | rfl | rfl | rfl | h | rfl | rfl | rfl | h | rfl | rfl |
      h | rfl | h | rfl | rfl | h | rfl | rfl
  · exact exists_sum_polygonalNumber_tuple5 hm 0 0 0 0 0 (by simp)
  · exact exists_sum_polygonalNumber_tuple5 hm 1 0 0 0 0 (by simp)
  · exact exists_sum_polygonalNumber_tuple5 hm 1 1 0 0 0 (by simp)
  · obtain ⟨x, hx⟩ := exists_sum_polygonalNumber_of_odd_pair_add (m := m) (a := 3) (b := 3)
      (r := N - 3) hm (by decide) (by decide) (by decide) (by decide) (by omega)
    exact ⟨x, by omega⟩
  · exact exists_sum_polygonalNumber_tuple5 hm 2 0 0 0 0 (by simp [hp2])
  · exact exists_sum_polygonalNumber_tuple5 hm 2 1 0 0 0 (by simp [hp2])
  · exact exists_sum_polygonalNumber_tuple5 hm 2 1 1 0 0 (by simp [hp2])
  · obtain ⟨x, hx⟩ := exists_sum_polygonalNumber_of_odd_pair_add (m := m) (a := 7) (b := 5)
      (r := N - (m + 5)) hm (by decide) (by decide) (by decide) (by decide) (by omega)
    exact ⟨x, by omega⟩
  · exact exists_sum_polygonalNumber_tuple5 hm 2 2 0 0 0 (by simp [hp2]; omega)
  · exact exists_sum_polygonalNumber_tuple5 hm 2 2 1 0 0 (by simp [hp2]; omega)
  · exact exists_sum_polygonalNumber_tuple5 hm 2 2 1 1 0 (by simp [hp2]; omega)
  · obtain ⟨x, hx⟩ := exists_sum_polygonalNumber_of_odd_pair_add_succ (m := m) (a := 7) (b := 5)
      (r := N - (2 * m + 7)) hm (by decide) (by decide) (by decide) (by decide) (by omega)
    exact ⟨x, by omega⟩
  · exact exists_sum_polygonalNumber_tuple5 hm 3 1 1 0 0
      (by simp [polygonalNumber_add_two_three])
  · exact exists_sum_polygonalNumber_tuple5 hm 3 1 1 1 0
      (by simp [polygonalNumber_add_two_three])
  · obtain ⟨x, hx⟩ := exists_sum_polygonalNumber_of_odd_pair_add (m := m) (a := 13) (b := 7)
      (r := N - (3 * m + 7)) hm (by decide) (by decide) (by decide) (by decide) (by omega)
    exact ⟨x, by omega⟩
  · exact exists_sum_polygonalNumber_tuple5 hm 3 2 1 0 0
      (by simp [polygonalNumber_add_two_three, hp2]; omega)
  · exact exists_sum_polygonalNumber_of_block 7 3 4 hm (by decide)
      (by decide) (by decide) (by omega) (by omega)
  · exact exists_sum_polygonalNumber_tuple5 hm 3 2 2 0 0
      (by simp [polygonalNumber_add_two_three, hp2]; omega)
  · exact exists_sum_polygonalNumber_tuple5 hm 3 2 2 1 0
      (by simp [polygonalNumber_add_two_three, hp2]; omega)
  · obtain ⟨x, hx⟩ := exists_sum_polygonalNumber_of_odd_pair_add_succ (m := m) (a := 15) (b := 7)
      (r := N - (5 * m + 9)) hm (by decide) (by decide) (by decide) (by decide) (by omega)
    exact ⟨x, by omega⟩
  · exact exists_sum_polygonalNumber_tuple5 hm 4 1 1 1 0
      (by simp [polygonalNumber_add_two_four])
  · exact exists_sum_polygonalNumber_tuple5 hm 4 1 1 1 1
      (by simp [polygonalNumber_add_two_four])

private lemma exists_sum_polygonalNumber_small_high {m N : ℕ} (hm : 3 ≤ m)
    (hlo : 6 * m + 9 ≤ N) (hhi : N ≤ 22 * m + 14) :
    ∃ x : Fin (m + 2) → ℕ, ∑ i, polygonalNumber (m + 2) (x i) = N := by
  have hp2 : polygonalNumber (m + 2) 2 = m + 2 := polygonalNumber_two (by omega)
  have h_le : (6 * m + 9 ≤ N ∧ N ≤ 7 * m + 7) ∨ N = 7 * m + 8 ∨
      (7 * m + 9 ≤ N ∧ N ≤ 10 * m + 8) ∨ N = 10 * m + 9 ∨ N = 10 * m + 10 ∨
      (10 * m + 11 ≤ N ∧ N ≤ 11 * m + 9) ∨ N = 11 * m + 10 ∨
      (11 * m + 11 ≤ N ∧ N ≤ 15 * m + 10) ∨ N = 15 * m + 11 ∨ N = 15 * m + 12 ∨
      (15 * m + 13 ≤ N ∧ N ≤ 16 * m + 11) ∨ N = 16 * m + 12 ∨
      (16 * m + 13 ≤ N ∧ N ≤ 22 * m + 12) ∨ N = 22 * m + 13 ∨ N = 22 * m + 14 := by omega
  rcases h_le with h | rfl | h | rfl | rfl | h | rfl | h | rfl | rfl | h | rfl | h | rfl | rfl
  · obtain ⟨x, hx⟩ := exists_sum_polygonalNumber_of_odd_pair_add (m := m) (a := 21) (b := 9)
      (r := N - (6 * m + 9)) hm (by decide) (by decide) (by decide) (by decide) (by omega)
    exact ⟨x, by omega⟩
  · exact exists_sum_polygonalNumber_tuple5 hm 3 3 2 0 0
      (by simp [polygonalNumber_add_two_three, hp2]; omega)
  · exact exists_sum_polygonalNumber_of_block 9 6 9 hm (by decide)
      (by decide) (by decide) (by omega) (by omega)
  · exact exists_sum_polygonalNumber_tuple5 hm 5 1 1 1 1
      (by simp [polygonalNumber_add_two_five])
  · exact exists_sum_polygonalNumber_tuple5 hm 4 3 2 1 0
      (by simp [polygonalNumber_add_two_four, polygonalNumber_add_two_three, hp2]; omega)
  · obtain ⟨x, hx⟩ := exists_sum_polygonalNumber_of_odd_pair_add (m := m) (a := 31) (b := 11)
      (r := N - (10 * m + 11)) hm (by decide) (by decide) (by decide) (by decide) (by omega)
    exact ⟨x, by omega⟩
  · exact exists_sum_polygonalNumber_tuple5 hm 5 2 1 1 1
      (by simp [polygonalNumber_add_two_five, hp2]; omega)
  · exact exists_sum_polygonalNumber_of_block 11 10 14 hm (by decide)
      (by decide) (by decide) (by omega) (by omega)
  · by_cases hm3 : m = 3
    · subst hm3
      exact exists_sum_polygonalNumber_tuple5 (by decide) 6 2 0 0 0
        (by simp [polygonalNumber_add_two_six, polygonalNumber_two])
    · have hm4 : 4 ≤ m := by omega
      obtain ⟨x, hx⟩ := exists_sum_polygonalNumber_of_le (by omega : 6 ≤ m + 2) ![6, 1, 1, 1, 1, 1]
      refine ⟨x, ?_⟩
      rw [hx, Fin.sum_univ_six]
      simp [polygonalNumber_add_two_six]
  · exact exists_sum_polygonalNumber_tuple5 hm 4 4 3 1 0
      (by simp [polygonalNumber_add_two_four, polygonalNumber_add_two_three]; omega)
  · obtain ⟨x, hx⟩ := exists_sum_polygonalNumber_of_odd_pair_add (m := m) (a := 43) (b := 13)
      (r := N - (15 * m + 13)) hm (by decide) (by decide) (by decide) (by decide) (by omega)
    exact ⟨x, by omega⟩
  · exact exists_sum_polygonalNumber_tuple5 hm 5 4 1 1 1
      (by simp [polygonalNumber_add_two_five, polygonalNumber_add_two_four]; omega)
  · exact exists_sum_polygonalNumber_of_block 13 15 21 hm (by decide)
      (by decide) (by decide) (by omega) (by omega)
  · obtain ⟨x, hx⟩ := exists_sum_polygonalNumber_of_odd_pair_add (m := m) (a := 57) (b := 15)
      (r := m - 2) hm (by decide) (by decide) (by decide) (by decide) (le_refl _)
    exact ⟨x, by omega⟩
  · exact exists_sum_polygonalNumber_tuple5 hm 6 4 2 1 1
      (by simp [polygonalNumber_add_two_six, polygonalNumber_add_two_four, hp2]; omega)

private def kMin (b : ℕ) : ℕ := ((b ^ 2 + 3) / 4 - b) / 2

private def kMax (b : ℕ) : ℕ := (b ^ 2 / 3 - b) / 2

private lemma kMin_spec {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) :
    4 * (b + 2 * kMin b) = b ^ 2 + 3 := by
  have hb8 : b ^ 2 % 8 = 1 := odd_sq_mod_eight hb
  have h4 : 4 * ((b ^ 2 + 3) / 4) = b ^ 2 + 3 := by omega
  have hodd_q : ((b ^ 2 + 3) / 4) % 2 = 1 := by omega
  have hb_mod2 : b % 2 = 1 := _root_.Nat.odd_iff.mp hb
  have hb_le : b ≤ (b ^ 2 + 3) / 4 := by
    have h4b : 4 * b ≤ b ^ 2 + 3 := by nlinarith only [hb3]
    omega
  dsimp only [kMin]
  omega

private lemma kMax_spec {b : ℕ} (hb3 : 3 ≤ b) :
    b ^ 2 - 5 ≤ 3 * (b + 2 * kMax b) ∧ 3 * (b + 2 * kMax b) ≤ b ^ 2 := by
  have hb_le : b ≤ b ^ 2 / 3 := by
    have : 3 * b ≤ b ^ 2 := by nlinarith only [hb3]
    omega
  dsimp only [kMax]
  omega

private lemma exists_sum_polygonalNumber_large {m N : ℕ} (hm : 3 ≤ m) (hN : 22 * m + 15 ≤ N) :
    ∃ x : Fin (m + 2) → ℕ, ∑ i, polygonalNumber (m + 2) (x i) = N := by
  classical
  let P : ℕ → Prop := fun b ↦ 15 ≤ b ∧ Odd b ∧ (kMin b + 1) * m + b ≤ N
  let S : Finset ℕ := (Finset.range (N + 1)).filter P
  have hkMin15 : kMin 15 = 21 := by decide
  have h15_le_N : 15 ≤ N := by omega
  have h15_mem : 15 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by omega, by decide, by rw [hkMin15]; exact hN⟩
  have hS_ne : S.Nonempty := ⟨15, h15_mem⟩
  set b : ℕ := S.max' hS_ne
  have hb_mem : b ∈ S := Finset.max'_mem S hS_ne
  have hb_15 : 15 ≤ b := (Finset.mem_filter.mp hb_mem).2.1
  have hb_odd : Odd b := (Finset.mem_filter.mp hb_mem).2.2.1
  have hb_lo : (kMin b + 1) * m + b ≤ N := (Finset.mem_filter.mp hb_mem).2.2.2
  have hb2_odd : Odd (b + 2) := by rw [_root_.Nat.odd_iff] at hb_odd ⊢; omega
  have hN_lt_next : N < (kMin (b + 2) + 1) * m + (b + 2) := by
    by_contra hge
    have hle : (kMin (b + 2) + 1) * m + (b + 2) ≤ N := by omega
    have hb2_le_N : b + 2 ≤ N := by omega
    have hb2_mem : b + 2 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hb2_odd, hle⟩
    have := Finset.le_max' S (b + 2) hb2_mem
    omega
  have hkMin_b : 4 * (b + 2 * kMin b) = b ^ 2 + 3 := kMin_spec hb_odd (by omega)
  have hkMin_b2 : 4 * (b + 2 + 2 * kMin (b + 2)) = (b + 2) ^ 2 + 3 :=
    kMin_spec hb2_odd (by omega)
  have hkMax_b := kMax_spec (by omega : 3 ≤ b)
  have hb225 : 225 ≤ b ^ 2 := by
    have : 15 ^ 2 ≤ b ^ 2 := _root_.Nat.pow_le_pow_left hb_15 2
    linarith only [this]
  have hk_step : kMin (b + 2) + 1 ≤ kMax b := by
    have _h12_min2 : 12 * (b + 2 + 2 * kMin (b + 2)) = 3 * (b + 2) ^ 2 + 9 := by omega
    have h12_max : 4 * b ^ 2 - 20 ≤ 12 * (b + 2 * kMax b) := by omega
    have hgap : 3 * (b + 2) ^ 2 + 9 ≤ 4 * b ^ 2 - 20 := by
      have hgap_z : 3 * ((b : ℤ) + 2) ^ 2 + 9 ≤ 4 * (b : ℤ) ^ 2 - 20 := by
        have hb15_z : (15 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb_15
        nlinarith only [hb15_z]
      have h20 : 20 ≤ 4 * b ^ 2 := by omega
      zify [h20]
      exact hgap_z
    omega
  have hN_hi : N ≤ (kMax b + 1) * m + b - 1 := by
    have hmul : (kMin (b + 2) + 1) * m ≤ kMax b * m := _root_.Nat.mul_le_mul_right m hk_step
    have hkm : kMax b * m + m = (kMax b + 1) * m := by ring
    omega
  exact exists_sum_polygonalNumber_of_block b (kMin b) (kMax b) hm hb_odd
    (by omega) hkMax_b.2 hb_lo hN_hi

/-- **Fermat–Cauchy polygonal number theorem**: for every $k \ge 3$, every natural number
$n \in \mathbb{N}$ is a sum of $k$ ordinary $k$-gonal numbers. -/
theorem exists_sum_polygonalNumber_of_ge_three {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    ∃ x : Fin k → ℕ, ∑ i, polygonalNumber k (x i) = n := by
  rcases (by omega : k = 3 ∨ k = 4 ∨ 5 ≤ k) with rfl | rfl | hk5
  · obtain ⟨x₁, x₂, x₃, hx⟩ := exists_sum_three_polygonalNumber_three n
    refine ⟨![x₁, x₂, x₃], ?_⟩
    rw [Fin.sum_univ_three]
    exact hx
  · obtain ⟨a, b, c, d, h⟩ := _root_.Nat.sum_four_squares n
    refine ⟨![a, b, c, d], ?_⟩
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      polygonalNumber_four_left]
    exact h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
    have hm : 3 ≤ m := by omega
    rcases le_or_gt n (6 * m + 8) with h1 | h1
    · exact exists_sum_polygonalNumber_small_low hm h1
    · rcases le_or_gt n (22 * m + 14) with h2 | h2
      · exact exists_sum_polygonalNumber_small_high hm (by omega) h2
      · exact exists_sum_polygonalNumber_large hm (by omega)

/-- **Optimality of the Fermat–Cauchy polygonal number theorem**: for every $k \ge 3$, the integer
$2k - 1$ cannot be written as a sum of $k - 1$ ordinary $k$-gonal numbers. -/
theorem not_exists_sum_pred_polygonalNumber_two_mul_sub_one {k : ℕ} (hk : 3 ≤ k) :
    ¬ ∃ x : Fin (k - 1) → ℕ, ∑ i, polygonalNumber k (x i) = 2 * k - 1 := by
  rintro ⟨x, hx⟩
  have hge3 : ∀ t : ℕ, 3 ≤ t → 2 * k ≤ polygonalNumber k t := by
    intro t ht
    rw [polygonalNumber_def]
    have htri : 3 ≤ t * (t - 1) / 2 := by
      have h6 : 6 ≤ t * (t - 1) := by
        cases t with
        | zero => omega
        | succ u =>
          simp only [_root_.Nat.add_sub_cancel]
          have hu : 2 ≤ u := by omega
          nlinarith only [hu]
      omega
    have hmul : (k - 2) * 3 ≤ (k - 2) * (t * (t - 1) / 2) := _root_.Nat.mul_le_mul_left (k - 2) htri
    omega
  have hx_le2 : ∀ i : Fin (k - 1), x i ≤ 2 := by
    intro i
    by_contra hlt
    have h3 : 3 ≤ x i := by omega
    have hsingle : polygonalNumber k (x i) ≤ 2 * k - 1 := by
      rw [← hx]
      exact Finset.single_le_sum (f := fun j ↦ polygonalNumber k (x j))
        (fun _ _ ↦ _root_.Nat.zero_le _) (Finset.mem_univ i)
    have hlb := hge3 (x i) h3
    omega
  have hp_le1 : ∀ {t : ℕ}, t ≤ 1 → polygonalNumber k t ≤ 1 := by
    intro t ht
    interval_cases t <;> simp
  have hk2 : 2 ≤ k := by omega
  by_cases h2 : ∃ i₀ : Fin (k - 1), x i₀ = 2
  · obtain ⟨i₀, hi₀⟩ := h2
    have hne2 : ∀ i : Fin (k - 1), i ≠ i₀ → x i ≤ 1 := by
      intro i hne
      have hi_le := hx_le2 i
      by_contra hgt1
      have hi2 : x i = 2 := by omega
      have hpair : polygonalNumber k (x i₀) + polygonalNumber k (x i) ≤
          ∑ j : Fin (k - 1), polygonalNumber k (x j) := by
        have hsub : ({i₀, i} : Finset (Fin (k - 1))) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_sub := Finset.sum_le_sum_of_subset hsub (f := fun j ↦ polygonalNumber k (x j))
        rwa [Finset.sum_pair hne.symm] at hsum_sub
      rw [hx, hi₀, hi2, polygonalNumber_two hk2] at hpair
      omega
    have hsum_erase : ∑ j : Fin (k - 1), polygonalNumber k (x j) =
        polygonalNumber k (x i₀) +
          ∑ j ∈ Finset.univ.erase i₀, polygonalNumber k (x j) :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ polygonalNumber k (x j))
        (Finset.mem_univ i₀)).symm
    have hrem_le : ∑ j ∈ Finset.univ.erase i₀, polygonalNumber k (x j) ≤
        ∑ _j ∈ Finset.univ.erase i₀, 1 :=
      Finset.sum_le_sum fun j hj ↦ hp_le1 (hne2 j (Finset.ne_of_mem_erase hj))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hrem_le
    have hcard : (Finset.univ.erase i₀ : Finset (Fin (k - 1))).card = k - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
      omega
    rw [hx, hi₀, polygonalNumber_two hk2] at hsum_erase
    omega
  · push Not at h2
    have hle1 : ∀ i : Fin (k - 1), polygonalNumber k (x i) ≤ 1 := fun i ↦
      hp_le1 (by have := hx_le2 i; have := h2 i; omega)
    have hsum_le : ∑ i : Fin (k - 1), polygonalNumber k (x i) ≤ ∑ _i : Fin (k - 1), 1 :=
      Finset.sum_le_sum fun i _ ↦ hle1 i
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_fin] at hsum_le
    rw [hx] at hsum_le
    omega

end FermatCauchyPolygonalTheorem

end PaperLib.Nat
