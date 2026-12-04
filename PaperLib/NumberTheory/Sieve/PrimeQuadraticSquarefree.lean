module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Set.Finite.Basic

import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
import PaperLib.NumberTheory.Sieve.PellSquarefree
import PaperLib.NumberTheory.Sieve.ProgressionAsymptotic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.SpecialFunctions.LogIntegral

/-!
# Negative-Constant Pell Gaps and Prime-Quadratic Squarefree Values

This module develops the negative-constant Brahmagupta--Pell determinant method and applies it
to prove the infinitude of squarefree values of the simplest-cubic quadratic factor $n^2 + 3n + 9$
and the Estermann-type prime-quadratic families $4p^2 \pm 27$:

* the negative-constant Brahmagupta--Pell determinant invariants `Int.pellDetASub` and
  `Int.pellDetBSub`, norm identity `Int.pellDetASub_sq_sub_mul_pellDetBSub_sq`, and the
  Nagel--Erdős gap inequality $y_1 < d(x_2 - x_1)$ (`Int.lt_mul_sub_of_sq_sub_eq`) for positive
  solutions to $x^2 - d = r y^2$ ($d, r \ge 1$);
* local modulo-$p^2$ root counts for $(u k + v)^2 - d$ (`Int.card_filter_dvd_sq_sub_le`),
  interval reciprocal-square floor sums on $(a, b]$ (`Nat.sum_Ioc_div_sq_le`), and the
  negative-constant Pell large-square sieve bound (`Nat.card_filter_exists_large_sq_dvd_sub_le`);
* the infinitude of natural numbers $n$ coprime to $3$ with $n^2 + 3n + 9$ squarefree
  (`Int.exists_ge_squarefree_sq_add_three_mul_add_nine`,
  `Int.infinite_nat_squarefree_sq_add_three_mul_add_nine`);
* the Estermann-type sieve theorem establishing the infinitude of primes $p$ such that
  $4p^2 - 27$ is squarefree (`Nat.exists_ge_prime_squarefree_four_mul_sq_sub_twentySeven`,
  `Nat.infinite_prime_squarefree_four_mul_sq_sub_twentySeven`) and such that $4p^2 + 27$ is
  squarefree (`Nat.exists_ge_prime_squarefree_four_mul_sq_add_twentySeven`,
  `Nat.infinite_prime_squarefree_four_mul_sq_add_twentySeven`).

## Main declarations

- `Int.pellDetASub`, `Int.pellDetASub_apply`, `Int.pellDetBSub`, `Int.pellDetBSub_apply`,
  `Int.pellDetASub_sq_sub_mul_pellDetBSub_sq`, `Int.one_le_pellDetBSub_of_sq_sub_eq`,
  `Int.add_one_le_pellDetASub_of_sq_sub_eq`, `Int.lt_mul_sub_of_sq_sub_eq`,
  `Int.exists_pell_sq_sub_eq_witness`: negative-constant Brahmagupta--Pell determinants, norm
  identity, Nagel--Erdős gap bound, and active witness.
- `Int.card_filter_dvd_sq_sub_le`, `Nat.sum_Ioc_div_sq_le`,
  `Nat.card_filter_exists_large_sq_dvd_sub_le`: local modulo-$p^2$ root bound, `Ioc` floor tail
  bound, and large-square sieve bound for $(u k + v)^2 - d$.
- `Int.exists_ge_squarefree_sq_add_three_mul_add_nine`,
  `Int.infinite_nat_squarefree_sq_add_three_mul_add_nine`: infinitude of squarefree values of
  $n^2 + 3n + 9$ with $3 \nmid n$.
- `Nat.exists_ge_prime_squarefree_four_mul_sq_sub_twentySeven`,
  `Nat.infinite_prime_squarefree_four_mul_sq_sub_twentySeven`,
  `Nat.exists_ge_prime_squarefree_four_mul_sq_add_twentySeven`,
  `Nat.infinite_prime_squarefree_four_mul_sq_add_twentySeven`: infinitude of primes $p$ with
  $4p^2 - 27$ or $4p^2 + 27$ squarefree.
-/

public section

/-! ### Negative-Constant Brahmagupta–Pell Determinant Gap -/

namespace Int

/-- First negative-constant Brahmagupta--Pell bilinear determinant invariant
$A_r^-(x_1, y_1, x_2, y_2) = x_1 x_2 - r y_1 y_2$. -/
@[expose] def pellDetASub (r x₁ y₁ x₂ y₂ : ℤ) : ℤ := x₁ * x₂ - r * y₁ * y₂

/-- Simp evaluation of `Int.pellDetASub`. -/
@[simp, grind =]
theorem pellDetASub_apply (r x₁ y₁ x₂ y₂ : ℤ) :
    pellDetASub r x₁ y₁ x₂ y₂ = x₁ * x₂ - r * y₁ * y₂ := rfl

/-- Second negative-constant Brahmagupta--Pell bilinear determinant invariant
$B^-(x_1, y_1, x_2, y_2) = x_1 y_2 - x_2 y_1$. -/
@[expose] def pellDetBSub (x₁ y₁ x₂ y₂ : ℤ) : ℤ := x₁ * y₂ - x₂ * y₁

/-- Simp evaluation of `Int.pellDetBSub`. -/
@[simp, grind =]
theorem pellDetBSub_apply (x₁ y₁ x₂ y₂ : ℤ) :
    pellDetBSub x₁ y₁ x₂ y₂ = x₁ * y₂ - x₂ * y₁ := rfl

/-- Negative-constant Brahmagupta--Pell determinant identity: for all
$r, x_1, y_1, x_2, y_2 \in \mathbb{Z}$,
$A_r^-(x_1, y_1, x_2, y_2)^2 - r B^-(x_1, y_1, x_2, y_2)^2 = (x_1^2 - r y_1^2)(x_2^2 - r y_2^2)$. -/
theorem pellDetASub_sq_sub_mul_pellDetBSub_sq (r x₁ y₁ x₂ y₂ : ℤ) :
    (pellDetASub r x₁ y₁ x₂ y₂) ^ 2 - r * (pellDetBSub x₁ y₁ x₂ y₂) ^ 2 =
      (x₁ ^ 2 - r * y₁ ^ 2) * (x₂ ^ 2 - r * y₂ ^ 2) := by
  simp only [pellDetASub_apply, pellDetBSub_apply]
  ring

/-- For integers $d, r, x_1, y_1, x_2, y_2 \in \mathbb{Z}$ with $1 \le d$, $1 \le r$,
$0 < x_1 < x_2$, $0 < y_1$, $0 < y_2$, $x_1^2 - d = r y_1^2$, and $x_2^2 - d = r y_2^2$, the
determinant $B^-(x_1, y_1, x_2, y_2)$ satisfies $1 \le B^-(x_1, y_1, x_2, y_2)$. -/
theorem one_le_pellDetBSub_of_sq_sub_eq {d r x₁ y₁ x₂ y₂ : ℤ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hx₁ : 0 < x₁) (hx : x₁ < x₂) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (h₁ : x₁ ^ 2 - d = r * y₁ ^ 2) (h₂ : x₂ ^ 2 - d = r * y₂ ^ 2) :
    1 ≤ pellDetBSub x₁ y₁ x₂ y₂ := by
  have hid : pellDetBSub x₁ y₁ x₂ y₂ * (r * (x₁ * y₂ + x₂ * y₁)) =
      d * x₂ ^ 2 - d * x₁ ^ 2 := by
    simp only [pellDetBSub_apply]
    linear_combination x₂ ^ 2 * h₁ - x₁ ^ 2 * h₂
  have hsq : x₁ ^ 2 < x₂ ^ 2 := by nlinarith
  have hpos : 0 < d * x₂ ^ 2 - d * x₁ ^ 2 := by nlinarith
  have hsum : 0 < x₁ * y₂ + x₂ * y₁ := by nlinarith
  have hrsum : 0 < r * (x₁ * y₂ + x₂ * y₁) := by nlinarith
  nlinarith

/-- For integers $d, r, x_1, y_1, x_2, y_2 \in \mathbb{Z}$ with $1 \le d$, $1 \le r$,
$0 < x_1 < x_2$, $0 < y_1$, $0 < y_2$, $x_1^2 - d = r y_1^2$, and $x_2^2 - d = r y_2^2$, the
determinant $A_r^-(x_1, y_1, x_2, y_2)$ satisfies $d + 1 \le A_r^-(x_1, y_1, x_2, y_2)$. -/
theorem add_one_le_pellDetASub_of_sq_sub_eq {d r x₁ y₁ x₂ y₂ : ℤ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hx₁ : 0 < x₁) (hx : x₁ < x₂) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (h₁ : x₁ ^ 2 - d = r * y₁ ^ 2) (h₂ : x₂ ^ 2 - d = r * y₂ ^ 2) :
    d + 1 ≤ pellDetASub r x₁ y₁ x₂ y₂ := by
  have hB := one_le_pellDetBSub_of_sq_sub_eq hd hr hx₁ hx hy₁ hy₂ h₁ h₂
  have hidA : y₂ * pellDetASub r x₁ y₁ x₂ y₂ = d * y₁ + x₂ * pellDetBSub x₁ y₁ x₂ y₂ := by
    simp only [pellDetASub_apply, pellDetBSub_apply]
    linear_combination y₁ * h₂
  have hidSq := pellDetASub_sq_sub_mul_pellDetBSub_sq r x₁ y₁ x₂ y₂
  rw [show x₁ ^ 2 - r * y₁ ^ 2 = d by linarith,
    show x₂ ^ 2 - r * y₂ ^ 2 = d by linarith] at hidSq
  have hA_pos : 0 < pellDetASub r x₁ y₁ x₂ y₂ := by nlinarith
  have hB_sq : 1 ≤ r * (pellDetBSub x₁ y₁ x₂ y₂) ^ 2 := by nlinarith
  nlinarith

/-- Negative-constant Nagel--Erdős Pell gap inequality: for integers
$d, r, x_1, y_1, x_2, y_2 \in \mathbb{Z}$ with $1 \le d$, $1 \le r$, $0 < x_1 < x_2$, $0 < y_1$,
$0 < y_2$, $x_1^2 - d = r y_1^2$, and $x_2^2 - d = r y_2^2$, we have $y_1 < d(x_2 - x_1)$. -/
theorem lt_mul_sub_of_sq_sub_eq {d r x₁ y₁ x₂ y₂ : ℤ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hx₁ : 0 < x₁) (hx : x₁ < x₂) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (h₁ : x₁ ^ 2 - d = r * y₁ ^ 2) (h₂ : x₂ ^ 2 - d = r * y₂ ^ 2) :
    y₁ < d * (x₂ - x₁) := by
  have hB := one_le_pellDetBSub_of_sq_sub_eq hd hr hx₁ hx hy₁ hy₂ h₁ h₂
  have hA := add_one_le_pellDetASub_of_sq_sub_eq hd hr hx₁ hx hy₁ hy₂ h₁ h₂
  have hgap : d * (x₂ - x₁) =
      (pellDetASub r x₁ y₁ x₂ y₂ - d) * x₁ + r * pellDetBSub x₁ y₁ x₂ y₂ * y₁ := by
    simp only [pellDetASub_apply, pellDetBSub_apply]
    linear_combination -x₂ * h₁
  have hAx : x₁ ≤ (pellDetASub r x₁ y₁ x₂ y₂ - d) * x₁ := by nlinarith
  have hry_pos : 0 < r * y₁ := by nlinarith
  have hBy : y₁ ≤ r * pellDetBSub x₁ y₁ x₂ y₂ * y₁ := by
    have h1 : r * y₁ ≤ pellDetBSub x₁ y₁ x₂ y₂ * (r * y₁) := by nlinarith
    have h2 : y₁ ≤ r * y₁ := by nlinarith
    linarith [show pellDetBSub x₁ y₁ x₂ y₂ * (r * y₁) =
      r * pellDetBSub x₁ y₁ x₂ y₂ * y₁ by ring]
  nlinarith

/-- Active witness on `ℤ` for the negative-constant Pell gap hypotheses: $(x_1, y_1) = (2, 1)$
and $(x_2, y_2) = (7, 4)$ solve $x^2 - 1 = 3 y^2$ with $1 < 1 \cdot (7 - 2)$. -/
theorem exists_pell_sq_sub_eq_witness :
    ∃ d r x₁ y₁ x₂ y₂ : ℤ,
      1 ≤ d ∧ 1 ≤ r ∧ 0 < x₁ ∧ x₁ < x₂ ∧ 0 < y₁ ∧ 0 < y₂ ∧
        x₁ ^ 2 - d = r * y₁ ^ 2 ∧ x₂ ^ 2 - d = r * y₂ ^ 2 ∧ y₁ < d * (x₂ - x₁) :=
  ⟨1, 3, 2, 1, 7, 4, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-- Local modulo-$p^2$ root-count bound for $(u k + v)^2 - d$: for integers
$u, v, d \in \mathbb{Z}$, a natural number $M \in \mathbb{N}$, and an odd prime $p$ dividing
neither $u$ nor $d$, at most $2(\lfloor M / p^2 \rfloor + 1)$ integers $k \in [1, M]$ satisfy
$p^2 \mid ((u k + v)^2 - d)$. -/
theorem card_filter_dvd_sq_sub_le (u v d : ℤ) (M : ℕ) {p : ℕ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) (hpu : ¬ (p : ℤ) ∣ u) (hpd : ¬ (p : ℤ) ∣ d) :
    ((Finset.Icc 1 M).filter (fun k : ℕ ↦
      ((p ^ 2 : ℕ) : ℤ) ∣ ((u * (k : ℤ) + v) ^ 2 - d))).card ≤
      2 * (M / p ^ 2 + 1) := by
  have hnd : ¬ (p : ℤ) ∣ -d := fun h ↦ hpd (dvd_neg.mp h)
  simpa only [sub_eq_add_neg] using Int.card_filter_dvd_sq_add_le u v (-d) M hp hp2 hpu hnd

end Int

namespace Nat

/-- Reciprocal-square floor tail bound on `Finset.Ioc a b`: for natural numbers
$M, a, b \in \mathbb{N}$ with $1 \le a$,
$\sum_{n \in (a, b]} \lfloor M / n^2 \rfloor \le \lfloor M / a \rfloor$. -/
theorem sum_Ioc_div_sq_le (M : ℕ) {a b : ℕ} (ha : 1 ≤ a) :
    ∑ n ∈ Finset.Ioc a b, (M / n ^ 2) ≤ M / a := by
  have h_add : ∀ b : ℕ, (∑ n ∈ Finset.Ioc a b, (M / n ^ 2)) + M / max a b ≤ M / a := by
    intro b
    induction b with
    | zero =>
      have hemp : Finset.Ioc a 0 = ∅ := by
        ext n
        simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, Finset.sum_empty, zero_add, Nat.max_eq_left (by omega)]
    | succ k ih =>
      by_cases hka : k + 1 ≤ a
      · have hemp : Finset.Ioc a (k + 1) = ∅ := by
          ext n
          simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]
          omega
        rw [hemp, Finset.sum_empty, zero_add, Nat.max_eq_left hka]
      · have hak : a ≤ k := by omega
        have hins : Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) := by
          ext n
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          omega
        have hnot : k + 1 ∉ Finset.Ioc a k := by
          simp only [Finset.mem_Ioc]
          omega
        rw [hins, Finset.sum_insert hnot, Nat.max_eq_right (by omega)]
        rw [Nat.max_eq_right hak] at ih
        have hstep := Nat.div_sq_add_div_le_div_sub_one M (n := k + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hstep
        omega
  exact le_trans (Nat.le_add_right _ _) (h_add b)

private lemma div_lt_div_of_sq_sub_eq_mul_sq {u v d P₀ k₁ k₂ r y₁ y₂ : ℕ} (hu : 1 ≤ u)
    (hd : 1 ≤ d) (hP : 1 ≤ P₀) (hr : 1 ≤ r) (hk₁ : 1 ≤ k₁) (hlt : k₁ < k₂)
    (hy₁ : P₀ ≤ y₁) (hy₂ : P₀ ≤ y₂) (hpos₁ : d ≤ (u * k₁ + v) ^ 2)
    (hpos₂ : d ≤ (u * k₂ + v) ^ 2) (h1 : (u * k₁ + v) ^ 2 - d = r * y₁ ^ 2)
    (h2 : (u * k₂ + v) ^ 2 - d = r * y₂ ^ 2) :
    (d * (u * k₁ + v)) / P₀ < (d * (u * k₂ + v)) / P₀ := by
  have hx1_pos : (0 : ℤ) < ((u * k₁ + v : ℕ) : ℤ) := by
    have := Nat.mul_le_mul hu hk₁
    omega
  have hx_lt : ((u * k₁ + v : ℕ) : ℤ) < ((u * k₂ + v : ℕ) : ℤ) := by
    have := Nat.mul_lt_mul_of_pos_left hlt (by omega : 0 < u)
    omega
  have h1_int : ((u * k₁ + v : ℕ) : ℤ) ^ 2 - (d : ℤ) = (r : ℤ) * (y₁ : ℤ) ^ 2 := by
    zify [hpos₁] at h1
    exact h1
  have h2_int : ((u * k₂ + v : ℕ) : ℤ) ^ 2 - (d : ℤ) = (r : ℤ) * (y₂ : ℤ) ^ 2 := by
    zify [hpos₂] at h2
    exact h2
  have hgap := Int.lt_mul_sub_of_sq_sub_eq (d := (d : ℤ)) (r := (r : ℤ))
    (x₁ := ((u * k₁ + v : ℕ) : ℤ)) (y₁ := (y₁ : ℤ))
    (x₂ := ((u * k₂ + v : ℕ) : ℤ)) (y₂ := (y₂ : ℤ))
    (by omega) (by omega) hx1_pos hx_lt (by omega) (by omega) h1_int h2_int
  have hadd_le : d * (u * k₁ + v) + P₀ ≤ d * (u * k₂ + v) := by
    have hy1_int : (P₀ : ℤ) ≤ (y₁ : ℤ) := by exact_mod_cast hy₁
    have hgap' : ((d * (u * k₁ + v) + P₀ : ℕ) : ℤ) ≤ ((d * (u * k₂ + v) : ℕ) : ℤ) := by
      push_cast at hgap ⊢
      linarith
    exact_mod_cast hgap'
  have hdiv := Nat.div_le_div_right (c := P₀) hadd_le
  rw [Nat.add_div_right _ hP] at hdiv
  omega

/-- Negative-constant Pell large-square sieve bound: for natural numbers
$u, v, d, M, P_0 \in \mathbb{N}$ with $1 \le u$, $1 \le d$, $1 \le P_0$, and $d < (u + v)^2$, any
finite subset $S \subseteq [1, M]$ of integers $k$ for which there exists $y \ge P_0$ with
$y^2 \mid ((u k + v)^2 - d)$ has cardinality at most
$\lfloor ((u M + v)^2 - d) / P_0^2 \rfloor \cdot (\lfloor d(u M + v) / P_0 \rfloor + 1)$. -/
theorem card_filter_exists_large_sq_dvd_sub_le {u v d M P₀ : ℕ} (S : Finset ℕ) (hu : 1 ≤ u)
    (hd : 1 ≤ d) (hP : 1 ≤ P₀) (hpos : d < (u * 1 + v) ^ 2)
    (hS : ∀ k ∈ S, k ∈ Finset.Icc 1 M ∧ ∃ y : ℕ, P₀ ≤ y ∧ y ^ 2 ∣ ((u * k + v) ^ 2 - d)) :
    S.card ≤ (((u * M + v) ^ 2 - d) / P₀ ^ 2) * ((d * (u * M + v)) / P₀ + 1) := by
  classical
  set R := ((u * M + v) ^ 2 - d) / P₀ ^ 2
  set Q := (d * (u * M + v)) / P₀
  have hcard : ((Finset.Icc 1 R) ×ˢ (Finset.Icc 0 Q)).card = R * (Q + 1) := by
    rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel_right, Nat.sub_zero]
  rw [← hcard]
  let getY (k : ℕ) : ℕ :=
    if h : ∃ y : ℕ, P₀ ≤ y ∧ y ^ 2 ∣ ((u * k + v) ^ 2 - d) then Classical.choose h else P₀
  let getR (k : ℕ) : ℕ := ((u * k + v) ^ 2 - d) / (getY k) ^ 2
  have hY_spec {k : ℕ} (hk : k ∈ S) : P₀ ≤ getY k ∧ (getY k) ^ 2 ∣ ((u * k + v) ^ 2 - d) := by
    dsimp only [getY]
    rw [dite_eq_left_of_eq_true (eq_true (hS k hk).2)]
    exact Classical.choose_spec (hS k hk).2
  have hk_lt_sq {k : ℕ} (hk : k ∈ S) : d < (u * k + v) ^ 2 := by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (hS k hk).1).1
    have hle : u * 1 + v ≤ u * k + v := Nat.add_le_add_right (Nat.mul_le_mul_left u hk1) v
    exact lt_of_lt_of_le hpos (Nat.pow_le_pow_left hle 2)
  have hR_ge {k : ℕ} (hk : k ∈ S) : 1 ≤ getR k := by
    have hy_pos : 1 ≤ (getY k) ^ 2 := Nat.one_le_pow 2 (getY k) (le_trans hP (hY_spec hk).1)
    have hnum_pos : (getY k) ^ 2 ≤ (u * k + v) ^ 2 - d :=
      Nat.le_of_dvd (Nat.sub_pos_of_lt (hk_lt_sq hk)) (hY_spec hk).2
    exact (Nat.le_div_iff_mul_le hy_pos).mpr (by omega)
  apply Finset.card_le_card_of_injOn (fun k : ℕ ↦ (getR k, (d * (u * k + v)) / P₀))
  · intro k hk
    have hk_mem := Finset.mem_Icc.mp (hS k hk).1
    have huk_le : u * k + v ≤ u * M + v := Nat.add_le_add_right (Nat.mul_le_mul_left u hk_mem.2) v
    have hr_le : getR k ≤ R :=
      le_trans (Nat.div_le_div_left (Nat.pow_le_pow_left (hY_spec hk).1 2)
        (Nat.pow_pos (by omega)))
        (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_left huk_le 2) d))
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨hR_ge hk, hr_le⟩,
      ⟨Nat.zero_le _, Nat.div_le_div_right (Nat.mul_le_mul_left d huk_le)⟩⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    have hk₁_s := Finset.mem_coe.mp hk₁
    have hk₂_s := Finset.mem_coe.mp hk₂
    have hk₁_mem := Finset.mem_Icc.mp (hS k₁ hk₁_s).1
    have hk₂_mem := Finset.mem_Icc.mp (hS k₂ hk₂_s).1
    have hr_eq : getR k₁ = getR k₂ := (Prod.ext_iff.mp heq).1
    have hq_eq : (d * (u * k₁ + v)) / P₀ = (d * (u * k₂ + v)) / P₀ := (Prod.ext_iff.mp heq).2
    have h1_nat : (u * k₁ + v) ^ 2 - d = getR k₁ * (getY k₁) ^ 2 :=
      (Nat.div_mul_cancel (hY_spec hk₁_s).2).symm
    have h2_nat : (u * k₂ + v) ^ 2 - d = getR k₁ * (getY k₂) ^ 2 :=
      hr_eq ▸ (Nat.div_mul_cancel (hY_spec hk₂_s).2).symm
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact False.elim <| (ne_of_lt (div_lt_div_of_sq_sub_eq_mul_sq hu hd hP (hR_ge hk₁_s)
        hk₁_mem.1 hlt (hY_spec hk₁_s).1 (hY_spec hk₂_s).1 (hk_lt_sq hk₁_s).le
        (hk_lt_sq hk₂_s).le h1_nat h2_nat)) hq_eq
    · rfl
    · exact False.elim <| (ne_of_gt (div_lt_div_of_sq_sub_eq_mul_sq hu hd hP (hR_ge hk₁_s)
        hk₂_mem.1 hgt (hY_spec hk₂_s).1 (hY_spec hk₁_s).1 (hk_lt_sq hk₂_s).le
        (hk_lt_sq hk₁_s).le h2_nat h1_nat)) hq_eq

end Nat

/-! ### Simplest-Cubic Quadratic Squarefree Values -/

namespace Int

private lemma four_mul_sq_add_three_mul_add_nine (k : ℤ) :
    4 * (k ^ 2 + 3 * k + 9) = (2 * k + 3) ^ 2 + 27 := by
  ring

private lemma not_two_dvd_sq_add_three_mul_add_nine (k : ℤ) :
    ¬ (2 : ℤ) ∣ (k ^ 2 + 3 * k + 9) := by
  intro hd
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have : (m + m) ^ 2 + 3 * (m + m) + 9 = 2 * (2 * m ^ 2 + 3 * m + 4) + 1 := by ring
    omega
  · have : (2 * m + 1) ^ 2 + 3 * (2 * m + 1) + 9 = 2 * (2 * m ^ 2 + 5 * m + 6) + 1 := by ring
    omega

private lemma not_three_dvd_sq_add_three_mul_add_nine {k : ℤ} (hk : ¬ (3 : ℤ) ∣ k) :
    ¬ (3 : ℤ) ∣ (k ^ 2 + 3 * k + 9) := by
  intro hd
  have hsq : (3 : ℤ) ∣ k ^ 2 := by
    have hdiff : k ^ 2 = (k ^ 2 + 3 * k + 9) - 3 * (k + 3) := by ring
    exact hdiff ▸ dvd_sub hd (dvd_mul_right 3 (k + 3))
  exact hk (Int.Prime.dvd_pow' (by decide : Nat.Prime 3) hsq)

/-- For every $N \in \mathbb{N}$, there exists $n \in \mathbb{N}$ with $N \le n$ and $3 \nmid n$
such that $n^2 + 3n + 9$ is squarefree. -/
theorem exists_ge_squarefree_sq_add_three_mul_add_nine (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ¬ (3 : ℤ) ∣ (n : ℤ) ∧ Squarefree ((n : ℤ) ^ 2 + 3 * (n : ℤ) + 9) := by
  classical
  set N₁ := max N 6000
  have hN₁ : 6000 ≤ N₁ := le_max_right N 6000
  set P₀ := N₁ ^ 4
  set M := N₁ ^ 5
  have hP1 : 1 ≤ P₀ := Nat.one_le_pow 4 N₁ (by omega)
  have hN_le_P : N₁ ≤ P₀ := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (n := N₁) (by omega) (i := 1) (j := 4) (by omega)
  have hP₀ : 5 ≤ P₀ := by
    have : 6000 ≤ P₀ := le_trans hN₁ hN_le_P
    omega
  have hM1 : 1 ≤ M := Nat.one_le_pow 5 N₁ (by omega)
  have hNM : N₁ ≤ M := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (n := N₁) (by omega) (i := 1) (j := 5) (by omega)
  set B₀ := Finset.Icc 1 (N₁ - 1)
  set B₃ := (Finset.Icc 1 M).filter (fun k : ℕ ↦ (3 : ℤ) ∣ (k : ℤ))
  set B₁ := ((Finset.Ico 5 P₀).filter (fun p : ℕ ↦
      Nat.Prime p ∧ p ≠ 2 ∧ ¬ (p : ℤ) ∣ (2 : ℤ) ∧ ¬ (p : ℤ) ∣ (27 : ℤ))).biUnion
      (fun p : ℕ ↦ (Finset.Icc 1 M).filter (fun k : ℕ ↦
        ((p ^ 2 : ℕ) : ℤ) ∣ (((2 : ℤ) * (k : ℤ) + 3) ^ 2 + 27)))
  set B₂ := ((Finset.Icc 1 M).filter (fun k : ℕ ↦
      ¬ (3 : ℤ) ∣ (k : ℤ) ∧ ¬ Squarefree ((k : ℤ) ^ 2 + 3 * (k : ℤ) + 9))) \ B₁
  have hB₀_card : B₀.card ≤ N₁ - 1 := by
    rw [Nat.card_Icc]
    omega
  have hB₃_card : B₃.card ≤ M / 3 := by
    rw [← (show (Finset.Icc 1 (M / 3)).card = M / 3 by rw [Nat.card_Icc]; omega)]
    apply Finset.card_le_card_of_injOn (fun k : ℕ ↦ k / 3)
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
      have hk3 : 3 ∣ k := Int.ofNat_dvd.mp hk.2
      have h3le : 3 ≤ k := Nat.le_of_dvd hk.1.1 hk3
      simp only [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨Nat.div_pos h3le (by decide), Nat.div_le_div_right hk.1.2⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 : 3 ∣ k₁ := Int.ofNat_dvd.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)).2
      have h2 : 3 ∣ k₂ := Int.ofNat_dvd.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)).2
      have := congr_arg (3 * ·) heq
      rwa [Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2] at this
  have hB₁_card : B₁.card ≤ 2 * (M / 4 + P₀) := by
    have h_sum_add : ∑ n ∈ Finset.Ico 5 P₀, (M / n ^ 2 + 1) ≤ M / 4 + P₀ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
      have := Nat.sum_Ico_div_sq_le M hP₀
      omega
    calc B₁.card
      _ ≤ ∑ p ∈ (Finset.Ico 5 P₀).filter (fun p : ℕ ↦
          Nat.Prime p ∧ p ≠ 2 ∧ ¬ (p : ℤ) ∣ (2 : ℤ) ∧ ¬ (p : ℤ) ∣ (27 : ℤ)),
          2 * (M / p ^ 2 + 1) :=
          Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun p hp ↦ by
            rcases (Finset.mem_filter.mp hp).2 with ⟨hp_pr, hp2, hpu, hpc⟩
            exact Int.card_filter_dvd_sq_add_le 2 3 27 M hp_pr hp2 hpu hpc
      _ ≤ ∑ p ∈ Finset.Ico 5 P₀, 2 * (M / p ^ 2 + 1) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ 2 * (M / 4 + P₀) := by
          rw [← Finset.mul_sum]
          exact Nat.mul_le_mul_left 2 h_sum_add
  have hB₂_card :
      B₂.card ≤ (((2 * M + 3) ^ 2 + 27) / P₀ ^ 2) * ((27 * (2 * M + 3)) / P₀ + 1) := by
    apply Nat.card_filter_exists_large_sq_dvd_le B₂ (by omega) (by omega) hP1
    intro k hk
    rw [Finset.mem_sdiff, Finset.mem_filter] at hk
    refine ⟨hk.1.1, ?_⟩
    rcases hk.1.2 with ⟨hk3, hnsqf⟩
    rw [← Int.squarefree_natAbs, Nat.squarefree_iff_prime_squarefree] at hnsqf
    push Not at hnsqf
    rcases hnsqf with ⟨p, hp, hdvd⟩
    have hdvd_int : ((p ^ 2 : ℕ) : ℤ) ∣ ((k : ℤ) ^ 2 + 3 * (k : ℤ) + 9) := by
      rw [sq, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
      simpa only [sq, Int.natAbs_mul] using hdvd
    have hp_dvd : (p : ℤ) ∣ ((k : ℤ) ^ 2 + 3 * (k : ℤ) + 9) :=
      dvd_trans ⟨p, by push_cast; ring⟩ hdvd_int
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact not_two_dvd_sq_add_three_mul_add_nine k hp_dvd
    have hp3 : p ≠ 3 := by
      rintro rfl
      exact not_three_dvd_sq_add_three_mul_add_nine hk3 hp_dvd
    have hp5 : 5 ≤ p := by
      have := hp.two_le
      by_contra hlt
      rcases (show p = 2 ∨ p = 3 ∨ p = 4 by omega) with rfl | rfl | rfl
      · exact hp2 rfl
      · exact hp3 rfl
      · exact absurd hp (by decide)
    have hdvd4 : ((p ^ 2 : ℕ) : ℤ) ∣ ((2 * (k : ℤ) + 3) ^ 2 + 27) := by
      rw [← four_mul_sq_add_three_mul_add_nine]
      exact _root_.dvd_mul_of_dvd_right hdvd_int 4
    have hdvd_nat : p ^ 2 ∣ ((2 * k + 3) ^ 2 + 27) :=
      Int.ofNat_dvd.mp (by push_cast; exact hdvd4)
    refine ⟨p, ?_, hdvd_nat⟩
    by_contra hlt
    push Not at hlt
    have hnd2 : ¬ (p : ℤ) ∣ (2 : ℤ) := by
      intro h2
      have h2_nat : p ∣ 2 := Int.ofNat_dvd.mp (by simpa using h2)
      have := Nat.le_of_dvd (by decide) h2_nat
      omega
    have hnd27 : ¬ (p : ℤ) ∣ (27 : ℤ) := by
      intro h27
      have h27_nat : p ∣ 3 ^ 3 := Int.ofNat_dvd.mp (by simpa using h27)
      have hp_dvd3 := hp.dvd_of_dvd_pow h27_nat
      have := Nat.le_of_dvd (by decide) hp_dvd3
      omega
    exact hk.2 <| Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp5, hlt⟩,
      hp, hp2, hnd2, hnd27⟩,
      Finset.mem_filter.mpr ⟨hk.1.1, by exact_mod_cast hdvd_nat⟩⟩
  have hR_le : ((2 * M + 3) ^ 2 + 27) / P₀ ^ 2 ≤ 10 * N₁ ^ 2 := by
    apply Nat.div_le_of_le_mul
    have h1 : 2 * M + 3 ≤ 3 * M := by omega
    have h2 := Nat.pow_le_pow_left h1 2
    have h3 : (3 * M) ^ 2 + M ^ 2 = P₀ ^ 2 * (10 * N₁ ^ 2) := by
      dsimp only [M, P₀]
      ring
    have h4 : 27 ≤ M ^ 2 := by
      have h27 : 27 ≤ M := by omega
      have h1M := Nat.one_le_pow 2 M hM1
      nlinarith
    omega
  have hQ_le : (27 * (2 * M + 3)) / P₀ + 1 ≤ 82 * N₁ := by
    have : (27 * (2 * M + 3)) / P₀ ≤ 81 * N₁ := by
      apply Nat.div_le_of_le_mul
      have h1 : P₀ * (81 * N₁) = 27 * (3 * M) := by
        dsimp only [M, P₀]
        ring
      have h2 : 2 * M + 3 ≤ 3 * M := by omega
      have h3 := Nat.mul_le_mul_left 27 h2
      omega
    omega
  have hB₂_le : B₂.card ≤ 820 * P₀ := by
    have hmul := Nat.mul_le_mul hR_le hQ_le
    have hN3 : N₁ ^ 3 ≤ P₀ :=
      Nat.pow_le_pow_right (n := N₁) (by omega) (i := 3) (j := 4) (by omega)
    have h820 : 820 * N₁ ^ 3 ≤ 820 * P₀ := Nat.mul_le_mul_left 820 hN3
    have hid : (10 * N₁ ^ 2) * (82 * N₁) = 820 * N₁ ^ 3 := by ring
    omega
  have hunion_card : (B₀ ∪ B₃ ∪ B₁ ∪ B₂).card < (Finset.Icc 1 M).card := by
    have hsub := le_trans (Finset.card_union_le (B₀ ∪ B₃ ∪ B₁) B₂)
      (Nat.add_le_add_right (le_trans (Finset.card_union_le (B₀ ∪ B₃) B₁)
        (Nat.add_le_add_right (Finset.card_union_le B₀ B₃) _)) _)
    rw [Nat.card_Icc]
    have hdiv3 := Nat.div_mul_le_self M 3
    have hdiv4 := Nat.div_mul_le_self M 4
    have hMP : 6000 * P₀ ≤ M :=
      (show M = N₁ * P₀ by dsimp only [M, P₀]; ring) ▸ Nat.mul_le_mul_right P₀ hN₁
    omega
  rcases Finset.exists_mem_notMem_of_card_lt_card hunion_card with ⟨k, hkI, hk_not⟩
  simp only [Finset.mem_union, not_or] at hk_not
  have hk_ge_N₁ : N₁ ≤ k := by
    have := Finset.mem_Icc.mp hkI
    have : ¬ (1 ≤ k ∧ k ≤ N₁ - 1) := by simpa only [B₀, Finset.mem_Icc] using hk_not.1.1.1
    omega
  have hk3 : ¬ (3 : ℤ) ∣ (k : ℤ) := by
    intro h3
    exact hk_not.1.1.2 (Finset.mem_filter.mpr ⟨hkI, h3⟩)
  refine ⟨k, le_trans (le_max_left N 6000) hk_ge_N₁, hk3, by_contra fun hnsqf ↦ ?_⟩
  have hk_filt : k ∈ (Finset.Icc 1 M).filter (fun k : ℕ ↦
      ¬ (3 : ℤ) ∣ (k : ℤ) ∧ ¬ Squarefree ((k : ℤ) ^ 2 + 3 * (k : ℤ) + 9)) :=
    Finset.mem_filter.mpr ⟨hkI, hk3, hnsqf⟩
  exact if hkB₁ : k ∈ B₁ then hk_not.1.2 hkB₁
    else hk_not.2 (Finset.mem_sdiff.mpr ⟨hk_filt, hkB₁⟩)

/-- Infinitude of natural numbers $n$ with $3 \nmid n$ and $n^2 + 3n + 9$ squarefree. -/
theorem infinite_nat_squarefree_sq_add_three_mul_add_nine :
    {n : ℕ | ¬ (3 : ℤ) ∣ (n : ℤ) ∧ Squarefree ((n : ℤ) ^ 2 + 3 * (n : ℤ) + 9)}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro m
  rcases exists_ge_squarefree_sq_add_three_mul_add_nine (m + 1) with ⟨n, hmn, hn3, hsqf⟩
  exact ⟨n, ⟨hn3, hsqf⟩, by omega⟩

end Int

/-! ### Estermann-Type Squarefree Values of $4p^2 \pm 27$ at Primes -/

namespace Nat

private def estermannPrimes : Finset ℕ := (Finset.Icc 2 600).filter Nat.Prime

private lemma mem_estermannPrimes_iff {q : ℕ} :
    q ∈ estermannPrimes ↔ 2 ≤ q ∧ q ≤ 600 ∧ q.Prime := by
  rw [estermannPrimes, Finset.mem_filter, Finset.mem_Icc, and_assoc]

private def estermannMod : ℕ := ∏ q ∈ estermannPrimes, q ^ 2

private lemma one_le_estermannMod : 1 ≤ estermannMod := by
  unfold estermannMod
  refine Nat.succ_le_of_lt (Finset.prod_pos fun q hq ↦ ?_)
  have hq2 := (mem_estermannPrimes_iff.mp hq).1
  exact Nat.pow_pos (by omega)

private lemma prime_sq_dvd_estermannMod_of_le {r : ℕ} (hr : r.Prime) (hrle : r ≤ 600) :
    r ^ 2 ∣ estermannMod := by
  unfold estermannMod
  exact Finset.dvd_prod_of_mem (fun q : ℕ ↦ q ^ 2)
    (mem_estermannPrimes_iff.mpr ⟨hr.two_le, hrle, hr⟩)

private lemma four_dvd_estermannMod : 4 ∣ estermannMod :=
  prime_sq_dvd_estermannMod_of_le Nat.prime_two (by decide)

private lemma prime_dvd_finset_prod {α : Type*} {s : Finset α} {f : α → ℕ} {r : ℕ}
    (hr : r.Prime) (hd : r ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, r ∣ f x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty] at hd
    exact False.elim (hr.not_dvd_one hd)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hd
    rcases hr.dvd_mul.mp hd with ha' | hs'
    · exact ⟨a, Finset.mem_insert_self a s, ha'⟩
    · rcases ih hs' with ⟨x, hx, hrx⟩
      exact ⟨x, Finset.mem_insert_of_mem hx, hrx⟩

private lemma coprime_estermannMod_of_prime_gt {r : ℕ} (hr : r.Prime) (hrgt : 600 < r) :
    r.Coprime estermannMod := by
  rw [hr.coprime_iff_not_dvd]
  intro hdvd
  unfold estermannMod at hdvd
  rcases prime_dvd_finset_prod hr hdvd with ⟨q, hq, hrq⟩
  have hqm := mem_estermannPrimes_iff.mp hq
  have hrq1 : r ∣ q := hr.dvd_of_dvd_pow hrq
  have := Nat.le_of_dvd (by omega) hrq1
  omega

private lemma three_le_of_prime_of_modEq {Q p : ℕ} (h4Q : 4 ∣ Q) (hp : p.Prime)
    (hmod : (p : ℤ) ≡ 1 [ZMOD (Q : ℤ)]) : 3 ≤ p := by
  have h2Q : (2 : ℤ) ∣ (Q : ℤ) := Int.ofNat_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h4Q)
  have hQ_sub : (Q : ℤ) ∣ (p : ℤ) - 1 := by
    simpa only [neg_sub] using dvd_neg.mpr (Int.modEq_iff_dvd.mp hmod)
  have h2dvd : (2 : ℤ) ∣ (p : ℤ) - 1 := dvd_trans h2Q hQ_sub
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  have := hp.two_le
  omega

private lemma not_prime_sq_dvd_four_sq_add_of_le {Q p r : ℕ} {c : ℤ}
    (hrQ_nat : r ^ 2 ∣ Q) (hc : c = 27 ∨ c = -27)
    (hmod : (p : ℤ) ≡ 1 [ZMOD (Q : ℤ)]) (hr : r.Prime) :
    ¬ ((r ^ 2 : ℕ) : ℤ) ∣ (4 * (p : ℤ) ^ 2 + c) := by
  intro hdvd
  have hrQ : ((r ^ 2 : ℕ) : ℤ) ∣ (Q : ℤ) := Int.ofNat_dvd.mpr hrQ_nat
  have hQ_sub : (Q : ℤ) ∣ (p : ℤ) - 1 := by
    simpa only [neg_sub] using dvd_neg.mpr (Int.modEq_iff_dvd.mp hmod)
  have hrp : ((r ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) - 1 := dvd_trans hrQ hQ_sub
  have hid : 4 * (p : ℤ) ^ 2 + c = 4 * ((p : ℤ) - 1) * ((p : ℤ) + 1) + (4 + c) := by ring
  have h4p : ((r ^ 2 : ℕ) : ℤ) ∣ 4 * ((p : ℤ) - 1) * ((p : ℤ) + 1) := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hrp ((p : ℤ) + 1)) 4
  have h4c : ((r ^ 2 : ℕ) : ℤ) ∣ 4 + c := (dvd_add_right h4p).mp (hid ▸ hdvd)
  have hnat : r ^ 2 ∣ (4 + c).natAbs := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at h4c
    exact h4c
  have hle31 : r ^ 2 ≤ 31 := by
    rcases hc with rfl | rfl
    · exact Nat.le_of_dvd (by decide) hnat
    · exact le_trans (Nat.le_of_dvd (by decide) hnat) (by decide)
  have hr5 : r ≤ 5 := by nlinarith
  have := hr.two_le
  rcases (show r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 by omega) with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl <;> exact absurd hnat (by decide)

private lemma main_term_lower_bound (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ T₀ : ℕ, 100 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T →
      (3 / (4 * (Q.totient : ℝ))) * ((T : ℝ) ^ 20 / Real.log ((T : ℝ) ^ 20)) ≤
        (Nat.primeCountingMod ((T : ℝ) ^ 20) Q 1 : ℝ) := by
  obtain ⟨c₃, hc₃_pos, hsw⟩ := Nat.exists_abs_primeCountingMod_sub_logIntegral_le
  obtain ⟨C, hC_pos, hbd⟩ := hsw 1 zero_lt_one
  have htot_pos : (0 : ℝ) < (Q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hQ)
  let L₁ : ℝ := max (Q : ℝ) (8 * (Q.totient : ℝ) * (24 * C / c₃ ^ 4))
  refine ⟨max 100 ⌈Real.exp L₁⌉₊, le_max_left 100 _, fun T hT ↦ ?_⟩
  have hT100 : 100 ≤ T := le_trans (le_max_left 100 _) hT
  have hT_exp : Real.exp L₁ ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right 100 _) hT))
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hL₁_logT : L₁ ≤ Real.log (T : ℝ) := by
    have := Real.log_le_log (Real.exp_pos L₁) hT_exp
    rwa [Real.log_exp] at this
  set X : ℝ := (T : ℝ) ^ 20
  have hX16 : 16 ≤ X := by
    have : (100 : ℝ) ^ 20 ≤ X := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hT100) 20
    linarith [show (16 : ℝ) ≤ (100 : ℝ) ^ 20 by norm_num]
  have hX2 : 2 ≤ X := by linarith
  have hlogX_eq : Real.log X = 20 * Real.log (T : ℝ) := Real.log_pow (T : ℝ) 20
  have hlogT_le_logX : Real.log (T : ℝ) ≤ Real.log X := by
    have h1 : (T : ℝ) ≤ X := by
      have : (T : ℝ) ^ 1 ≤ (T : ℝ) ^ 20 :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ T)) (by decide)
      simpa using this
    exact Real.log_le_log hT_pos h1
  have hlogX_pos : 0 < Real.log X := by
    have : 2 ≤ (T : ℝ) := by exact_mod_cast (by omega : 2 ≤ T)
    have : 0 < Real.log (T : ℝ) := Real.log_pos (by linarith)
    linarith
  have hQ_le : (Q : ℝ) ≤ (Real.log X) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact le_trans (le_max_left _ _) (le_trans hL₁_logT hlogT_le_logX)
  have herr_abs := hbd X hX2 Q hQ hQ_le 1 isCoprime_one_left
  have herr_bd : C * X * Real.exp (-c₃ * Real.sqrt (Real.log X)) ≤
      (1 / (8 * (Q.totient : ℝ))) * (X / Real.log X) := by
    let u : ℝ := c₃ * Real.sqrt (Real.log X)
    have hu_nn : 0 ≤ u := by positivity
    have hu4_le : u ^ 4 / ((4 : ℕ).factorial : ℝ) ≤ Real.exp u :=
      (Finset.single_le_sum (f := fun i : ℕ ↦ u ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by decide : 4 < 5))).trans
        (Real.sum_le_exp_of_nonneg hu_nn 5)
    have hfact4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
    rw [hfact4] at hu4_le
    have hu4_eq : u ^ 4 = c₃ ^ 4 * (Real.log X) ^ 2 := by
      have hsq : (Real.sqrt (Real.log X)) ^ 2 = Real.log X := Real.sq_sqrt hlogX_pos.le
      calc u ^ 4 = c₃ ^ 4 * ((Real.sqrt (Real.log X)) ^ 2) ^ 2 := by dsimp only [u]; ring
        _ = c₃ ^ 4 * (Real.log X) ^ 2 := by rw [hsq]
    have hu_pos : 0 < u := by positivity
    have hexp_neg : Real.exp (-c₃ * Real.sqrt (Real.log X)) ≤
        24 / (c₃ ^ 4 * (Real.log X) ^ 2) := by
      rw [show -c₃ * Real.sqrt (Real.log X) = -u by dsimp only [u]; ring, Real.exp_neg, ← hu4_eq]
      calc (Real.exp u)⁻¹ ≤ (u ^ 4 / 24)⁻¹ := inv_anti₀ (by positivity) hu4_le
        _ = 24 / u ^ 4 := by field_simp
    have hlogX_ge : 8 * (Q.totient : ℝ) * (24 * C / c₃ ^ 4) ≤ Real.log X :=
      le_trans (le_max_right _ _) (le_trans hL₁_logT hlogT_le_logX)
    calc C * X * Real.exp (-c₃ * Real.sqrt (Real.log X))
      _ ≤ C * X * (24 / (c₃ ^ 4 * (Real.log X) ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_neg (by positivity)
      _ = ((24 * C / c₃ ^ 4) * (X / Real.log X)) / Real.log X := by ring
      _ ≤ (1 / (8 * (Q.totient : ℝ))) * (X / Real.log X) := by
          rw [div_le_iff₀ hlogX_pos]
          calc (24 * C / c₃ ^ 4) * (X / Real.log X)
            _ = ((1 / (8 * (Q.totient : ℝ))) * (X / Real.log X)) *
                  (8 * (Q.totient : ℝ) * (24 * C / c₃ ^ 4)) := by field_simp
            _ ≤ ((1 / (8 * (Q.totient : ℝ))) * (X / Real.log X)) * Real.log X := by gcongr
  have hli_le : (7 / (8 * (Q.totient : ℝ))) * (X / Real.log X) ≤
      TauCeti.Real.logIntegral X / (Q.totient : ℝ) := by
    have hli := TauCeti.Real.le_logIntegral hX2
    have h78 : (7 / 8 : ℝ) * X ≤ X - 2 := by linarith
    calc (7 / (8 * (Q.totient : ℝ))) * (X / Real.log X)
      _ = ((7 / 8 : ℝ) * X / Real.log X) / (Q.totient : ℝ) := by ring
      _ ≤ ((X - 2) / Real.log X) / (Q.totient : ℝ) := by gcongr
      _ ≤ TauCeti.Real.logIntegral X / (Q.totient : ℝ) :=
          div_le_div_of_nonneg_right hli htot_pos.le
  have hsub := (abs_sub_le_iff.mp herr_abs).2
  have hcoeff : (7 / (8 * (Q.totient : ℝ))) * (X / Real.log X) -
      (1 / (8 * (Q.totient : ℝ))) * (X / Real.log X) =
      (3 / (4 * (Q.totient : ℝ))) * (X / Real.log X) := by ring
  linarith

private lemma sum_Ioc_inv_sq_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ n ∈ Finset.Ioc a b, (1 / (n : ℝ) ^ 2) ≤ 1 / (a : ℝ) := by
  have h_add : ∀ b : ℕ, (∑ n ∈ Finset.Ioc a b, (1 / (n : ℝ) ^ 2)) +
      1 / ((max a b : ℕ) : ℝ) ≤ 1 / (a : ℝ) := by
    intro b
    induction b with
    | zero =>
      have hemp : Finset.Ioc a 0 = ∅ := by
        ext n
        simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, Finset.sum_empty, zero_add, Nat.max_eq_left (by omega)]
    | succ k ih =>
      by_cases hka : k + 1 ≤ a
      · have hemp : Finset.Ioc a (k + 1) = ∅ := by
          ext n
          simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]
          omega
        rw [hemp, Finset.sum_empty, zero_add, Nat.max_eq_left hka]
      · have hak : a ≤ k := by omega
        have hins : Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) := by
          ext n
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          omega
        have hnot : k + 1 ∉ Finset.Ioc a k := by
          simp only [Finset.mem_Ioc]
          omega
        rw [hins, Finset.sum_insert hnot, Nat.max_eq_right (by omega)]
        rw [Nat.max_eq_right hak] at ih
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hstep : 1 / ((k + 1 : ℕ) : ℝ) ^ 2 + 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / (k : ℝ) := by
          push_cast
          have hmul_pos : 0 < ((k : ℝ) + 1) ^ 2 * (k : ℝ) := by positivity
          rw [← sub_nonneg]
          have hid : 1 / (k : ℝ) - (1 / ((k : ℝ) + 1) ^ 2 + 1 / ((k : ℝ) + 1)) =
              1 / (((k : ℝ) + 1) ^ 2 * (k : ℝ)) := by
            field_simp
            ring
          rw [hid]
          positivity
        linarith
  have hnonneg : (0 : ℝ) ≤ 1 / ((max a b : ℕ) : ℝ) := by positivity
  linarith [h_add b]

private lemma dvd_sub_or_dvd_add_of_prime_sq_dvd_four_sq_add {r : ℕ} {x₁ x₂ c : ℤ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ (r : ℤ) ∣ c)
    (h1 : ((r ^ 2 : ℕ) : ℤ) ∣ 4 * x₁ ^ 2 + c)
    (h2 : ((r ^ 2 : ℕ) : ℤ) ∣ 4 * x₂ ^ 2 + c) :
    ((r ^ 2 : ℕ) : ℤ) ∣ (x₁ - x₂) ∨ ((r ^ 2 : ℕ) : ℤ) ∣ (x₁ + x₂) := by
  have hcop2 : IsCoprime ((r ^ 2 : ℕ) : ℤ) 2 := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact (hr.coprime_iff_not_dvd.mpr fun hd ↦
      hr2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hr.ne_one)).pow_left 2
  have hcop4 : IsCoprime ((r ^ 2 : ℕ) : ℤ) 4 := by
    simpa only [show (4 : ℤ) = 2 ^ 2 by norm_num] using hcop2.pow_right
  have h4mul : ((r ^ 2 : ℕ) : ℤ) ∣ 4 * ((x₁ - x₂) * (x₁ + x₂)) := by
    have hsub := _root_.dvd_sub h1 h2
    rwa [show (4 * x₁ ^ 2 + c) - (4 * x₂ ^ 2 + c) = 4 * ((x₁ - x₂) * (x₁ + x₂)) by ring] at hsub
  have hmul : ((r ^ 2 : ℕ) : ℤ) ∣ (x₁ - x₂) * (x₁ + x₂) := hcop4.dvd_of_dvd_mul_left h4mul
  have hcop_of_nd : ∀ z : ℤ, ¬ (r : ℤ) ∣ z → IsCoprime ((r ^ 2 : ℕ) : ℤ) z := by
    intro z hz
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact (hr.coprime_iff_not_dvd.mpr fun hd ↦ hz (Int.ofNat_dvd_left.mpr hd)).pow_left 2
  by_cases hd1 : (r : ℤ) ∣ (x₁ - x₂)
  · by_cases hd2 : (r : ℤ) ∣ (x₁ + x₂)
    · have h2x : (r : ℤ) ∣ 2 * x₁ :=
        (show 2 * x₁ = (x₁ - x₂) + (x₁ + x₂) by ring) ▸ dvd_add hd1 hd2
      have hcop_r2 : IsCoprime (r : ℤ) 2 := by
        rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, hr.coprime_iff_not_dvd]
        exact fun hd ↦ hr2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hr.ne_one)
      have hx1 : (r : ℤ) ∣ x₁ := hcop_r2.dvd_of_dvd_mul_left h2x
      have hr_dvd1 : (r : ℤ) ∣ 4 * x₁ ^ 2 + c :=
        dvd_trans ⟨r, by push_cast; ring⟩ h1
      have h4x1 : (r : ℤ) ∣ 4 * x₁ ^ 2 :=
        dvd_mul_of_dvd_right (sq x₁ ▸ dvd_mul_of_dvd_left hx1 x₁) 4
      exact False.elim (hrc ((dvd_add_right h4x1).mp hr_dvd1))
    · exact Or.inl ((hcop_of_nd _ hd2).dvd_of_dvd_mul_right hmul)
  · exact Or.inr ((hcop_of_nd _ hd1).dvd_of_dvd_mul_left hmul)

private lemma primeCountingMod_mul_sq_le {Q T r : ℕ} (hQ1 : 1 ≤ Q) (a : ℤ)
    (hT : max Q 100 ≤ T) (hr : r.Prime) (hrlo : 600 < r) (hrhi : r ≤ T ^ 5)
    (hcopQ : r.Coprime Q) :
    (Nat.primeCountingMod ((T : ℝ) ^ 20) (Q * r ^ 2) a : ℝ) ≤
      (72 / (Q.totient : ℝ)) * ((T : ℝ) ^ 20 / Real.log ((T : ℝ) ^ 20)) *
        (1 / (r : ℝ) ^ 2) := by
  have hT100 : 100 ≤ T := le_trans (le_max_right _ _) hT
  have hTQ : Q ≤ T := le_trans (le_max_left _ _) hT
  have hr2_pos : 1 ≤ r ^ 2 := Nat.one_le_pow 2 r hr.pos
  have hq1 : 1 ≤ Q * r ^ 2 := Nat.mul_pos hQ1 hr2_pos
  have hq_lt : ((Q * r ^ 2 : ℕ) : ℝ) < (T : ℝ) ^ 20 := by
    have hq_nat : Q * r ^ 2 ≤ T ^ 11 := by
      calc Q * r ^ 2 ≤ T * (T ^ 5) ^ 2 :=
            Nat.mul_le_mul hTQ (Nat.pow_le_pow_left hrhi 2)
        _ = T ^ 11 := by ring
    have h11_20 : T ^ 11 < T ^ 20 := Nat.pow_lt_pow_right (by omega) (by decide)
    exact_mod_cast lt_of_le_of_lt hq_nat h11_20
  have hbt := Nat.primeCountingMod_le_nine_mul_div hq1 a hq_lt
  have hcop : Q.Coprime (r ^ 2) := hcopQ.symm.pow_right 2
  have htot_eq : ((Q * r ^ 2).totient : ℝ) =
      (Q.totient : ℝ) * ((r * (r - 1) : ℕ) : ℝ) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow hr (by decide : 0 < 2), pow_one]
    push_cast
    rfl
  have hr_tot_ge : (r : ℝ) ^ 2 / 2 ≤ ((r * (r - 1) : ℕ) : ℝ) := by
    have hnat : r ^ 2 ≤ 2 * (r * (r - 1)) := by
      have h1 : r ≤ 2 * (r - 1) := by have := hr.two_le; omega
      rw [sq]
      nlinarith
    have hreal : (r : ℝ) ^ 2 ≤ 2 * ((r * (r - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hlogX_pos : 0 < Real.log ((T : ℝ) ^ 20) := by
    rw [Real.log_pow]
    positivity
  have hlog_div_ge : (1 / 4 : ℝ) * Real.log ((T : ℝ) ^ 20) ≤
      Real.log ((T : ℝ) ^ 20 / ((Q * r ^ 2 : ℕ) : ℝ)) := by
    have hq_real : ((Q * r ^ 2 : ℕ) : ℝ) ≤ (T : ℝ) ^ 11 := by
      have : Q * r ^ 2 ≤ T ^ 11 := by
        calc Q * r ^ 2 ≤ T * (T ^ 5) ^ 2 :=
              Nat.mul_le_mul hTQ (Nat.pow_le_pow_left hrhi 2)
          _ = T ^ 11 := by ring
      exact_mod_cast this
    have hT9_le : (T : ℝ) ^ 9 ≤ (T : ℝ) ^ 20 / ((Q * r ^ 2 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      calc (T : ℝ) ^ 9 * ((Q * r ^ 2 : ℕ) : ℝ)
        _ ≤ (T : ℝ) ^ 9 * (T : ℝ) ^ 11 := mul_le_mul_of_nonneg_left hq_real (by positivity)
        _ = (T : ℝ) ^ 20 := by ring
    have hlog9 : Real.log ((T : ℝ) ^ 9) ≤ Real.log ((T : ℝ) ^ 20 / ((Q * r ^ 2 : ℕ) : ℝ)) :=
      Real.log_le_log (by positivity) hT9_le
    rw [Real.log_pow] at hlog9
    rw [Real.log_pow]
    linarith
  have hQ_tot_pos : (0 : ℝ) < (Q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hQ1)
  have hden_le : (Q.totient : ℝ) * ((r : ℝ) ^ 2 / 2) *
      ((1 / 4 : ℝ) * Real.log ((T : ℝ) ^ 20)) ≤
      ((Q * r ^ 2).totient : ℝ) * Real.log ((T : ℝ) ^ 20 / ((Q * r ^ 2 : ℕ) : ℝ)) := by
    rw [htot_eq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hr_tot_ge hQ_tot_pos.le)
      hlog_div_ge (by positivity) (by positivity)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr.pos
  calc (Nat.primeCountingMod ((T : ℝ) ^ 20) (Q * r ^ 2) a : ℝ)
    _ ≤ 9 * ((T : ℝ) ^ 20 / (((Q * r ^ 2).totient : ℝ) *
        Real.log ((T : ℝ) ^ 20 / ((Q * r ^ 2 : ℕ) : ℝ)))) := hbt
    _ ≤ 9 * ((T : ℝ) ^ 20 / ((Q.totient : ℝ) * ((r : ℝ) ^ 2 / 2) *
        ((1 / 4 : ℝ) * Real.log ((T : ℝ) ^ 20)))) := by
        gcongr
    _ = (72 / (Q.totient : ℝ)) * ((T : ℝ) ^ 20 / Real.log ((T : ℝ) ^ 20)) *
        (1 / (r : ℝ) ^ 2) := by
        field_simp
        ring

private lemma rangeA_prime_card_le {Q T r : ℕ} {c : ℤ} (hQ1 : 1 ≤ Q) (hT : max Q 100 ≤ T)
    (hr : r.Prime) (hrlo : 600 < r) (hrhi : r ≤ T ^ 5) (hcopQ : r.Coprime Q)
    (hc : c = 27 ∨ c = -27) (S : Finset ℕ)
    (hS_spec : ∀ p ∈ S, p ∈ Finset.Icc 1 (T ^ 20) ∧ p.Prime ∧ (p : ℤ) ≡ 1 [ZMOD (Q : ℤ)] ∧
      ((r ^ 2 : ℕ) : ℤ) ∣ 4 * (p : ℤ) ^ 2 + c) :
    (S.card : ℝ) ≤ (144 / (Q.totient : ℝ)) * ((T : ℝ) ^ 20 / Real.log ((T : ℝ) ^ 20)) *
      (1 / (r : ℝ) ^ 2) := by
  classical
  have hT100 : 100 ≤ T := le_trans (le_max_right _ _) hT
  have hlogX_pos : 0 < Real.log ((T : ℝ) ^ 20) := by
    rw [Real.log_pow]
    have : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
    positivity
  have hQ_tot_pos : (0 : ℝ) < (Q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hQ1)
  have hrhs_nn : 0 ≤ (72 / (Q.totient : ℝ)) * ((T : ℝ) ^ 20 / Real.log ((T : ℝ) ^ 20)) *
      (1 / (r : ℝ) ^ 2) := by positivity
  rcases S.eq_empty_or_nonempty with hS | ⟨p₀, hp₀⟩
  · rw [hS, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hp₀_f := hS_spec p₀ hp₀
    let S₁ := S.filter (fun p : ℕ ↦ ((r ^ 2 : ℕ) : ℤ) ∣ ((p : ℤ) - (p₀ : ℤ)))
    let S₂ := S.filter (fun p : ℕ ↦ ((r ^ 2 : ℕ) : ℤ) ∣ ((p : ℤ) + (p₀ : ℤ)))
    have hr2 : r ≠ 2 := by omega
    have hrc : ¬ (r : ℤ) ∣ c := by
      intro hd
      have hnat : r ∣ c.natAbs := by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at hd
        exact hd
      have hle27 : r ≤ 27 := by
        rcases hc with rfl | rfl <;> exact Nat.le_of_dvd (by decide) hnat
      omega
    have hsub : S ⊆ S₁ ∪ S₂ := by
      intro p hp
      have hp_f := hS_spec p hp
      rcases dvd_sub_or_dvd_add_of_prime_sq_dvd_four_sq_add hr hr2 hrc hp_f.2.2.2 hp₀_f.2.2.2 with
        h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
    have hcop_Qr : IsCoprime (Q : ℤ) ((r ^ 2 : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
      exact hcopQ.symm.pow_right 2
    have hmod_mul_card : ∀ (F : Finset ℕ) (a : ℕ),
        (∀ p ∈ F, p ∈ Finset.Icc 1 (T ^ 20) ∧ p.Prime ∧ (p : ℤ) ≡ 1 [ZMOD (Q : ℤ)] ∧
          ((r ^ 2 : ℕ) : ℤ) ∣ ((p : ℤ) - (a : ℤ))) →
        (∀ p ∈ F, a ∈ Finset.Icc 1 (T ^ 20) ∧ (a : ℤ) ≡ 1 [ZMOD (Q : ℤ)]) →
        F.card ≤ Nat.primeCountingMod ((T : ℝ) ^ 20) (Q * r ^ 2) (a : ℤ) := by
      intro F a hF ha
      rw [Nat.primeCountingMod_def,
        show ⌊(T : ℝ) ^ 20⌋₊ = T ^ 20 by exact_mod_cast Nat.floor_natCast (T ^ 20)]
      apply Finset.card_le_card
      intro p hp
      rcases hF p hp with ⟨hpI, hp_pr, hpQ, hpr⟩
      have haQ := (ha p hp).2
      have hQp : (Q : ℤ) ∣ (p : ℤ) - (a : ℤ) := by
        have h1 := Int.modEq_iff_dvd.mp hpQ
        have h2 := Int.modEq_iff_dvd.mp haQ
        have hsub := _root_.dvd_sub h2 h1
        rwa [show (1 - (a : ℤ)) - (1 - (p : ℤ)) = (p : ℤ) - (a : ℤ) by ring] at hsub
      have hQr_dvd : ((Q * r ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) - (a : ℤ) := by
        push_cast
        exact hcop_Qr.mul_dvd hQp hpr
      have hmod_pa : (p : ℤ) ≡ (a : ℤ) [ZMOD ((Q * r ^ 2 : ℕ) : ℤ)] :=
        Int.modEq_iff_dvd.mpr (by simpa only [neg_sub] using dvd_neg.mpr hQr_dvd)
      exact Finset.mem_filter.mpr ⟨hpI, hp_pr, hmod_pa⟩
    have hS₁_le : (S₁.card : ℝ) ≤ (72 / (Q.totient : ℝ)) *
        ((T : ℝ) ^ 20 / Real.log ((T : ℝ) ^ 20)) * (1 / (r : ℝ) ^ 2) := by
      have hle := hmod_mul_card S₁ p₀ (fun p hp ↦ by
        have hp_mem := Finset.mem_filter.mp hp
        have hpS := hS_spec p hp_mem.1
        exact ⟨hpS.1, hpS.2.1, hpS.2.2.1, hp_mem.2⟩) (fun _ _ ↦ ⟨hp₀_f.1, hp₀_f.2.2.1⟩)
      exact le_trans (Nat.cast_le.mpr hle)
        (primeCountingMod_mul_sq_le hQ1 p₀ hT hr hrlo hrhi hcopQ)
    have hS₂_le : (S₂.card : ℝ) ≤ (72 / (Q.totient : ℝ)) *
        ((T : ℝ) ^ 20 / Real.log ((T : ℝ) ^ 20)) * (1 / (r : ℝ) ^ 2) := by
      rcases S₂.eq_empty_or_nonempty with hS₂ | ⟨p₁, hp₁⟩
      · rw [hS₂, Finset.card_empty, Nat.cast_zero]
        exact hrhs_nn
      · have hp₁_mem := Finset.mem_filter.mp hp₁
        have hp₁S := hS_spec p₁ hp₁_mem.1
        have hle := hmod_mul_card S₂ p₁ (fun p hp ↦ by
          have hp_mem := Finset.mem_filter.mp hp
          have hpS := hS_spec p hp_mem.1
          have hsub1 : ((r ^ 2 : ℕ) : ℤ) ∣ ((p : ℤ) - (p₁ : ℤ)) := by
            have hsub := _root_.dvd_sub hp_mem.2 hp₁_mem.2
            rwa [show ((p : ℤ) + (p₀ : ℤ)) - ((p₁ : ℤ) + (p₀ : ℤ)) =
              (p : ℤ) - (p₁ : ℤ) by ring] at hsub
          exact ⟨hpS.1, hpS.2.1, hpS.2.2.1, hsub1⟩) (fun _ _ ↦ ⟨hp₁S.1, hp₁S.2.2.1⟩)
        exact le_trans (Nat.cast_le.mpr hle)
          (primeCountingMod_mul_sq_le hQ1 p₁ hT hr hrlo hrhi hcopQ)
    have hcard_S : S.card ≤ S₁.card + S₂.card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le S₁ S₂)
    have hcard_real : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by exact_mod_cast hcard_S
    have hsum_eq : (72 / (Q.totient : ℝ)) * ((T : ℝ) ^ 20 / Real.log ((T : ℝ) ^ 20)) *
        (1 / (r : ℝ) ^ 2) + (72 / (Q.totient : ℝ)) * ((T : ℝ) ^ 20 / Real.log ((T : ℝ) ^ 20)) *
        (1 / (r : ℝ) ^ 2) = (144 / (Q.totient : ℝ)) *
        ((T : ℝ) ^ 20 / Real.log ((T : ℝ) ^ 20)) * (1 / (r : ℝ) ^ 2) := by ring
    linarith

private lemma rangeB_card_le {Q T : ℕ} {c : ℤ} (hT100 : 100 ≤ T) (hc : c = 27 ∨ c = -27)
    (R_B : Finset ℕ) (hR_B : R_B ⊆ ((Finset.Ioc (T ^ 5) (T ^ 16)).filter Nat.Prime).biUnion
      (fun r : ℕ ↦ (Finset.Icc 1 (T ^ 20)).filter (fun p : ℕ ↦
        p.Prime ∧ (p : ℤ) ≡ 1 [ZMOD (Q : ℤ)] ∧ ((r ^ 2 : ℕ) : ℤ) ∣ 4 * (p : ℤ) ^ 2 + c))) :
    R_B.card ≤ 4 * T ^ 16 := by
  classical
  have hT5_600 : 600 < T ^ 5 := by
    have h2 : 100 ^ 2 ≤ T ^ 2 := Nat.pow_le_pow_left hT100 2
    have h5 : T ^ 2 ≤ T ^ 5 := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 5)
    omega
  have hT5_1 : 1 ≤ T ^ 5 := by omega
  have h_sum_add : ∑ r ∈ Finset.Ioc (T ^ 5) (T ^ 16), (T ^ 20 / r ^ 2 + 1) ≤ 2 * T ^ 16 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc, smul_eq_mul, mul_one]
    have htail := Nat.sum_Ioc_div_sq_le (T ^ 20) (b := T ^ 16) hT5_1
    have hdiv_le : T ^ 20 / T ^ 5 ≤ T ^ 16 := by
      have h15 : T ^ 20 / T ^ 5 = T ^ 15 := by
        rw [show T ^ 20 = T ^ 5 * T ^ 15 by ring, Nat.mul_div_cancel_left _ (by omega)]
      have h16 : T ^ 15 ≤ T ^ 16 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    omega
  calc R_B.card
    _ ≤ (((Finset.Ioc (T ^ 5) (T ^ 16)).filter Nat.Prime).biUnion (fun r : ℕ ↦
          (Finset.Icc 1 (T ^ 20)).filter (fun p : ℕ ↦
            p.Prime ∧ (p : ℤ) ≡ 1 [ZMOD (Q : ℤ)] ∧
              ((r ^ 2 : ℕ) : ℤ) ∣ 4 * (p : ℤ) ^ 2 + c))).card := Finset.card_le_card hR_B
    _ ≤ ∑ r ∈ (Finset.Ioc (T ^ 5) (T ^ 16)).filter Nat.Prime,
        ((Finset.Icc 1 (T ^ 20)).filter (fun p : ℕ ↦
          p.Prime ∧ (p : ℤ) ≡ 1 [ZMOD (Q : ℤ)] ∧
            ((r ^ 2 : ℕ) : ℤ) ∣ 4 * (p : ℤ) ^ 2 + c)).card := Finset.card_biUnion_le
    _ ≤ ∑ r ∈ (Finset.Ioc (T ^ 5) (T ^ 16)).filter Nat.Prime, 2 * (T ^ 20 / r ^ 2 + 1) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr_mem := Finset.mem_filter.mp hr
        have hr_gt : 600 < r := lt_of_lt_of_le hT5_600 (Finset.mem_Ioc.mp hr_mem.1).1.le
        have hr2 : r ≠ 2 := by omega
        have hnd2 : ¬ (r : ℤ) ∣ (2 : ℤ) := by
          intro h
          have hd : r ∣ 2 := Int.ofNat_dvd.mp (by simpa using h)
          have := Nat.le_of_dvd (by decide) hd
          omega
        have hnd27 : ¬ (r : ℤ) ∣ (27 : ℤ) := by
          intro h
          have hd : r ∣ 27 := Int.ofNat_dvd.mp (by simpa using h)
          have := Nat.le_of_dvd (by decide) hd
          omega
        have hsub : (Finset.Icc 1 (T ^ 20)).filter (fun p : ℕ ↦
              p.Prime ∧ (p : ℤ) ≡ 1 [ZMOD (Q : ℤ)] ∧
                ((r ^ 2 : ℕ) : ℤ) ∣ 4 * (p : ℤ) ^ 2 + c) ⊆
            (Finset.Icc 1 (T ^ 20)).filter (fun p : ℕ ↦
              ((r ^ 2 : ℕ) : ℤ) ∣ ((2 : ℤ) * (p : ℤ) + 0) ^ 2 + c) := by
          intro p hp
          have hpf := Finset.mem_filter.mp hp
          refine Finset.mem_filter.mpr ⟨hpf.1, ?_⟩
          simpa only [add_zero, mul_pow, show (2 : ℤ) ^ 2 = 4 by norm_num] using hpf.2.2.2
        refine le_trans (Finset.card_le_card hsub) ?_
        rcases hc with rfl | rfl
        · exact Int.card_filter_dvd_sq_add_le 2 0 27 (T ^ 20) hr_mem.2 hr2 hnd2 hnd27
        · simpa only [← sub_eq_add_neg] using
            Int.card_filter_dvd_sq_sub_le 2 0 27 (T ^ 20) hr_mem.2 hr2 hnd2 hnd27
    _ ≤ ∑ r ∈ Finset.Ioc (T ^ 5) (T ^ 16), 2 * (T ^ 20 / r ^ 2 + 1) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ 4 * T ^ 16 := by
        rw [← Finset.mul_sum]
        exact le_trans (Nat.mul_le_mul_left 2 h_sum_add) (by omega)

private lemma rangeC_card_le {Q T : ℕ} {c : ℤ} (h4Q : 4 ∣ Q) (hT100 : 100 ≤ T)
    (hc : c = 27 ∨ c = -27) (R_C : Finset ℕ)
    (hR_C : ∀ p ∈ R_C, p ∈ Finset.Icc 1 (T ^ 20) ∧ p.Prime ∧ (p : ℤ) ≡ 1 [ZMOD (Q : ℤ)] ∧
      ∃ r : ℕ, r.Prime ∧ T ^ 16 < r ∧ ((r ^ 2 : ℕ) : ℤ) ∣ 4 * (p : ℤ) ^ 2 + c) :
    R_C.card ≤ 820 * T ^ 12 := by
  classical
  set S := R_C.image (fun p : ℕ ↦ p - 2)
  have hcard_eq : R_C.card = S.card := by
    symm
    apply Finset.card_image_of_injOn
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    have h1 := hR_C p₁ (Finset.mem_coe.mp hp₁)
    have h2 := hR_C p₂ (Finset.mem_coe.mp hp₂)
    have hp1_ge := three_le_of_prime_of_modEq h4Q h1.2.1 h1.2.2.1
    have hp2_ge := three_le_of_prime_of_modEq h4Q h2.2.1 h2.2.2.1
    omega
  have hM1 : 1 ≤ T ^ 20 := Nat.one_le_pow 20 T (by omega)
  have hP1 : 1 ≤ T ^ 16 := Nat.one_le_pow 16 T (by omega)
  have hT_le_20 : T ≤ T ^ 20 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ 20)
  have hR_le : ((2 * T ^ 20 + 4) ^ 2 + 27) / (T ^ 16) ^ 2 ≤ 10 * T ^ 8 := by
    apply Nat.div_le_of_le_mul
    have h1 : 2 * T ^ 20 + 4 ≤ 3 * T ^ 20 := by omega
    have h2 := Nat.pow_le_pow_left h1 2
    have h3 : (3 * T ^ 20) ^ 2 + (T ^ 20) ^ 2 = (T ^ 16) ^ 2 * (10 * T ^ 8) := by ring
    have h4 : 27 ≤ (T ^ 20) ^ 2 := by
      have h27 : 27 ≤ T ^ 20 := by omega
      have h1M := Nat.one_le_pow 2 (T ^ 20) hM1
      nlinarith
    omega
  have hQ_le : (27 * (2 * T ^ 20 + 4)) / T ^ 16 + 1 ≤ 82 * T ^ 4 := by
    have hT4_pos : 1 ≤ T ^ 4 := Nat.one_le_pow 4 T (by omega)
    have : (27 * (2 * T ^ 20 + 4)) / T ^ 16 ≤ 81 * T ^ 4 := by
      apply Nat.div_le_of_le_mul
      have h1 : T ^ 16 * (81 * T ^ 4) = 27 * (3 * T ^ 20) := by ring
      have h2 : 2 * T ^ 20 + 4 ≤ 3 * T ^ 20 := by omega
      have h3 := Nat.mul_le_mul_left 27 h2
      omega
    omega
  have hprod_le : (((2 * T ^ 20 + 4) ^ 2 + 27) / (T ^ 16) ^ 2) *
      ((27 * (2 * T ^ 20 + 4)) / T ^ 16 + 1) ≤ 820 * T ^ 12 := by
    have hmul := Nat.mul_le_mul hR_le hQ_le
    have hid : (10 * T ^ 8) * (82 * T ^ 4) = 820 * T ^ 12 := by ring
    omega
  rw [hcard_eq]
  rcases hc with rfl | rfl
  · refine le_trans
      (Nat.card_filter_exists_large_sq_dvd_le S (by omega) (by omega) hP1 ?_) hprod_le
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
    have hpf := hR_C p hp
    have hpI := Finset.mem_Icc.mp hpf.1
    have hp3 := three_le_of_prime_of_modEq h4Q hpf.2.1 hpf.2.2.1
    rcases hpf.2.2.2 with ⟨r, _, hr_gt, hdvd⟩
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, r, hr_gt.le, ?_⟩
    have hdvd' : ((r ^ 2 : ℕ) : ℤ) ∣ (((2 * (p - 2) + 4 : ℕ) : ℤ) ^ 2 + 27) := by
      have hid : ((2 * (p - 2) + 4 : ℕ) : ℤ) = 2 * (p : ℤ) := by omega
      rw [hid]
      simpa only [mul_pow, show (2 : ℤ) ^ 2 = 4 by norm_num] using hdvd
    exact Int.ofNat_dvd.mp (by push_cast; exact hdvd')
  · have hS_bd : S.card ≤ (((2 * T ^ 20 + 4) ^ 2 - 27) / (T ^ 16) ^ 2) *
        ((27 * (2 * T ^ 20 + 4)) / T ^ 16 + 1) := by
      apply Nat.card_filter_exists_large_sq_dvd_sub_le S (by omega) (by omega) hP1
        (by decide : 27 < (2 * 1 + 4) ^ 2)
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
      have hpf := hR_C p hp
      have hpI := Finset.mem_Icc.mp hpf.1
      have hp3 := three_le_of_prime_of_modEq h4Q hpf.2.1 hpf.2.2.1
      rcases hpf.2.2.2 with ⟨r, _, hr_gt, hdvd⟩
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, r, hr_gt.le, ?_⟩
      have h6 : 6 ≤ 2 * (p - 2) + 4 := by omega
      have h36 : 27 ≤ (2 * (p - 2) + 4) ^ 2 := by nlinarith
      have hdvd' : ((r ^ 2 : ℕ) : ℤ) ∣ (((2 * (p - 2) + 4) ^ 2 - 27 : ℕ) : ℤ) := by
        have hid : 2 * ((p - 2 : ℕ) : ℤ) + 4 = 2 * (p : ℤ) := by omega
        zify [h36]
        rw [hid]
        simpa only [mul_pow, show (2 : ℤ) ^ 2 = 4 by norm_num, sub_eq_add_neg,
          Nat.cast_pow] using hdvd
      exact Int.ofNat_dvd.mp (by push_cast; exact hdvd')
    have hsub_le : ((2 * T ^ 20 + 4) ^ 2 - 27) / (T ^ 16) ^ 2 ≤
        ((2 * T ^ 20 + 4) ^ 2 + 27) / (T ^ 16) ^ 2 :=
      Nat.div_le_div_right (by omega)
    exact le_trans hS_bd (le_trans (Nat.mul_le_mul_right _ hsub_le) hprod_le)

private lemma exists_ge_prime_squarefree_four_mul_sq_add_of_mod (Q : ℕ) (hQ1 : 1 ≤ Q)
    (h4Q : 4 ∣ Q) (hrQ : ∀ {r : ℕ}, r.Prime → r ≤ 600 → r ^ 2 ∣ Q)
    (hcopQ : ∀ {r : ℕ}, r.Prime → 600 < r → r.Coprime Q)
    {c : ℤ} (hc : c = 27 ∨ c = -27) (N : ℕ) :
    ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧ Squarefree (4 * (p : ℤ) ^ 2 + c) := by
  classical
  obtain ⟨T₀, hT₀, hmain⟩ := main_term_lower_bound Q hQ1
  set T := max (max T₀ (max Q (max N 100))) (480 * Q + 1)
  have hT_T₀ : T₀ ≤ T := le_trans (le_max_left _ _) (le_max_left _ _)
  have hTQ : Q ≤ T :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hTN : N ≤ T :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hT100 : 100 ≤ T :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hT480 : 480 * Q + 1 ≤ T := le_max_right _ _
  have hT_gt_Q : max Q 100 ≤ T := max_le hTQ hT100
  set Good := (Finset.Icc 1 (T ^ 20)).filter (fun p : ℕ ↦
    p.Prime ∧ (p : ℤ) ≡ 1 [ZMOD (Q : ℤ)])
  set B₀ := Finset.Icc 1 (N - 1)
  set B_A := ((Finset.Ioc 600 (T ^ 5)).filter Nat.Prime).biUnion (fun r : ℕ ↦
    Good.filter (fun p : ℕ ↦ ((r ^ 2 : ℕ) : ℤ) ∣ 4 * (p : ℤ) ^ 2 + c))
  set B_B := ((Finset.Ioc (T ^ 5) (T ^ 16)).filter Nat.Prime).biUnion (fun r : ℕ ↦
    (Finset.Icc 1 (T ^ 20)).filter (fun p : ℕ ↦
      p.Prime ∧ (p : ℤ) ≡ 1 [ZMOD (Q : ℤ)] ∧ ((r ^ 2 : ℕ) : ℤ) ∣ 4 * (p : ℤ) ^ 2 + c))
  set B_C := (Finset.Icc 1 (T ^ 20)).filter (fun p : ℕ ↦
    p.Prime ∧ (p : ℤ) ≡ 1 [ZMOD (Q : ℤ)] ∧
      ∃ r : ℕ, r.Prime ∧ T ^ 16 < r ∧ ((r ^ 2 : ℕ) : ℤ) ∣ 4 * (p : ℤ) ^ 2 + c)
  have hGood_eq : Good.card = Nat.primeCountingMod ((T : ℝ) ^ 20) Q 1 := by
    rw [Nat.primeCountingMod_def,
      show ⌊(T : ℝ) ^ 20⌋₊ = T ^ 20 by exact_mod_cast Nat.floor_natCast (T ^ 20)]
  have hGood_lb : (3 / (4 * (Q.totient : ℝ))) *
      ((T : ℝ) ^ 20 / Real.log ((T : ℝ) ^ 20)) ≤ (Good.card : ℝ) := by
    rw [hGood_eq]
    exact hmain T hT_T₀
  have hQ_tot_pos : (0 : ℝ) < (Q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hQ1)
  have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hlogX_pos : 0 < Real.log ((T : ℝ) ^ 20) := by
    rw [Real.log_pow]
    positivity
  have hBA_le : (B_A.card : ℝ) ≤ (0.24 / (Q.totient : ℝ)) *
      ((T : ℝ) ^ 20 / Real.log ((T : ℝ) ^ 20)) := by
    have hsum1 : ∑ r ∈ (Finset.Ioc 600 (T ^ 5)).filter Nat.Prime, (1 / (r : ℝ) ^ 2) ≤
        1 / (600 : ℝ) := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ ↦ by positivity)) ?_
      simpa using sum_Ioc_inv_sq_le 600 (T ^ 5) (by decide)
    calc (B_A.card : ℝ)
      _ ≤ (∑ r ∈ (Finset.Ioc 600 (T ^ 5)).filter Nat.Prime,
          ((Good.filter (fun p : ℕ ↦ ((r ^ 2 : ℕ) : ℤ) ∣ 4 * (p : ℤ) ^ 2 + c)).card : ℝ)) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ r ∈ (Finset.Ioc 600 (T ^ 5)).filter Nat.Prime,
          (144 / (Q.totient : ℝ)) * ((T : ℝ) ^ 20 / Real.log ((T : ℝ) ^ 20)) *
            (1 / (r : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hr_mem := Finset.mem_filter.mp hr
          have hrI := Finset.mem_Ioc.mp hr_mem.1
          refine rangeA_prime_card_le hQ1 hT_gt_Q hr_mem.2 hrI.1 hrI.2
            (hcopQ hr_mem.2 hrI.1) hc _ fun p hp ↦ ?_
          have hpf := Finset.mem_filter.mp hp
          have hpG := Finset.mem_filter.mp hpf.1
          exact ⟨hpG.1, hpG.2.1, hpG.2.2, hpf.2⟩
      _ = (144 / (Q.totient : ℝ)) * ((T : ℝ) ^ 20 / Real.log ((T : ℝ) ^ 20)) *
          ∑ r ∈ (Finset.Ioc 600 (T ^ 5)).filter Nat.Prime, (1 / (r : ℝ) ^ 2) := by
          rw [← Finset.mul_sum]
      _ ≤ (144 / (Q.totient : ℝ)) * ((T : ℝ) ^ 20 / Real.log ((T : ℝ) ^ 20)) *
          (1 / (600 : ℝ)) := by
          gcongr
      _ = (0.24 / (Q.totient : ℝ)) * ((T : ℝ) ^ 20 / Real.log ((T : ℝ) ^ 20)) := by
          ring
  have hB₀_le : B₀.card ≤ N := by
    rw [Nat.card_Icc]
    omega
  have hBB_le : B_B.card ≤ 4 * T ^ 16 :=
    rangeB_card_le hT100 hc B_B (Finset.Subset.refl _)
  have hBC_le : B_C.card ≤ 820 * T ^ 12 :=
    rangeC_card_le h4Q hT100 hc B_C fun p hp ↦ by
      have hpf := Finset.mem_filter.mp hp
      exact ⟨hpf.1, hpf.2.1, hpf.2.2.1, hpf.2.2.2⟩
  have hrest_nat : B₀.card + B_B.card + B_C.card ≤ 6 * T ^ 16 := by
    have h820 : 820 * T ^ 12 ≤ T ^ 16 := by
      have : 820 ≤ T ^ 4 := by
        have h2 : 100 ^ 2 ≤ T ^ 2 := Nat.pow_le_pow_left hT100 2
        have h4 : T ^ 2 ≤ T ^ 4 := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)
        omega
      calc 820 * T ^ 12 ≤ T ^ 4 * T ^ 12 := Nat.mul_le_mul_right _ this
        _ = T ^ 16 := by ring
    have hNT : N ≤ T ^ 16 :=
      le_trans hTN
        (by simpa only [pow_one] using Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ 16))
    omega
  have hrest_real : (B₀.card : ℝ) + (B_B.card : ℝ) + (B_C.card : ℝ) ≤
      (0.25 / (Q.totient : ℝ)) * ((T : ℝ) ^ 20 / Real.log ((T : ℝ) ^ 20)) := by
    have h1 : (B₀.card : ℝ) + (B_B.card : ℝ) + (B_C.card : ℝ) ≤ 6 * (T : ℝ) ^ 16 := by
      exact_mod_cast hrest_nat
    have hlogT_le : Real.log (T : ℝ) ≤ (T : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (T : ℝ))]
    have hX_div : (T : ℝ) ^ 19 / 20 ≤ (T : ℝ) ^ 20 / Real.log ((T : ℝ) ^ 20) := by
      rw [Real.log_pow, Nat.cast_ofNat]
      have hid : (T : ℝ) ^ 19 / 20 = (T : ℝ) ^ 20 / (20 * (T : ℝ)) := by
        field_simp
      rw [hid]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have htot_le : Q.totient ≤ Q := Nat.totient_le Q
    have h480 : 480 * (Q.totient : ℝ) ≤ (T : ℝ) ^ 3 := by
      have hT3 : T ≤ T ^ 3 := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ 3)
      have hnat : 480 * Q.totient ≤ T ^ 3 := by omega
      exact_mod_cast hnat
    have h6T16 : 6 * (T : ℝ) ^ 16 ≤
        (0.25 / (Q.totient : ℝ)) * ((T : ℝ) ^ 19 / 20) := by
      have hid : (0.25 / (Q.totient : ℝ)) * ((T : ℝ) ^ 19 / 20) =
          (T : ℝ) ^ 19 / (80 * (Q.totient : ℝ)) := by ring
      rw [hid, le_div_iff₀ (by positivity)]
      calc 6 * (T : ℝ) ^ 16 * (80 * (Q.totient : ℝ))
        _ = (480 * (Q.totient : ℝ)) * (T : ℝ) ^ 16 := by ring
        _ ≤ (T : ℝ) ^ 3 * (T : ℝ) ^ 16 := mul_le_mul_of_nonneg_right h480 (by positivity)
        _ = (T : ℝ) ^ 19 := by ring
    exact le_trans h1 (le_trans h6T16 (mul_le_mul_of_nonneg_left hX_div (by positivity)))
  have hunion_real : ((B₀ ∪ B_A ∪ B_B ∪ B_C).card : ℝ) < (Good.card : ℝ) := by
    have hcard_un : (B₀ ∪ B_A ∪ B_B ∪ B_C).card ≤ B₀.card + B_A.card + B_B.card + B_C.card :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right
        (le_trans (Finset.card_union_le _ _)
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
    have hcard_r : ((B₀ ∪ B_A ∪ B_B ∪ B_C).card : ℝ) ≤
        (B₀.card : ℝ) + (B_A.card : ℝ) + (B_B.card : ℝ) + (B_C.card : ℝ) := by
      exact_mod_cast hcard_un
    have hlt_main : (0.49 / (Q.totient : ℝ)) * ((T : ℝ) ^ 20 / Real.log ((T : ℝ) ^ 20)) <
        (3 / (4 * (Q.totient : ℝ))) * ((T : ℝ) ^ 20 / Real.log ((T : ℝ) ^ 20)) := by
      have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv_pos : 0 < (T : ℝ) ^ 20 / Real.log ((T : ℝ) ^ 20) :=
        _root_.div_pos (pow_pos hT_pos 20) hlogX_pos
      have hc_lt : 0.49 / (Q.totient : ℝ) < 3 / (4 * (Q.totient : ℝ)) := by
        rw [show (3 / (4 * (Q.totient : ℝ)) : ℝ) = 0.75 / (Q.totient : ℝ) by ring]
        exact div_lt_div_of_pos_right (by norm_num) hQ_tot_pos
      exact mul_lt_mul_of_pos_right hc_lt hdiv_pos
    have hsum_eq : (0.24 / (Q.totient : ℝ)) * ((T : ℝ) ^ 20 / Real.log ((T : ℝ) ^ 20)) +
        (0.25 / (Q.totient : ℝ)) * ((T : ℝ) ^ 20 / Real.log ((T : ℝ) ^ 20)) =
        (0.49 / (Q.totient : ℝ)) * ((T : ℝ) ^ 20 / Real.log ((T : ℝ) ^ 20)) := by ring
    linarith
  have hunion_lt : (B₀ ∪ B_A ∪ B_B ∪ B_C).card < Good.card := by exact_mod_cast hunion_real
  rcases Finset.exists_mem_notMem_of_card_lt_card hunion_lt with ⟨p, hpG, hp_not⟩
  simp only [Finset.mem_union, not_or] at hp_not
  have hpGf := Finset.mem_filter.mp hpG
  have hp_ge_N : N ≤ p := by
    have hp1 := (Finset.mem_Icc.mp hpGf.1).1
    have hnb : ¬ (1 ≤ p ∧ p ≤ N - 1) := by simpa only [B₀, Finset.mem_Icc] using hp_not.1.1.1
    omega
  refine ⟨p, hp_ge_N, hpGf.2.1, by_contra fun hnsqf ↦ ?_⟩
  rw [← Int.squarefree_natAbs, Nat.squarefree_iff_prime_squarefree] at hnsqf
  push Not at hnsqf
  rcases hnsqf with ⟨r, hr, hdvd⟩
  have hdvd_int : ((r ^ 2 : ℕ) : ℤ) ∣ 4 * (p : ℤ) ^ 2 + c := by
    rw [sq, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    simpa only [sq, Int.natAbs_mul] using hdvd
  rcases le_or_gt r 600 with hr600 | hr600
  · exact not_prime_sq_dvd_four_sq_add_of_le (hrQ hr hr600) hc hpGf.2.2 hr hdvd_int
  · rcases le_or_gt r (T ^ 5) with hrT5 | hrT5
    · apply hp_not.1.1.2
      dsimp only [B_A]
      rw [Finset.mem_biUnion]
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hr600, hrT5⟩, hr⟩,
        Finset.mem_filter.mpr ⟨hpG, hdvd_int⟩⟩
    · rcases le_or_gt r (T ^ 16) with hrT16 | hrT16
      · apply hp_not.1.2
        dsimp only [B_B]
        rw [Finset.mem_biUnion]
        refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hrT5, hrT16⟩, hr⟩,
          Finset.mem_filter.mpr ⟨hpGf.1, hpGf.2.1, hpGf.2.2, hdvd_int⟩⟩
      · apply hp_not.2
        dsimp only [B_C]
        exact Finset.mem_filter.mpr ⟨hpGf.1, hpGf.2.1, hpGf.2.2, r, hr, hrT16, hdvd_int⟩

private lemma exists_ge_prime_squarefree_four_mul_sq_add {c : ℤ} (hc : c = 27 ∨ c = -27)
    (N : ℕ) : ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧ Squarefree (4 * (p : ℤ) ^ 2 + c) :=
  exists_ge_prime_squarefree_four_mul_sq_add_of_mod estermannMod one_le_estermannMod
    four_dvd_estermannMod prime_sq_dvd_estermannMod_of_le coprime_estermannMod_of_prime_gt hc N

/-- For every $N \in \mathbb{N}$, there exists a prime $p \ge N$ such that $4p^2 - 27$ is
squarefree. -/
theorem exists_ge_prime_squarefree_four_mul_sq_sub_twentySeven (N : ℕ) :
    ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧ Squarefree (4 * (p : ℤ) ^ 2 - 27) := by
  simpa only [sub_eq_add_neg] using
    exists_ge_prime_squarefree_four_mul_sq_add (Or.inr rfl) N

/-- Infinitude of primes $p$ such that $4p^2 - 27$ is squarefree. -/
theorem infinite_prime_squarefree_four_mul_sq_sub_twentySeven :
    {p : ℕ | Nat.Prime p ∧ Squarefree (4 * (p : ℤ) ^ 2 - 27)}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  rcases exists_ge_prime_squarefree_four_mul_sq_sub_twentySeven (n + 1) with ⟨p, hnp, hp, hsqf⟩
  exact ⟨p, ⟨hp, hsqf⟩, by omega⟩

/-- For every $N \in \mathbb{N}$, there exists a prime $p \ge N$ such that $4p^2 + 27$ is
squarefree. -/
theorem exists_ge_prime_squarefree_four_mul_sq_add_twentySeven (N : ℕ) :
    ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧ Squarefree (4 * (p : ℤ) ^ 2 + 27) :=
  exists_ge_prime_squarefree_four_mul_sq_add (Or.inl rfl) N

/-- Infinitude of primes $p$ such that $4p^2 + 27$ is squarefree. -/
theorem infinite_prime_squarefree_four_mul_sq_add_twentySeven :
    {p : ℕ | Nat.Prime p ∧ Squarefree (4 * (p : ℤ) ^ 2 + 27)}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  rcases exists_ge_prime_squarefree_four_mul_sq_add_twentySeven (n + 1) with ⟨p, hnp, hp, hsqf⟩
  exact ⟨p, ⟨hp, hsqf⟩, by omega⟩

end Nat
