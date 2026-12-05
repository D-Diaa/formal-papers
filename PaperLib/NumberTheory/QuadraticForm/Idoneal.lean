module

public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.Linarith

/-!
# Euler's Idoneal Numbers and Symmetric Pairwise Forms

This module formalizes Euler's idoneal numbers (*numeri idonei*), which characterize positive
integers $n$ through non-representability by the symmetric pairwise form
$s_2(a, b, c) = a b + a c + b c$ on strictly increasing positive triples $0 < a < b < c$. We
establish symmetry, shifted factorization, coordinatewise monotonicity, and strict lower bounds
for `PaperLib.Nat.symmPairwiseForm`; prove bounded shifted-divisor characterizations and
computable decidability for `PaperLib.Nat.IsEulerIdoneal`; derive linear coordinate-sum upper
bounds for non-idoneal triples; verify the cardinality (`65`), soundness, and completeness up to
`60` of Euler's finite set `PaperLib.Nat.eulerIdonealFinset` together with lower bounds on the
residual set `PaperLib.Nat.residualIdonealSet`; and prove arithmetic-progression modular
obstructions modulo `3`, `4`, `6`, and `7`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Nat.symmPairwiseForm`: the symmetric pairwise form $s_2(a, b, c) = a b + a c + b c$ on
  `ℕ`.
* `PaperLib.Nat.IsEulerIdoneal`: predicate asserting $0 < n$ and $a b + a c + b c \neq n$ for all
  $0 < a < b < c$, equipped with `PaperLib.Nat.instDecidablePredIsEulerIdoneal`.
* `PaperLib.Nat.eulerIdonealFinset`: Euler's finite set of `65` known idoneal numbers up to
  `1848`.
* `PaperLib.Nat.residualIdonealSet`: the residual set of Euler idoneal numbers outside
  `PaperLib.Nat.eulerIdonealFinset`.

## Main results

* `PaperLib.Nat.add_mul_add_eq_sq_add_symmPairwiseForm`,
  `PaperLib.Nat.eleven_le_symmPairwiseForm_of_lt`: shifted factorization
  $(a + b)(a + c) = a^2 + s_2(a, b, c)$ and sharp lower bound $11 \le s_2(a, b, c)$ for
  $0 < a < b < c$.
* `PaperLib.Nat.isEulerIdoneal_iff_forall_divisor_icc`,
  `PaperLib.Nat.isEulerIdoneal_iff_forall_divisor_div`: bounded shifted-divisor characterizations of
  `PaperLib.Nat.IsEulerIdoneal`.
* `PaperLib.Nat.three_mul_add_le_add_seven_of_symmPairwiseForm_eq`,
  `PaperLib.Nat.four_mul_add_le_of_mod_three_ne_two_of_symmPairwiseForm_eq`,
  `PaperLib.Nat.exists_add_le_div_three_of_not_isEulerIdoneal`,
  `PaperLib.Nat.exists_add_le_div_four_of_not_isEulerIdoneal`: linear sum bounds for non-idoneal
  triples.
* `PaperLib.Nat.card_eulerIdonealFinset`,
  `PaperLib.Nat.isEulerIdoneal_of_mem_eulerIdonealFinset`,
  `PaperLib.Nat.mem_eulerIdonealFinset_of_isEulerIdoneal_of_le_sixty`,
  `PaperLib.Nat.sixty_one_le_of_mem_residualIdonealSet`: cardinality, soundness, and low-range
  completeness of `PaperLib.Nat.eulerIdonealFinset`.
* `PaperLib.Nat.IsEulerIdoneal.mod_add_ne_mul_mod_of_lt`,
  `PaperLib.Nat.IsEulerIdoneal.mod_three_ne_two_of_nine_le`,
  `PaperLib.Nat.IsEulerIdoneal.mod_four_ne_three_of_sixteen_le`,
  `PaperLib.Nat.IsEulerIdoneal.mod_six_ne_two_of_thirty_three_le`,
  `PaperLib.Nat.IsEulerIdoneal.mod_six_ne_five_of_thirty_six_le`,
  `PaperLib.Nat.IsEulerIdoneal.mod_seven_mem_of_forty_nine_le`,
  `PaperLib.Nat.mod_seven_mem_of_mem_residualIdonealSet`: modular obstructions on Euler idoneal
  numbers.

## References

* D. A. Cox, *Primes of the Form $x^2 + n y^2$: Fermat, Class Field Theory, and Complex
  Multiplication* (2013), 2nd ed., Wiley, §3.C, ISBN 978-1-118-39018-4.
* E. Kani, *Idoneal numbers and some generalizations* (2011), Ann. Sci. Math. Québec 35, no. 2,
  197–227.
* [K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*][IrelandRosen1990]
  (1990), Graduate Texts in Mathematics 84, doi:10.1007/978-1-4757-2103-4, ISBN 0-387-97329-X.
* [H. Cohen, *A Course in Computational Algebraic Number Theory*][cohen1993] (1993), Graduate Texts
  in Mathematics 138, Ch. 5, doi:10.1007/978-3-662-02945-9.

## Tags

idoneal numbers, numeri idonei, symmetric pairwise form, quadratic forms, modular obstructions
-/

public section

open Finset

namespace PaperLib.Nat

/-! ### The symmetric pairwise form -/

/-- The symmetric pairwise form $s_2(a, b, c) = a b + a c + b c$ on natural numbers. -/
@[expose]
def symmPairwiseForm (a b c : ℕ) : ℕ := a * b + a * c + b * c

/-- Defining formula for `PaperLib.Nat.symmPairwiseForm`. -/
theorem symmPairwiseForm_def (a b c : ℕ) : symmPairwiseForm a b c = a * b + a * c + b * c := rfl

/-- Evaluating `PaperLib.Nat.symmPairwiseForm` with first argument `0` gives `b * c`. -/
@[simp, grind =]
theorem symmPairwiseForm_zero_left (b c : ℕ) : symmPairwiseForm 0 b c = b * c := by
  simp [symmPairwiseForm_def]

/-- Evaluating `PaperLib.Nat.symmPairwiseForm` with middle argument `0` gives `a * c`. -/
@[simp, grind =]
theorem symmPairwiseForm_zero_mid (a c : ℕ) : symmPairwiseForm a 0 c = a * c := by
  simp [symmPairwiseForm_def]

/-- Evaluating `PaperLib.Nat.symmPairwiseForm` with last argument `0` gives `a * b`. -/
@[simp, grind =]
theorem symmPairwiseForm_zero_right (a b : ℕ) : symmPairwiseForm a b 0 = a * b := by
  simp [symmPairwiseForm_def]

/-- Evaluating `PaperLib.Nat.symmPairwiseForm` at `(1, 2, 3)` yields `11`. -/
@[simp, grind =]
theorem symmPairwiseForm_one_two_three : symmPairwiseForm 1 2 3 = 11 := rfl

/-- Symmetry of `PaperLib.Nat.symmPairwiseForm` under swapping the first two arguments. -/
theorem symmPairwiseForm_comm_left (a b c : ℕ) :
    symmPairwiseForm b a c = symmPairwiseForm a b c := by
  rw [symmPairwiseForm_def, symmPairwiseForm_def]
  linarith

/-- Symmetry of `PaperLib.Nat.symmPairwiseForm` under swapping the last two arguments. -/
theorem symmPairwiseForm_comm_right (a b c : ℕ) :
    symmPairwiseForm a c b = symmPairwiseForm a b c := by
  rw [symmPairwiseForm_def, symmPairwiseForm_def]
  linarith

/-- Symmetry of `PaperLib.Nat.symmPairwiseForm` under swapping the outer arguments. -/
theorem symmPairwiseForm_comm_outer (a b c : ℕ) :
    symmPairwiseForm c b a = symmPairwiseForm a b c := by
  rw [symmPairwiseForm_def, symmPairwiseForm_def]
  linarith

/-- Invariance of `PaperLib.Nat.symmPairwiseForm` under cyclic permutation of its arguments. -/
theorem symmPairwiseForm_rotate (a b c : ℕ) :
    symmPairwiseForm b c a = symmPairwiseForm a b c := by
  rw [symmPairwiseForm_def, symmPairwiseForm_def]
  linarith

/-- Linear expansion $s_2(a, b, c) = a b + (a + b) c$ in the third argument. -/
theorem symmPairwiseForm_eq_add_mul (a b c : ℕ) :
    symmPairwiseForm a b c = a * b + (a + b) * c := by
  rw [symmPairwiseForm_def]
  linarith

/-- Shifted factorization identity $(a + b)(a + c) = a^2 + s_2(a, b, c)$. -/
theorem add_mul_add_eq_sq_add_symmPairwiseForm (a b c : ℕ) :
    (a + b) * (a + c) = a ^ 2 + symmPairwiseForm a b c := by
  rw [symmPairwiseForm_def]
  nlinarith

/-- Coordinatewise monotonicity of `PaperLib.Nat.symmPairwiseForm` on natural numbers. -/
@[gcongr]
theorem symmPairwiseForm_le_symmPairwiseForm {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    symmPairwiseForm a₁ b₁ c₁ ≤ symmPairwiseForm a₂ b₂ c₂ := by
  rw [symmPairwiseForm_def, symmPairwiseForm_def]
  nlinarith

/-- For natural numbers $0 < a < b < c$, $a < s_2(a, b, c)$. -/
theorem lt_symmPairwiseForm_left {a b c : ℕ} (ha : 0 < a) (hb : a < b) (hc : b < c) :
    a < symmPairwiseForm a b c := by
  rw [symmPairwiseForm_def]
  nlinarith

/-- For natural numbers $0 < a < b < c$, $b < s_2(a, b, c)$. -/
theorem lt_symmPairwiseForm_mid {a b c : ℕ} (ha : 0 < a) (hb : a < b) (hc : b < c) :
    b < symmPairwiseForm a b c := by
  rw [symmPairwiseForm_def]
  nlinarith

/-- For natural numbers $0 < a < b < c$, $c < s_2(a, b, c)$. -/
theorem lt_symmPairwiseForm_right {a b c : ℕ} (ha : 0 < a) (hb : a < b) (hc : b < c) :
    c < symmPairwiseForm a b c := by
  rw [symmPairwiseForm_def]
  nlinarith

/-- For natural numbers $0 < a < b < c$, $3 a^2 < s_2(a, b, c)$. -/
theorem three_mul_sq_lt_symmPairwiseForm_of_lt {a b c : ℕ} (ha : 0 < a) (hb : a < b)
    (hc : b < c) : 3 * a ^ 2 < symmPairwiseForm a b c := by
  rw [symmPairwiseForm_def]
  nlinarith

/-- For natural numbers $0 < a < b < c$, $5 a < s_2(a, b, c)$. -/
theorem five_mul_lt_symmPairwiseForm_of_lt {a b c : ℕ} (ha : 0 < a) (hb : a < b) (hc : b < c) :
    5 * a < symmPairwiseForm a b c := by
  rw [symmPairwiseForm_def]
  nlinarith

/-- For natural numbers $0 < a < b < c$, $3(a + b) < s_2(a, b, c)$. -/
theorem three_mul_add_lt_symmPairwiseForm_of_lt {a b c : ℕ} (ha : 0 < a) (hb : a < b)
    (hc : b < c) : 3 * (a + b) < symmPairwiseForm a b c := by
  rw [symmPairwiseForm_def]
  nlinarith

/-- Sharp minimum $11 \le s_2(a, b, c)$ over all natural triples $0 < a < b < c$. -/
theorem eleven_le_symmPairwiseForm_of_lt {a b c : ℕ} (ha : 0 < a) (hb : a < b) (hc : b < c) :
    11 ≤ symmPairwiseForm a b c := by
  rw [symmPairwiseForm_def]
  nlinarith

/-! ### Euler idoneal numbers and shifted-divisor decidability -/

/-- A natural number $n$ is an Euler idoneal number if $0 < n$ and $a b + a c + b c \neq n$ for all
natural numbers $0 < a < b < c$. -/
def IsEulerIdoneal (n : ℕ) : Prop :=
  0 < n ∧ ∀ a b c : ℕ, 0 < a → a < b → b < c → a * b + a * c + b * c ≠ n

/-- Characterization of `PaperLib.Nat.IsEulerIdoneal` by positivity and non-representability as
$a b + a c + b c$ with $0 < a < b < c$. -/
theorem isEulerIdoneal_iff {n : ℕ} :
    IsEulerIdoneal n ↔ 0 < n ∧ ∀ a b c : ℕ, 0 < a → a < b → b < c → a * b + a * c + b * c ≠ n :=
  Iff.rfl

/-- Every Euler idoneal number is strictly positive. -/
theorem IsEulerIdoneal.pos {n : ℕ} (hn : IsEulerIdoneal n) : 0 < n := hn.1

/-- If $n$ is Euler idoneal and $0 < a < b < c$, then $a b + a c + b c \neq n$. -/
theorem IsEulerIdoneal.ne_of_lt {n a b c : ℕ} (hn : IsEulerIdoneal n)
    (ha : 0 < a) (hb : a < b) (hc : b < c) : a * b + a * c + b * c ≠ n :=
  hn.2 a b c ha hb hc

/-- If $n$ is Euler idoneal and $0 < a < b < c$, then $s_2(a, b, c) \neq n$. -/
theorem IsEulerIdoneal.symmPairwiseForm_ne_of_lt {n a b c : ℕ} (hn : IsEulerIdoneal n)
    (ha : 0 < a) (hb : a < b) (hc : b < c) : symmPairwiseForm a b c ≠ n :=
  hn.ne_of_lt ha hb hc

/-- Reformulation of `PaperLib.Nat.IsEulerIdoneal` in terms of
`PaperLib.Nat.symmPairwiseForm`. -/
theorem isEulerIdoneal_iff_symmPairwiseForm {n : ℕ} :
    IsEulerIdoneal n ↔
      0 < n ∧ ∀ a b c : ℕ, 0 < a → a < b → b < c → symmPairwiseForm a b c ≠ n :=
  Iff.rfl

/-- Bounded-quantifier characterization of `PaperLib.Nat.IsEulerIdoneal` restricting
$a, b, c < n$. -/
theorem isEulerIdoneal_iff_forall_lt {n : ℕ} :
    IsEulerIdoneal n ↔ 0 < n ∧ ∀ a < n, ∀ b < n, ∀ c < n,
      0 < a → a < b → b < c → a * b + a * c + b * c ≠ n := by
  refine ⟨fun ⟨hn, h⟩ ↦ ⟨hn, fun a _ b _ c _ ha hb hc ↦ h a b c ha hb hc⟩,
    fun ⟨hn, h⟩ ↦ ⟨hn, fun a b c ha hb hc heq ↦ ?_⟩⟩
  have h1 := lt_symmPairwiseForm_left ha hb hc
  have h2 := lt_symmPairwiseForm_mid ha hb hc
  have h3 := lt_symmPairwiseForm_right ha hb hc
  rw [symmPairwiseForm_def, heq] at h1 h2 h3
  exact h a h1 b h2 c h3 ha hb hc heq

private lemma exists_symmPairwiseForm_eq_of_dvd_add_sq {n a s : ℕ}
    (ha : 1 ≤ a) (hs : 2 * a + 1 ≤ s) (hsq : s * s < n + a ^ 2) (hdvd : s ∣ n + a ^ 2) :
    ∃ b c : ℕ, a < b ∧ b < c ∧ a * b + a * c + b * c = n := by
  rcases hdvd with ⟨t, ht⟩
  have hlt : s < t := by nlinarith
  refine ⟨s - a, t - a, by omega, by omega, ?_⟩
  have hfac := add_mul_add_eq_sq_add_symmPairwiseForm a (s - a) (t - a)
  rw [show a + (s - a) = s by omega, show a + (t - a) = t by omega, symmPairwiseForm_def] at hfac
  linarith

/-- Shifted-divisor characterization of `PaperLib.Nat.IsEulerIdoneal` on `Icc 1 M` and
`Icc (2 * a + 1) B` whenever $n < 3 M^2$ and $n + M^2 \le B^2$. -/
theorem isEulerIdoneal_iff_forall_divisor_icc {n M B : ℕ}
    (hM : n < 3 * M ^ 2) (hB : n + M ^ 2 ≤ B ^ 2) :
    IsEulerIdoneal n ↔ 0 < n ∧ ∀ a ∈ Icc 1 M, ∀ s ∈ Icc (2 * a + 1) B,
      s * s < n + a ^ 2 → ¬ (s ∣ n + a ^ 2) := by
  refine ⟨fun ⟨hn, h⟩ ↦ ⟨hn, fun a ha s hs hsq hdvd ↦ ?_⟩,
    fun ⟨hn, h⟩ ↦ ⟨hn, fun a b c ha hb hc heq ↦ ?_⟩⟩
  · rw [mem_Icc] at ha hs
    rcases exists_symmPairwiseForm_eq_of_dvd_add_sq ha.1 hs.1 hsq hdvd with ⟨b, c, hb, hc, heq⟩
    exact h a b c (by omega) hb hc heq
  · have h3 := three_mul_sq_lt_symmPairwiseForm_of_lt ha hb hc
    have hfac := add_mul_add_eq_sq_add_symmPairwiseForm a b c
    rw [symmPairwiseForm_def, heq] at h3 hfac
    exact h a (mem_Icc.mpr ⟨ha, by nlinarith⟩) (a + b)
      (mem_Icc.mpr ⟨by omega, by nlinarith⟩) (by nlinarith) ⟨a + c, by linarith⟩

/-- Shifted-divisor characterization of `PaperLib.Nat.IsEulerIdoneal` bounded by
$a \le \lfloor n / 5 \rfloor$ and $s \le \lfloor n / 3 \rfloor$. -/
theorem isEulerIdoneal_iff_forall_divisor_div {n : ℕ} :
    IsEulerIdoneal n ↔ 0 < n ∧ ∀ a ∈ Icc 1 (n / 5), ∀ s ∈ Icc (2 * a + 1) (n / 3),
      s * s < n + a ^ 2 → ¬ (s ∣ n + a ^ 2) := by
  refine ⟨fun ⟨hn, h⟩ ↦ ⟨hn, fun a ha s hs hsq hdvd ↦ ?_⟩,
    fun ⟨hn, h⟩ ↦ ⟨hn, fun a b c ha hb hc heq ↦ ?_⟩⟩
  · rw [mem_Icc] at ha hs
    rcases exists_symmPairwiseForm_eq_of_dvd_add_sq ha.1 hs.1 hsq hdvd with ⟨b, c, hb, hc, heq⟩
    exact h a b c (by omega) hb hc heq
  · have h5 := five_mul_lt_symmPairwiseForm_of_lt ha hb hc
    have h3 := three_mul_add_lt_symmPairwiseForm_of_lt ha hb hc
    have hfac := add_mul_add_eq_sq_add_symmPairwiseForm a b c
    rw [symmPairwiseForm_def, heq] at h5 h3 hfac
    exact h a (mem_Icc.mpr ⟨ha, by omega⟩) (a + b)
      (mem_Icc.mpr ⟨by omega, by omega⟩) (by nlinarith) ⟨a + c, by linarith⟩

/-- Decidability of `PaperLib.Nat.IsEulerIdoneal` via its bounded shifted-divisor criterion. -/
instance instDecidablePredIsEulerIdoneal : DecidablePred IsEulerIdoneal :=
  fun n ↦ decidable_of_iff
    (0 < n ∧ ∀ a ∈ Icc 1 (n / 5), ∀ s ∈ Icc (2 * a + 1) (n / 3),
      s * s < n + a ^ 2 → ¬ (s ∣ n + a ^ 2))
    isEulerIdoneal_iff_forall_divisor_div.symm

/-- A positive natural number $n$ fails to be Euler idoneal if and only if $n = a b + a c + b c$
for some natural numbers $0 < a < b < c$. -/
theorem not_isEulerIdoneal_iff {n : ℕ} (hn : 0 < n) :
    ¬ IsEulerIdoneal n ↔ ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ a * b + a * c + b * c = n := by
  rw [isEulerIdoneal_iff]
  push Not
  exact ⟨fun h ↦ h hn, fun ⟨a, b, c, ha, hb, hc, heq⟩ _ ↦ ⟨a, b, c, ha, hb, hc, heq⟩⟩

/-- Every positive integer $n < 11$ is Euler idoneal. -/
theorem isEulerIdoneal_of_lt_eleven {n : ℕ} (hn : 0 < n) (hlt : n < 11) : IsEulerIdoneal n :=
  ⟨hn, fun a b c ha hb hc heq ↦ by
    have h11 := eleven_le_symmPairwiseForm_of_lt ha hb hc
    rw [symmPairwiseForm_def] at h11
    omega⟩

/-- Zero is not an Euler idoneal number. -/
@[simp]
theorem not_isEulerIdoneal_zero : ¬ IsEulerIdoneal 0 := by decide

/-- The natural number `1` is Euler idoneal. -/
@[simp]
theorem isEulerIdoneal_one : IsEulerIdoneal 1 := by decide

/-- The natural number `22` is Euler idoneal. -/
theorem isEulerIdoneal_twenty_two : IsEulerIdoneal 22 := by decide

/-- The natural number `11 = 1 * 2 + 1 * 3 + 2 * 3` is not Euler idoneal. -/
theorem not_isEulerIdoneal_eleven : ¬ IsEulerIdoneal 11 := by decide

/-- The natural number `14 = 1 * 2 + 1 * 4 + 2 * 4` is not Euler idoneal. -/
theorem not_isEulerIdoneal_fourteen : ¬ IsEulerIdoneal 14 := by decide

/-- Existence of an Euler idoneal natural number. -/
theorem exists_isEulerIdoneal : ∃ n : ℕ, IsEulerIdoneal n := ⟨1, isEulerIdoneal_one⟩

/-- Existence of a natural number that is not Euler idoneal. -/
theorem exists_not_isEulerIdoneal : ∃ n : ℕ, ¬ IsEulerIdoneal n := ⟨11, not_isEulerIdoneal_eleven⟩

/-- Existence of a positive natural number that is not Euler idoneal. -/
theorem exists_pos_not_isEulerIdoneal : ∃ n : ℕ, 0 < n ∧ ¬ IsEulerIdoneal n :=
  ⟨11, by decide, not_isEulerIdoneal_eleven⟩

/-! ### Coordinate-sum upper bounds for non-idoneal witnesses -/

/-- If $0 < a < b < c$ and $s_2(a, b, c) = n$, then $3(a + b + c) \le n + 7$. -/
theorem three_mul_add_le_add_seven_of_symmPairwiseForm_eq {a b c n : ℕ}
    (ha : 0 < a) (hb : a < b) (hc : b < c) (hn : symmPairwiseForm a b c = n) :
    3 * (a + b + c) ≤ n + 7 := by
  rw [symmPairwiseForm_def] at hn
  nlinarith [show 2 ≤ a * b by nlinarith, show 3 * (a + b + c) ≤ (a + b) * c + 9 by nlinarith]

/-- If $0 < a < b < c$ and $s_2(a, b, c) = n$, then
$a + b + c \le \lfloor (n + 7) / 3 \rfloor$. -/
theorem add_le_add_seven_div_three_of_symmPairwiseForm_eq {a b c n : ℕ}
    (ha : 0 < a) (hb : a < b) (hc : b < c) (hn : symmPairwiseForm a b c = n) :
    a + b + c ≤ (n + 7) / 3 := by
  have hle := three_mul_add_le_add_seven_of_symmPairwiseForm_eq ha hb hc hn
  omega

/-- If $a = 1$, $b = 2$, and $s_2(a, b, c) = n$, then $n \equiv 2 \pmod 3$. -/
theorem mod_three_eq_two_of_symmPairwiseForm_eq_of_eq_one_of_eq_two {a b c n : ℕ}
    (ha : a = 1) (hb : b = 2) (hn : symmPairwiseForm a b c = n) : n % 3 = 2 := by
  rw [symmPairwiseForm_def] at hn
  subst ha hb
  omega

/-- If $0 < a < b$, $s_2(a, b, c) = n$, and $n \bmod 3 \neq 2$, then $4 \le a + b$. -/
theorem four_le_add_of_symmPairwiseForm_eq_of_mod_three_ne_two {a b c n : ℕ}
    (ha : 0 < a) (hb : a < b) (hn : symmPairwiseForm a b c = n) (hmod : n % 3 ≠ 2) :
    4 ≤ a + b := by
  have hne : ¬ (a = 1 ∧ b = 2) := fun ⟨h1, h2⟩ ↦
    hmod (mod_three_eq_two_of_symmPairwiseForm_eq_of_eq_one_of_eq_two h1 h2 hn)
  omega

/-- If $0 < a < b < c$, $s_2(a, b, c) = n$, and $n \bmod 3 \neq 2$, then
$4(a + b + c) \le n + 13$. -/
theorem four_mul_add_le_of_mod_three_ne_two_of_symmPairwiseForm_eq {a b c n : ℕ}
    (ha : 0 < a) (hb : a < b) (hc : b < c) (hn : symmPairwiseForm a b c = n) (hmod : n % 3 ≠ 2) :
    4 * (a + b + c) ≤ n + 13 := by
  have hs : 4 ≤ a + b := four_le_add_of_symmPairwiseForm_eq_of_mod_three_ne_two ha hb hn hmod
  have hc4 : 4 ≤ c := by omega
  rw [symmPairwiseForm_def] at hn
  nlinarith [show 3 ≤ a * b by nlinarith, show 4 * (a + b + c) ≤ (a + b) * c + 16 by nlinarith]

/-- If $0 < a < b < c$, $s_2(a, b, c) = n$, and $n \bmod 3 \neq 2$, then
$a + b + c \le \lfloor (n + 13) / 4 \rfloor$. -/
theorem add_le_div_four_of_mod_three_ne_two_of_symmPairwiseForm_eq {a b c n : ℕ}
    (ha : 0 < a) (hb : a < b) (hc : b < c) (hn : symmPairwiseForm a b c = n) (hmod : n % 3 ≠ 2) :
    a + b + c ≤ (n + 13) / 4 := by
  have hle := four_mul_add_le_of_mod_three_ne_two_of_symmPairwiseForm_eq ha hb hc hn hmod
  omega

/-- Every positive non-idoneal integer $n$ admits a representation $a b + a c + b c = n$ with
$0 < a < b < c$ and $a + b + c \le \lfloor (n + 7) / 3 \rfloor$. -/
theorem exists_add_le_div_three_of_not_isEulerIdoneal {n : ℕ}
    (hn : 0 < n) (h : ¬ IsEulerIdoneal n) :
    ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧
      a * b + a * c + b * c = n ∧ a + b + c ≤ (n + 7) / 3 := by
  rcases (not_isEulerIdoneal_iff hn).mp h with ⟨a, b, c, ha, hb, hc, heq⟩
  exact ⟨a, b, c, ha, hb, hc, heq,
    add_le_add_seven_div_three_of_symmPairwiseForm_eq ha hb hc
      ((symmPairwiseForm_def a b c).trans heq)⟩

/-- Every positive non-idoneal integer $n$ with $n \bmod 3 \neq 2$ admits a representation
$a b + a c + b c = n$ with $0 < a < b < c$ and $a + b + c \le \lfloor (n + 13) / 4 \rfloor$. -/
theorem exists_add_le_div_four_of_not_isEulerIdoneal {n : ℕ}
    (hn : 0 < n) (h : ¬ IsEulerIdoneal n) (hmod : n % 3 ≠ 2) :
    ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧
      a * b + a * c + b * c = n ∧ a + b + c ≤ (n + 13) / 4 := by
  rcases (not_isEulerIdoneal_iff hn).mp h with ⟨a, b, c, ha, hb, hc, heq⟩
  exact ⟨a, b, c, ha, hb, hc, heq,
    add_le_div_four_of_mod_three_ne_two_of_symmPairwiseForm_eq ha hb hc
      ((symmPairwiseForm_def a b c).trans heq) hmod⟩

/-! ### Euler's 65-element set and the residual set -/

/-- Euler's finite set $I$ of $65$ known idoneal numbers. -/
@[expose]
def eulerIdonealFinset : Finset ℕ :=
  {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 21, 22, 24, 25, 28, 30, 33, 37, 40,
    42, 45, 48, 57, 58, 60, 70, 72, 78, 85, 88, 93, 102, 105, 112, 120, 130, 133, 165, 168,
    177, 190, 210, 232, 240, 253, 273, 280, 312, 330, 345, 357, 385, 408, 462, 520, 760, 840,
    1320, 1365, 1848}

/-- Defining enumeration of `PaperLib.Nat.eulerIdonealFinset`. -/
theorem eulerIdonealFinset_def :
    eulerIdonealFinset =
      {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 21, 22, 24, 25, 28, 30, 33, 37, 40,
        42, 45, 48, 57, 58, 60, 70, 72, 78, 85, 88, 93, 102, 105, 112, 120, 130, 133, 165, 168,
        177, 190, 210, 232, 240, 253, 273, 280, 312, 330, 345, 357, 385, 408, 462, 520, 760,
        840, 1320, 1365, 1848} := rfl

/-- The residual set $I^*$ of Euler idoneal numbers outside
`PaperLib.Nat.eulerIdonealFinset`. -/
def residualIdonealSet : Set ℕ := {n : ℕ | IsEulerIdoneal n ∧ n ∉ eulerIdonealFinset}

/-- Defining set-builder formula for `PaperLib.Nat.residualIdonealSet`. -/
theorem residualIdonealSet_def :
    residualIdonealSet = {n : ℕ | IsEulerIdoneal n ∧ n ∉ eulerIdonealFinset} := by rfl

/-- Membership in `PaperLib.Nat.residualIdonealSet` means being Euler idoneal and outside
`PaperLib.Nat.eulerIdonealFinset`. -/
theorem mem_residualIdonealSet_iff {n : ℕ} :
    n ∈ residualIdonealSet ↔ IsEulerIdoneal n ∧ n ∉ eulerIdonealFinset := by rfl

/-- Every element of `PaperLib.Nat.residualIdonealSet` is Euler idoneal. -/
theorem isEulerIdoneal_of_mem_residualIdonealSet {n : ℕ} (hn : n ∈ residualIdonealSet) :
    IsEulerIdoneal n :=
  (mem_residualIdonealSet_iff.mp hn).1

/-- No element of `PaperLib.Nat.residualIdonealSet` lies in `PaperLib.Nat.eulerIdonealFinset`. -/
theorem notMem_eulerIdonealFinset_of_mem_residualIdonealSet {n : ℕ}
    (hn : n ∈ residualIdonealSet) : n ∉ eulerIdonealFinset :=
  (mem_residualIdonealSet_iff.mp hn).2

/-- Zero does not belong to `PaperLib.Nat.residualIdonealSet`. -/
@[simp]
theorem zero_notMem_residualIdonealSet : 0 ∉ residualIdonealSet :=
  fun h ↦ not_isEulerIdoneal_zero (isEulerIdoneal_of_mem_residualIdonealSet h)

private def idonealBlock1 : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10}

private def idonealBlock2 : Finset ℕ :=
  {12, 13, 15, 16, 18, 21, 22, 24, 25, 28, 30, 33, 37, 40, 42, 45}

private def idonealBlock3 : Finset ℕ := {48, 57, 58, 60, 70, 72}

private def idonealBlock4 : Finset ℕ := {78, 85, 88, 93, 102, 105}

private def idonealBlock5 : Finset ℕ := {112, 120, 130, 133}

private def idonealBlock6 : Finset ℕ := {165, 168, 177, 190}

private def idonealBlock7 : Finset ℕ := {210, 232}

private def idonealBlock8 : Finset ℕ := {240, 253}

private def idonealBlock9 : Finset ℕ := {273, 280}

private def idonealBlock10 : Finset ℕ := {312, 330, 345, 357, 385, 408}

private def idonealBlock11 : Finset ℕ := {462, 520, 760, 840, 1320, 1365, 1848}

private def eulerIdonealPart1 : Finset ℕ := idonealBlock1 ∪ idonealBlock2 ∪ idonealBlock3

private def eulerIdonealPart2 : Finset ℕ :=
  idonealBlock4 ∪ idonealBlock5 ∪ idonealBlock6 ∪ idonealBlock7 ∪ idonealBlock8 ∪ idonealBlock9

private def eulerIdonealPart3 : Finset ℕ := idonealBlock10 ∪ idonealBlock11

private lemma eulerIdonealFinset_eq_blocks :
    eulerIdonealFinset =
      idonealBlock1 ∪ idonealBlock2 ∪ idonealBlock3 ∪ idonealBlock4 ∪ idonealBlock5 ∪
        idonealBlock6 ∪ idonealBlock7 ∪ idonealBlock8 ∪ idonealBlock9 ∪ idonealBlock10 ∪
        idonealBlock11 := by
  ext x
  simp only [eulerIdonealFinset, idonealBlock1, idonealBlock2, idonealBlock3, idonealBlock4,
    idonealBlock5, idonealBlock6, idonealBlock7, idonealBlock8, idonealBlock9, idonealBlock10,
    idonealBlock11, mem_union, mem_insert, mem_singleton, or_assoc]

private lemma eulerIdonealFinset_eq_parts :
    eulerIdonealFinset = eulerIdonealPart1 ∪ eulerIdonealPart2 ∪ eulerIdonealPart3 := by
  rw [eulerIdonealFinset_eq_blocks]
  ext x
  simp only [eulerIdonealPart1, eulerIdonealPart2, eulerIdonealPart3, mem_union, or_assoc]

/-- The finite set `PaperLib.Nat.eulerIdonealFinset` has cardinality `65`. -/
@[simp, grind =]
theorem card_eulerIdonealFinset : #eulerIdonealFinset = 65 := by
  have hd12 : Disjoint eulerIdonealPart1 eulerIdonealPart2 := by decide
  have hd123 : Disjoint (eulerIdonealPart1 ∪ eulerIdonealPart2) eulerIdonealPart3 := by
    simp only [disjoint_union_left]
    exact ⟨by decide, by decide⟩
  rw [eulerIdonealFinset_eq_parts, card_union_of_disjoint hd123, card_union_of_disjoint hd12]
  have c1 : #eulerIdonealPart1 = 32 := by decide
  have c2 : #eulerIdonealPart2 = 20 := by decide
  have c3 : #eulerIdonealPart3 = 13 := by decide
  omega

private def divisorFreeOn (n a₁ a₂ B : ℕ) : Prop :=
  ∀ a ∈ Icc a₁ a₂, ∀ s ∈ Icc (2 * a + 1) B, s * s < n + a ^ 2 → ¬ (s ∣ n + a ^ 2)

private instance instDecidableDivisorFreeOn (n a₁ a₂ B : ℕ) :
    Decidable (divisorFreeOn n a₁ a₂ B) := by
  dsimp only [divisorFreeOn]
  infer_instance

private lemma isEulerIdoneal_of_block {s : Finset ℕ} {n K M B : ℕ}
    (hn : n ∈ s) (hmax : ∀ m ∈ s, m ≤ K) (hM : K < 3 * M ^ 2) (hB : K + M ^ 2 ≤ B ^ 2)
    (hchk : ∀ m ∈ s, 0 < m ∧ divisorFreeOn m 1 M B) :
    IsEulerIdoneal n := by
  have hnle : n ≤ K := hmax n hn
  rw [isEulerIdoneal_iff_forall_divisor_icc (M := M) (B := B) (by omega) (by omega)]
  exact hchk n hn

private lemma isEulerIdoneal_of_split3 {n m₁ m₂ M B : ℕ}
    (hn : 0 < n) (hM : n < 3 * M ^ 2) (hB : n + M ^ 2 ≤ B ^ 2)
    (h₁ : divisorFreeOn n 1 m₁ B) (h₂ : divisorFreeOn n (m₁ + 1) m₂ B)
    (h₃ : divisorFreeOn n (m₂ + 1) M B) :
    IsEulerIdoneal n := by
  rw [isEulerIdoneal_iff_forall_divisor_icc hM hB]
  refine ⟨hn, fun a ha s hs hsq ↦ ?_⟩
  rw [mem_Icc] at ha
  by_cases ha1 : a ≤ m₁
  · exact h₁ a (mem_Icc.mpr ⟨ha.1, ha1⟩) s hs hsq
  · by_cases ha2 : a ≤ m₂
    · exact h₂ a (mem_Icc.mpr ⟨by omega, ha2⟩) s hs hsq
    · exact h₃ a (mem_Icc.mpr ⟨by omega, ha.2⟩) s hs hsq

/-- Soundness of Euler's table: every element of `PaperLib.Nat.eulerIdonealFinset` is Euler
idoneal. -/
theorem isEulerIdoneal_of_mem_eulerIdonealFinset {n : ℕ} (hn : n ∈ eulerIdonealFinset) :
    IsEulerIdoneal n := by
  rw [eulerIdonealFinset_eq_blocks] at hn
  simp only [mem_union] at hn
  rcases hn with (((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11
  · have hb : 0 < n ∧ n < 11 := (by decide : ∀ m ∈ idonealBlock1, 0 < m ∧ m < 11) n h1
    exact isEulerIdoneal_of_lt_eleven hb.1 hb.2
  · exact isEulerIdoneal_of_block h2 (K := 45) (M := 4) (B := 8)
      (by decide) (by omega) (by omega) (by decide)
  · exact isEulerIdoneal_of_block h3 (K := 72) (M := 6) (B := 12)
      (by decide) (by omega) (by omega) (by decide)
  · exact isEulerIdoneal_of_block h4 (K := 105) (M := 6) (B := 12)
      (by decide) (by omega) (by omega) (by decide)
  · exact isEulerIdoneal_of_block h5 (K := 133) (M := 8) (B := 16)
      (by decide) (by omega) (by omega) (by decide)
  · exact isEulerIdoneal_of_block h6 (K := 190) (M := 8) (B := 16)
      (by decide) (by omega) (by omega) (by decide)
  · exact isEulerIdoneal_of_block h7 (K := 232) (M := 10) (B := 20)
      (by decide) (by omega) (by omega) (by decide)
  · exact isEulerIdoneal_of_block h8 (K := 253) (M := 10) (B := 20)
      (by decide) (by omega) (by omega) (by decide)
  · exact isEulerIdoneal_of_block h9 (K := 280) (M := 10) (B := 20)
      (by decide) (by omega) (by omega) (by decide)
  · simp only [idonealBlock10, mem_insert, mem_singleton] at h10
    rcases h10 with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      exact isEulerIdoneal_of_split3 (m₁ := 12) (m₂ := 12) (M := 12) (B := 24)
        (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
  · simp only [idonealBlock11, mem_insert, mem_singleton] at h11
    rcases h11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isEulerIdoneal_of_split3 (m₁ := 13) (m₂ := 13) (M := 13) (B := 26)
        (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
    · exact isEulerIdoneal_of_split3 (m₁ := 14) (m₂ := 14) (M := 14) (B := 27)
        (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
    · exact isEulerIdoneal_of_split3 (m₁ := 16) (m₂ := 16) (M := 16) (B := 32)
        (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
    · exact isEulerIdoneal_of_split3 (m₁ := 7) (m₂ := 17) (M := 17) (B := 34)
        (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
    · exact isEulerIdoneal_of_split3 (m₁ := 7) (m₂ := 22) (M := 22) (B := 43)
        (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
    · exact isEulerIdoneal_of_split3 (m₁ := 7) (m₂ := 22) (M := 22) (B := 43)
        (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
    · exact isEulerIdoneal_of_split3 (m₁ := 5) (m₂ := 12) (M := 25) (B := 50)
        (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)

/-- Zero does not belong to `PaperLib.Nat.eulerIdonealFinset`. -/
@[simp]
theorem zero_notMem_eulerIdonealFinset : 0 ∉ eulerIdonealFinset :=
  fun h ↦ not_isEulerIdoneal_zero (isEulerIdoneal_of_mem_eulerIdonealFinset h)

/-- A natural number is Euler idoneal if and only if it belongs to
`PaperLib.Nat.eulerIdonealFinset` or `PaperLib.Nat.residualIdonealSet`. -/
theorem isEulerIdoneal_iff_mem_eulerIdonealFinset_or_residualIdonealSet {n : ℕ} :
    IsEulerIdoneal n ↔ n ∈ eulerIdonealFinset ∨ n ∈ residualIdonealSet := by
  rw [mem_residualIdonealSet_iff]
  by_cases hmem : n ∈ eulerIdonealFinset
  · exact ⟨fun _ ↦ Or.inl hmem, fun _ ↦ isEulerIdoneal_of_mem_eulerIdonealFinset hmem⟩
  · exact ⟨fun hn ↦ Or.inr ⟨hn, hmem⟩, fun h ↦ h.elim (fun hm ↦ False.elim (hmem hm)) And.left⟩

/-- `PaperLib.Nat.eulerIdonealFinset` and `PaperLib.Nat.residualIdonealSet` are disjoint subsets of
`ℕ`. -/
theorem disjoint_eulerIdonealFinset_residualIdonealSet :
    Disjoint (eulerIdonealFinset : Set ℕ) residualIdonealSet := by
  rw [Set.disjoint_left]
  exact fun _ hn hres ↦ notMem_eulerIdonealFinset_of_mem_residualIdonealSet hres hn

private lemma mem_part1_of_isEulerIdoneal_icc {n a b M B : ℕ}
    (hn : IsEulerIdoneal n) (ha : a ≤ n) (hb : n ≤ b) (hM : b < 3 * M ^ 2)
    (hB : b + M ^ 2 ≤ B ^ 2)
    (hchk : ∀ m ∈ Icc a b, divisorFreeOn m 1 M B → m ∈ eulerIdonealPart1) :
    n ∈ eulerIdonealPart1 := by
  rw [isEulerIdoneal_iff_forall_divisor_icc (M := M) (B := B) (by omega) (by omega)] at hn
  exact hchk n (mem_Icc.mpr ⟨ha, hb⟩) hn.2

/-- Completeness up to `60`: every Euler idoneal number $n \le 60$ belongs to
`PaperLib.Nat.eulerIdonealFinset`. Checking up to `60` suffices to surpass the threshold `49`
needed for the modulo-`7` obstruction `PaperLib.Nat.mod_seven_mem_of_mem_residualIdonealSet`
while remaining well within fast kernel verification. -/
theorem mem_eulerIdonealFinset_of_isEulerIdoneal_of_le_sixty {n : ℕ}
    (hn : IsEulerIdoneal n) (hle : n ≤ 60) : n ∈ eulerIdonealFinset := by
  have hpos : 0 < n := hn.pos
  rw [eulerIdonealFinset_eq_parts]
  refine mem_union.mpr (Or.inl (mem_union.mpr (Or.inl ?_)))
  by_cases h10 : n ≤ 10
  · exact (by decide : ∀ m ∈ Icc 1 10, m ∈ eulerIdonealPart1) n (mem_Icc.mpr ⟨hpos, h10⟩)
  by_cases h28 : n ≤ 28
  · exact mem_part1_of_isEulerIdoneal_icc hn (a := 11) (b := 28) (M := 4) (B := 8)
      (by omega) h28 (by omega) (by omega) (by decide)
  by_cases h45 : n ≤ 45
  · exact mem_part1_of_isEulerIdoneal_icc hn (a := 29) (b := 45) (M := 4) (B := 8)
      (by omega) h45 (by omega) (by omega) (by decide)
  by_cases h52 : n ≤ 52
  · exact mem_part1_of_isEulerIdoneal_icc hn (a := 46) (b := 52) (M := 5) (B := 9)
      (by omega) h52 (by omega) (by omega) (by decide)
  · exact mem_part1_of_isEulerIdoneal_icc hn (a := 53) (b := 60) (M := 5) (B := 10)
      (by omega) hle (by omega) (by omega) (by decide)

/-- Every element $n$ of `PaperLib.Nat.residualIdonealSet` satisfies $61 \le n$. -/
theorem sixty_one_le_of_mem_residualIdonealSet {n : ℕ} (hn : n ∈ residualIdonealSet) :
    61 ≤ n := by
  by_contra hlt
  exact notMem_eulerIdonealFinset_of_mem_residualIdonealSet hn
    (mem_eulerIdonealFinset_of_isEulerIdoneal_of_le_sixty
      (isEulerIdoneal_of_mem_residualIdonealSet hn) (by omega))

/-- Every element $n$ of `PaperLib.Nat.residualIdonealSet` satisfies $49 \le n$. -/
theorem forty_nine_le_of_mem_residualIdonealSet {n : ℕ} (hn : n ∈ residualIdonealSet) :
    49 ≤ n := by
  have h61 := sixty_one_le_of_mem_residualIdonealSet hn
  omega

/-! ### Arithmetic-progression and modular obstructions -/

/-- Linear progression obstruction: if $n$ is Euler idoneal, $0 < a < b$, and
$a b + (a + b) b < n$, then $n \not\equiv a b \pmod{a + b}$. -/
theorem IsEulerIdoneal.mod_add_ne_mul_mod_of_lt {n a b : ℕ} (hn : IsEulerIdoneal n)
    (ha : 0 < a) (hb : a < b) (hlt : a * b + (a + b) * b < n) :
    n % (a + b) ≠ (a * b) % (a + b) := by
  intro hmod
  let c := n / (a + b) - (a * b) / (a + b)
  have hdiv1 := Nat.div_add_mod n (a + b)
  have hdiv2 := Nat.div_add_mod (a * b) (a + b)
  have hsub := Nat.mul_sub_left_distrib (a + b) (n / (a + b)) ((a * b) / (a + b))
  have hmul : a * b + (a + b) * c = n := by
    dsimp only [c]
    omega
  exact hn.ne_of_lt (c := c) ha hb (by nlinarith) (by linarith)

/-- Every Euler idoneal number $n \ge 9$ satisfies $n \bmod 3 \neq 2$. -/
theorem IsEulerIdoneal.mod_three_ne_two_of_nine_le {n : ℕ} (hn : IsEulerIdoneal n) (hle : 9 ≤ n) :
    n % 3 ≠ 2 :=
  hn.mod_add_ne_mul_mod_of_lt (a := 1) (b := 2) (by decide) (by decide) (by omega)

/-- No natural number $n \ge 9$ with $n \bmod 3 = 2$ is Euler idoneal. -/
theorem not_isEulerIdoneal_of_nine_le_of_mod_three_eq_two {n : ℕ} (hle : 9 ≤ n)
    (hmod : n % 3 = 2) : ¬ IsEulerIdoneal n :=
  fun hn ↦ hn.mod_three_ne_two_of_nine_le hle hmod

/-- Every Euler idoneal number $n \ge 16$ satisfies $n \bmod 4 \neq 3$. -/
theorem IsEulerIdoneal.mod_four_ne_three_of_sixteen_le {n : ℕ} (hn : IsEulerIdoneal n)
    (hle : 16 ≤ n) : n % 4 ≠ 3 :=
  hn.mod_add_ne_mul_mod_of_lt (a := 1) (b := 3) (by decide) (by decide) (by omega)

/-- Every Euler idoneal number $n \ge 33$ satisfies $n \bmod 6 \neq 2$. -/
theorem IsEulerIdoneal.mod_six_ne_two_of_thirty_three_le {n : ℕ} (hn : IsEulerIdoneal n)
    (hle : 33 ≤ n) : n % 6 ≠ 2 :=
  hn.mod_add_ne_mul_mod_of_lt (a := 2) (b := 4) (by decide) (by decide) (by omega)

/-- Every Euler idoneal number $n \ge 36$ satisfies $n \bmod 6 \neq 5$. -/
theorem IsEulerIdoneal.mod_six_ne_five_of_thirty_six_le {n : ℕ} (hn : IsEulerIdoneal n)
    (hle : 36 ≤ n) : n % 6 ≠ 5 :=
  hn.mod_add_ne_mul_mod_of_lt (a := 1) (b := 5) (by decide) (by decide) (by omega)

/-- Every Euler idoneal number $n \ge 41$ satisfies $n \bmod 7 \neq 5$. -/
theorem IsEulerIdoneal.mod_seven_ne_five_of_forty_one_le {n : ℕ} (hn : IsEulerIdoneal n)
    (hle : 41 ≤ n) : n % 7 ≠ 5 :=
  hn.mod_add_ne_mul_mod_of_lt (a := 3) (b := 4) (by decide) (by decide) (by omega)

/-- Every Euler idoneal number $n \ge 46$ satisfies $n \bmod 7 \neq 3$. -/
theorem IsEulerIdoneal.mod_seven_ne_three_of_forty_six_le {n : ℕ} (hn : IsEulerIdoneal n)
    (hle : 46 ≤ n) : n % 7 ≠ 3 :=
  hn.mod_add_ne_mul_mod_of_lt (a := 2) (b := 5) (by decide) (by decide) (by omega)

/-- Every Euler idoneal number $n \ge 49$ satisfies $n \bmod 7 \neq 6$. -/
theorem IsEulerIdoneal.mod_seven_ne_six_of_forty_nine_le {n : ℕ} (hn : IsEulerIdoneal n)
    (hle : 49 ≤ n) : n % 7 ≠ 6 :=
  hn.mod_add_ne_mul_mod_of_lt (a := 1) (b := 6) (by decide) (by decide) (by omega)

/-- Every Euler idoneal number $n \ge 49$ avoids `{3, 5, 6}` modulo `7`. -/
theorem IsEulerIdoneal.mod_seven_notMem_of_forty_nine_le {n : ℕ} (hn : IsEulerIdoneal n)
    (hle : 49 ≤ n) : n % 7 ∉ ({3, 5, 6} : Finset ℕ) := by
  have h3 := hn.mod_seven_ne_three_of_forty_six_le (by omega)
  have h5 := hn.mod_seven_ne_five_of_forty_one_le (by omega)
  have h6 := hn.mod_seven_ne_six_of_forty_nine_le hle
  simp only [mem_insert, mem_singleton]
  omega

/-- Every Euler idoneal number $n \ge 49$ has remainder modulo `7` in `{0, 1, 2, 4}`. -/
theorem IsEulerIdoneal.mod_seven_mem_of_forty_nine_le {n : ℕ} (hn : IsEulerIdoneal n)
    (hle : 49 ≤ n) : n % 7 ∈ ({0, 1, 2, 4} : Finset ℕ) := by
  have h3 := hn.mod_seven_ne_three_of_forty_six_le (by omega)
  have h5 := hn.mod_seven_ne_five_of_forty_one_le (by omega)
  have h6 := hn.mod_seven_ne_six_of_forty_nine_le hle
  simp only [mem_insert, mem_singleton]
  omega

/-- Every element $n$ of `PaperLib.Nat.residualIdonealSet` satisfies $n \bmod 3 \neq 2$. -/
theorem mod_three_ne_two_of_mem_residualIdonealSet {n : ℕ} (hn : n ∈ residualIdonealSet) :
    n % 3 ≠ 2 :=
  (isEulerIdoneal_of_mem_residualIdonealSet hn).mod_three_ne_two_of_nine_le
    (by have h49 := forty_nine_le_of_mem_residualIdonealSet hn; omega)

/-- Every element $n$ of `PaperLib.Nat.residualIdonealSet` satisfies $n \bmod 4 \neq 3$. -/
theorem mod_four_ne_three_of_mem_residualIdonealSet {n : ℕ} (hn : n ∈ residualIdonealSet) :
    n % 4 ≠ 3 :=
  (isEulerIdoneal_of_mem_residualIdonealSet hn).mod_four_ne_three_of_sixteen_le
    (by have h49 := forty_nine_le_of_mem_residualIdonealSet hn; omega)

/-- Every element $n$ of `PaperLib.Nat.residualIdonealSet` has remainder modulo `7` in
`{0, 1, 2, 4}`. -/
theorem mod_seven_mem_of_mem_residualIdonealSet {n : ℕ} (hn : n ∈ residualIdonealSet) :
    n % 7 ∈ ({0, 1, 2, 4} : Finset ℕ) :=
  (isEulerIdoneal_of_mem_residualIdonealSet hn).mod_seven_mem_of_forty_nine_le
    (forty_nine_le_of_mem_residualIdonealSet hn)

-- Sharpness and largest-known-element sanity checks for `PaperLib.Nat.IsEulerIdoneal`.
example : IsEulerIdoneal 1848 ∧ 1848 ∈ eulerIdonealFinset :=
  ⟨isEulerIdoneal_of_mem_eulerIdonealFinset (by simp [eulerIdonealFinset_def]),
   by simp [eulerIdonealFinset_def]⟩

example : IsEulerIdoneal 8 ∧ 8 % 3 = 2 ∧
    IsEulerIdoneal 15 ∧ 15 % 4 = 3 ∧
    IsEulerIdoneal 40 ∧ 40 % 7 = 5 ∧
    IsEulerIdoneal 45 ∧ 45 % 7 = 3 ∧
    IsEulerIdoneal 48 ∧ 48 % 7 = 6 :=
  ⟨isEulerIdoneal_of_mem_eulerIdonealFinset (by simp [eulerIdonealFinset_def]), rfl,
   isEulerIdoneal_of_mem_eulerIdonealFinset (by simp [eulerIdonealFinset_def]), rfl,
   isEulerIdoneal_of_mem_eulerIdonealFinset (by simp [eulerIdonealFinset_def]), rfl,
   isEulerIdoneal_of_mem_eulerIdonealFinset (by simp [eulerIdonealFinset_def]), rfl,
   isEulerIdoneal_of_mem_eulerIdonealFinset (by simp [eulerIdonealFinset_def]), rfl⟩

end PaperLib.Nat
