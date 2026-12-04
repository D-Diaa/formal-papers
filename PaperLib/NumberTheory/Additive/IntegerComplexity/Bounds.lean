module

public import PaperLib.NumberTheory.Additive.IntegerComplexity.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Data.Nat.Prime.Basic

/-!
# Logarithmic Bounds and Zero-Defect Integers for Mahler–Popken Complexity

This module proves the fundamental multiplicative and logarithmic inequalities for Mahler–Popken
integer complexity `PaperLib.Nat.integerComplexity`, exact complexity of powers of `3`, Arias de
Reyna's binary lower bound, and the Altman–Zelinsky integer defect together with its exact
zero-defect characterization.

Every declaration in this module is proved under standard Lean axioms.

## Main definitions

- `PaperLib.Nat.integerDefect`: the Altman–Zelinsky integer defect `δ(n) = ‖n‖ - 3 log₃(n)`
  together with `PaperLib.Nat.integerDefect_def`.

## Main results

- `PaperLib.Nat.add_pow_three_le_three_pow_add`,
  `PaperLib.Nat.AddMulExpr.IsUnary.eval_pow_three_le_three_pow_leafCount`,
  `PaperLib.Nat.pow_three_le_three_pow_integerComplexity`,
  `PaperLib.Nat.three_mul_logb_three_le_integerComplexity`: Selfridge–Mahler–Popken lower bounds
  `e.eval ^ 3 ≤ 3 ^ e.leafCount`, `n ^ 3 ≤ 3 ^ integerComplexity n`, and
  `3 * Real.logb 3 n ≤ integerComplexity n` for `1 ≤ n`.
- `PaperLib.Nat.integerComplexity_three_pow`: exact evaluation
  `integerComplexity (3 ^ k) = 3 * k` for `1 ≤ k`.
- `PaperLib.Nat.two_pow_integerComplexity_le_pow_three`,
  `PaperLib.Nat.integerComplexity_le_three_mul_logb_two`,
  `PaperLib.Nat.not_integerComplexity_one_le_three_mul_logb_two`: binary Horner upper bounds
  `2 ^ integerComplexity n ≤ n ^ 3` and `integerComplexity n ≤ 3 * Real.logb 2 n` for `2 ≤ n`,
  together with sharpness at `n = 1`.
- `PaperLib.Nat.AddMulExpr.IsUnary.eval_add_one_le_two_pow_leafCount`,
  `PaperLib.Nat.add_one_le_two_pow_integerComplexity`,
  `PaperLib.Nat.logb_two_add_one_le_integerComplexity`: Arias de Reyna's lower bounds
  `n + 1 ≤ 2 ^ integerComplexity n` and `Real.logb 2 (n + 1) ≤ integerComplexity n` for `1 ≤ n`.
- `PaperLib.Nat.integerDefect_zero`, `PaperLib.Nat.integerDefect_one`,
  `PaperLib.Nat.integerDefect_nonneg`, `PaperLib.Nat.integerDefect_mul_le`,
  `PaperLib.Nat.integerDefect_three_pow`, `PaperLib.Nat.integerDefect_eq_zero_iff`:
  nonnegativity, multiplicative subadditivity, and zero-defect characterization
  `δ(n) = 0 ↔ ∃ k ≥ 1, n = 3 ^ k` for `1 ≤ n`.

## References

- K. Mahler and J. Popken, *On a maximum problem in arithmetic*, Nieuw Arch. Wiskunde (3) **1**
  (1953), 1–15.
- R. K. Guy, *Some suspiciously simple sequences*, Amer. Math. Monthly **93** (1986), 186–190;
  and *Unsolved Problems in Number Theory*, 2nd ed., Springer, New York, 1994, Problem F26
  (DOI: 10.1007/978-1-4899-3585-4).
- W. de Melo and B. F. Svaiter, *The cost of computing integers*, Proc. Amer. Math. Soc. **124**
  (1996), 1377–1378 (DOI: 10.1090/S0002-9939-96-03173-5).
- J. Arias de Reyna, *Complejidad de los números naturales*, Gac. R. Soc. Mat. Esp. **3** (2000),
  230–250; and *Complexity of natural numbers*, Integers **24** (2024), Paper No. A19.
- H. Altman and J. Zelinsky, *Numbers with integer complexity close to the lower bound*,
  Integers **12** (2012), 1093–1125 (DOI: 10.1515/integers-2012-0031).
-/

public section

namespace PaperLib.Nat

/-! ### 1. Selfridge–Mahler–Popken Lower and Upper Bounds -/

private lemma add_pow_three_le_three_pow_add_of_le {a b j k : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (ha3 : a ^ 3 ≤ 3 ^ j) (hb3 : b ^ 3 ≤ 3 ^ k) :
    (a + b) ^ 3 ≤ 3 ^ (j + k) := by
  rcases eq_or_lt_of_le ha with rfl | ha2
  · rcases lt_trichotomy b 2 with hb1 | rfl | hb3_lt
    · have hb_eq : b = 1 := by omega
      subst hb_eq
      calc (1 + 1) ^ 3 = 8 := by decide
        _ ≤ 3 ^ 2 := by decide
        _ ≤ 3 ^ (j + k) := Nat.pow_le_pow_right (by decide) (by omega)
    · have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        subst hk1
        omega
      calc (1 + 2) ^ 3 = 3 ^ 3 := by decide
        _ ≤ 3 ^ (j + k) := Nat.pow_le_pow_right (by decide) (by omega)
    · obtain ⟨c, rfl⟩ : ∃ c, b = c + 3 := ⟨b - 3, by omega⟩
      have hpoly : (1 + (c + 3)) ^ 3 ≤ 3 * (c + 3) ^ 3 := by
        have hid : 3 * (c + 3) ^ 3 =
            (1 + (c + 3)) ^ 3 + (2 * c ^ 3 + 15 * c ^ 2 + 33 * c + 17) := by ring
        omega
      calc (1 + (c + 3)) ^ 3
          ≤ 3 * (c + 3) ^ 3 := hpoly
        _ ≤ 3 * 3 ^ k := Nat.mul_le_mul_left 3 hb3
        _ = 3 ^ (1 + k) := by rw [pow_add, pow_one]
        _ ≤ 3 ^ (j + k) := Nat.pow_le_pow_right (by decide) (by omega)
  · have ha_ge2 : 2 ≤ a := by omega
    have hb_ge2 : 2 ≤ b := by omega
    have hj2 : 2 ≤ j := by
      by_contra hlt
      have hj1 : j = 1 := by omega
      subst hj1
      have : 8 ≤ a ^ 3 := Nat.pow_le_pow_left ha_ge2 3
      omega
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      have : 8 ≤ b ^ 3 := Nat.pow_le_pow_left hb_ge2 3
      omega
    rcases eq_or_lt_of_le hj2 with rfl | hj3
    · have ha_eq2 : a = 2 := by
        by_contra hne
        have ha3_ge : 3 ≤ a := by omega
        have : 27 ≤ a ^ 3 := Nat.pow_le_pow_left ha3_ge 3
        norm_num at ha3
        omega
      subst ha_eq2
      obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
      have hpoly : (2 + (c + 2)) ^ 3 ≤ 9 * (c + 2) ^ 3 := by
        have hid : 9 * (c + 2) ^ 3 =
            (2 + (c + 2)) ^ 3 + (8 * c ^ 3 + 42 * c ^ 2 + 60 * c + 8) := by ring
        omega
      calc (2 + (c + 2)) ^ 3
          ≤ 9 * (c + 2) ^ 3 := hpoly
        _ ≤ 3 ^ 2 * 3 ^ k := Nat.mul_le_mul_left 9 hb3
        _ = 3 ^ (2 + k) := (pow_add 3 2 k).symm
    · rcases eq_or_lt_of_le hk2 with rfl | _hk3
      · have hb_eq2 : b = 2 := by
          by_contra hne
          have hb3_ge : 3 ≤ b := by omega
          have : 27 ≤ b ^ 3 := Nat.pow_le_pow_left hb3_ge 3
          norm_num at hb3
          omega
        subst hb_eq2
        have ha_eq2 : a = 2 := by omega
        subst ha_eq2
        calc (2 + 2) ^ 3 = 64 := by decide
          _ ≤ 3 ^ 4 := by decide
          _ ≤ 3 ^ (j + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      · calc (a + b) ^ 3
            ≤ (b + b) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          _ = 8 * b ^ 3 := by ring
          _ ≤ 3 ^ 3 * b ^ 3 := Nat.mul_le_mul_right (b ^ 3) (by decide)
          _ ≤ 3 ^ j * 3 ^ k := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hj3) hb3
          _ = 3 ^ (j + k) := (pow_add 3 j k).symm

/-- Cubic additive inequality under base-`3` leaf bounds: if `1 ≤ a, b, j, k` satisfy
`a ^ 3 ≤ 3 ^ j` and `b ^ 3 ≤ 3 ^ k`, then `(a + b) ^ 3 ≤ 3 ^ (j + k)`. -/
theorem add_pow_three_le_three_pow_add {a b j k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hj : 1 ≤ j)
    (hk : 1 ≤ k) (ha3 : a ^ 3 ≤ 3 ^ j) (hb3 : b ^ 3 ≤ 3 ^ k) :
    (a + b) ^ 3 ≤ 3 ^ (j + k) := by
  rcases le_total a b with hab | hba
  · exact add_pow_three_le_three_pow_add_of_le ha hab hj hk ha3 hb3
  · rw [Nat.add_comm a b, Nat.add_comm j k]
    exact add_pow_three_le_three_pow_add_of_le hb hba hk hj hb3 ha3

/-- **Mahler–Popken–Selfridge Tree Bound**: every unary arithmetic expression tree `e` satisfies
`e.eval ^ 3 ≤ 3 ^ e.leafCount`. -/
theorem AddMulExpr.IsUnary.eval_pow_three_le_three_pow_leafCount {e : AddMulExpr}
    (he : e.IsUnary) : e.eval ^ 3 ≤ 3 ^ e.leafCount := by
  induction e with
  | leaf val =>
    rw [AddMulExpr.isUnary_leaf] at he
    subst he
    simp only [AddMulExpr.eval_leaf, AddMulExpr.leafCount_leaf]
    decide
  | add e₁ e₂ ih₁ ih₂ =>
    obtain ⟨he₁, he₂⟩ := (AddMulExpr.isUnary_add e₁ e₂).mp he
    simp only [AddMulExpr.eval_add, AddMulExpr.leafCount_add]
    exact add_pow_three_le_three_pow_add he₁.one_le_eval he₂.one_le_eval e₁.one_le_leafCount
      e₂.one_le_leafCount (ih₁ he₁) (ih₂ he₂)
  | mul e₁ e₂ ih₁ ih₂ =>
    obtain ⟨he₁, he₂⟩ := (AddMulExpr.isUnary_mul e₁ e₂).mp he
    simp only [AddMulExpr.eval_mul, AddMulExpr.leafCount_mul, mul_pow, pow_add]
    exact Nat.mul_le_mul (ih₁ he₁) (ih₂ he₂)

/-- **Selfridge–Mahler–Popken Lower Bound (`ℕ` form)**: for every positive integer `1 ≤ n`,
`n ^ 3 ≤ 3 ^ integerComplexity n`. -/
theorem pow_three_le_three_pow_integerComplexity {n : ℕ} (hn : 1 ≤ n) :
    n ^ 3 ≤ 3 ^ integerComplexity n := by
  obtain ⟨e, he, rfl, hleaf⟩ := exists_isUnary_eval_eq_and_leafCount_eq hn
  rw [← hleaf]
  exact he.eval_pow_three_le_three_pow_leafCount

/-- **Selfridge–Mahler–Popken Lower Bound (logarithmic form)**: for every positive integer `1 ≤ n`,
`3 * Real.logb 3 n ≤ integerComplexity n`. -/
theorem three_mul_logb_three_le_integerComplexity {n : ℕ} (hn : 1 ≤ n) :
    3 * Real.logb 3 (n : ℝ) ≤ (integerComplexity n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ 3 ≤ (3 : ℝ) ^ integerComplexity n := by
    exact_mod_cast pow_three_le_three_pow_integerComplexity hn
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3) (pow_pos hn_pos 3) hpow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 3)] at hlog
  simpa using hlog

/-- Exact Mahler–Popken complexity of powers of `3`: `integerComplexity (3 ^ k) = 3 * k` for every
`1 ≤ k`. -/
@[simp, grind =]
theorem integerComplexity_three_pow {k : ℕ} (hk : 1 ≤ k) :
    integerComplexity (3 ^ k) = 3 * k := by
  apply le_antisymm
  · induction k with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have hm1 : 1 ≤ m := by omega
        calc integerComplexity (3 ^ (m + 1))
            = integerComplexity (3 ^ m * 3) := by rw [pow_succ]
          _ ≤ integerComplexity (3 ^ m) + integerComplexity 3 :=
              integerComplexity_mul_le (Nat.one_le_pow m 3 (by decide)) (by decide)
          _ ≤ 3 * m + 3 := by
              rw [integerComplexity_three]
              exact Nat.add_le_add_right (ih hm1) 3
          _ = 3 * (m + 1) := by ring
  · have h3k_pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    have hpow := pow_three_le_three_pow_integerComplexity h3k_pos
    rw [← pow_mul, Nat.mul_comm k 3] at hpow
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hpow

/-- **Binary Upper Bound (`ℕ` form)**: for every integer `2 ≤ n`,
`2 ^ integerComplexity n ≤ n ^ 3`. -/
theorem two_pow_integerComplexity_le_pow_three {n : ℕ} (hn : 2 ≤ n) :
    2 ^ integerComplexity n ≤ n ^ 3 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_trichotomy n 3 with hn2 | rfl | hn4
    · have hn_eq : n = 2 := by omega
      subst hn_eq
      simp
    · simp
    · set m := n / 2
      have hm_ge2 : 2 ≤ m := by omega
      have hm_lt : m < n := by omega
      have ihm : 2 ^ integerComplexity m ≤ m ^ 3 := ih m hm_lt hm_ge2
      have hmod : n = 2 * m ∨ n = 2 * m + 1 := by omega
      rcases hmod with h_even | h_odd
      · have hcomp : integerComplexity n ≤ 2 + integerComplexity m := by
          rw [h_even]
          simpa using integerComplexity_mul_le (n := 2) (m := m) (by decide) (by omega)
        calc 2 ^ integerComplexity n
            ≤ 2 ^ (2 + integerComplexity m) := Nat.pow_le_pow_right (by decide) hcomp
          _ = 4 * 2 ^ integerComplexity m := by rw [pow_add]; rfl
          _ ≤ 4 * m ^ 3 := Nat.mul_le_mul_left 4 ihm
          _ ≤ 8 * m ^ 3 := Nat.mul_le_mul_right (m ^ 3) (by decide)
          _ = (2 * m) ^ 3 := by ring
          _ = n ^ 3 := by rw [← h_even]
      · have hcomp : integerComplexity n ≤ 3 + integerComplexity m := by
          rw [h_odd]
          calc integerComplexity (2 * m + 1)
              ≤ integerComplexity (2 * m) + integerComplexity 1 :=
                integerComplexity_add_le (by omega) le_rfl
            _ ≤ (integerComplexity 2 + integerComplexity m) + integerComplexity 1 :=
                Nat.add_le_add_right (integerComplexity_mul_le (by decide) (by omega)) _
            _ = 3 + integerComplexity m := by
                rw [integerComplexity_two, integerComplexity_one]
                omega
        calc 2 ^ integerComplexity n
            ≤ 2 ^ (3 + integerComplexity m) := Nat.pow_le_pow_right (by decide) hcomp
          _ = 8 * 2 ^ integerComplexity m := by rw [pow_add]; rfl
          _ ≤ 8 * m ^ 3 := Nat.mul_le_mul_left 8 ihm
          _ = (2 * m) ^ 3 := by ring
          _ ≤ (2 * m + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          _ = n ^ 3 := by rw [← h_odd]

/-- **Binary Upper Bound (logarithmic form)**: for every integer `2 ≤ n`,
`integerComplexity n ≤ 3 * Real.logb 2 n`. -/
theorem integerComplexity_le_three_mul_logb_two {n : ℕ} (hn : 2 ≤ n) :
    (integerComplexity n : ℝ) ≤ 3 * Real.logb 2 (n : ℝ) := by
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ integerComplexity n := by positivity
  have hpow : (2 : ℝ) ^ integerComplexity n ≤ (n : ℝ) ^ 3 := by
    exact_mod_cast two_pow_integerComplexity_le_pow_three hn
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) h2_pos hpow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog
  simpa using hlog

/-- Sharpness of `2 ≤ n` in `PaperLib.Nat.integerComplexity_le_three_mul_logb_two`: at `n = 1`,
`integerComplexity 1 = 1 > 0 = 3 * Real.logb 2 1`. -/
theorem not_integerComplexity_one_le_three_mul_logb_two :
    ¬ ((integerComplexity 1 : ℝ) ≤ 3 * Real.logb 2 (1 : ℝ)) := by
  simp

/-! ### 2. Arias de Reyna's Lower Bound -/

/-- **Arias de Reyna's Tree Bound**: every unary expression tree `e` satisfies
`e.eval + 1 ≤ 2 ^ e.leafCount`. -/
theorem AddMulExpr.IsUnary.eval_add_one_le_two_pow_leafCount {e : AddMulExpr}
    (he : e.IsUnary) : e.eval + 1 ≤ 2 ^ e.leafCount := by
  induction e with
  | leaf val =>
    rw [AddMulExpr.isUnary_leaf] at he
    subst he
    simp only [AddMulExpr.eval_leaf, AddMulExpr.leafCount_leaf]
    decide
  | add e₁ e₂ ih₁ ih₂ =>
    obtain ⟨he₁, he₂⟩ := (AddMulExpr.isUnary_add e₁ e₂).mp he
    have ha : 1 ≤ e₁.eval := he₁.one_le_eval
    have hb : 1 ≤ e₂.eval := he₂.one_le_eval
    have hmul : (e₁.eval + 1) * (e₂.eval + 1) ≤ 2 ^ e₁.leafCount * 2 ^ e₂.leafCount :=
      Nat.mul_le_mul (ih₁ he₁) (ih₂ he₂)
    have hid : (e₁.eval + 1) * (e₂.eval + 1) = e₁.eval * e₂.eval + e₁.eval + e₂.eval + 1 := by
      ring
    have hab : 1 ≤ e₁.eval * e₂.eval := Nat.mul_pos ha hb
    simp only [AddMulExpr.eval_add, AddMulExpr.leafCount_add, pow_add]
    omega
  | mul e₁ e₂ ih₁ ih₂ =>
    obtain ⟨he₁, he₂⟩ := (AddMulExpr.isUnary_mul e₁ e₂).mp he
    have hmul : (e₁.eval + 1) * (e₂.eval + 1) ≤ 2 ^ e₁.leafCount * 2 ^ e₂.leafCount :=
      Nat.mul_le_mul (ih₁ he₁) (ih₂ he₂)
    have hid : (e₁.eval + 1) * (e₂.eval + 1) = e₁.eval * e₂.eval + e₁.eval + e₂.eval + 1 := by
      ring
    simp only [AddMulExpr.eval_mul, AddMulExpr.leafCount_mul, pow_add]
    omega

/-- **Arias de Reyna's Lower Bound (`ℕ` form)**: for every positive integer `1 ≤ n`,
`n + 1 ≤ 2 ^ integerComplexity n`. -/
theorem add_one_le_two_pow_integerComplexity {n : ℕ} (hn : 1 ≤ n) :
    n + 1 ≤ 2 ^ integerComplexity n := by
  obtain ⟨e, he, rfl, hleaf⟩ := exists_isUnary_eval_eq_and_leafCount_eq hn
  rw [← hleaf]
  exact he.eval_add_one_le_two_pow_leafCount

/-- **Arias de Reyna's Lower Bound (logarithmic form)**: for every positive integer `1 ≤ n`,
`Real.logb 2 (n + 1) ≤ integerComplexity n`. -/
theorem logb_two_add_one_le_integerComplexity {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 ((n : ℝ) + 1) ≤ (integerComplexity n : ℝ) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpow : (n : ℝ) + 1 ≤ (2 : ℝ) ^ integerComplexity n := by
    exact_mod_cast add_one_le_two_pow_integerComplexity hn
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hn1_pos hpow
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog
  simpa using hlog

/-! ### 3. Altman–Zelinsky Integer Defect -/

/-- **Altman–Zelinsky integer defect** `δ(n) := ‖n‖ - 3 log₃(n)`. -/
noncomputable def integerDefect (n : ℕ) : ℝ :=
  (integerComplexity n : ℝ) - 3 * Real.logb 3 (n : ℝ)

/-- Definitional formula for `PaperLib.Nat.integerDefect`. -/
theorem integerDefect_def (n : ℕ) :
    integerDefect n = (integerComplexity n : ℝ) - 3 * Real.logb 3 (n : ℝ) := by
  rfl

@[simp, grind =]
theorem integerDefect_zero : integerDefect 0 = 0 := by
  simp [integerDefect_def]

@[simp, grind =]
theorem integerDefect_one : integerDefect 1 = 1 := by
  simp [integerDefect_def]

/-- Nonnegativity of the Altman–Zelinsky integer defect for every `1 ≤ n`. -/
theorem integerDefect_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ integerDefect n := by
  rw [integerDefect_def]
  linarith [three_mul_logb_three_le_integerComplexity hn]

/-- Multiplicative subadditivity of the Altman–Zelinsky integer defect on positive integers. -/
theorem integerDefect_mul_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    integerDefect (n * m) ≤ integerDefect n + integerDefect m := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hmul : (integerComplexity (n * m) : ℝ) ≤
      (integerComplexity n : ℝ) + (integerComplexity m : ℝ) := by
    exact_mod_cast integerComplexity_mul_le hn hm
  rw [integerDefect_def, integerDefect_def, integerDefect_def, Nat.cast_mul,
    Real.logb_mul hn0 hm0]
  linarith

/-- Every positive power `3 ^ k` (`1 ≤ k`) has zero Altman–Zelinsky defect. -/
@[simp, grind =]
theorem integerDefect_three_pow {k : ℕ} (hk : 1 ≤ k) : integerDefect (3 ^ k) = 0 := by
  rw [integerDefect_def, integerComplexity_three_pow hk, Nat.cast_pow, Real.logb_pow]
  push_cast
  rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 3)]
  ring

/-- **Altman–Zelinsky Zero-Defect Characterization**: for every `1 ≤ n`, `integerDefect n = 0` if
and only if `n = 3 ^ k` for some `1 ≤ k`. -/
theorem integerDefect_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) :
    integerDefect n = 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 3 ^ k := by
  constructor
  · intro h0
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlog_eq : Real.logb 3 ((n : ℝ) ^ 3) =
        Real.logb 3 ((3 : ℝ) ^ integerComplexity n) := by
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 3)]
      rw [integerDefect_def] at h0
      push_cast
      linarith
    have hpow_real : (n : ℝ) ^ 3 = (3 : ℝ) ^ integerComplexity n := by
      have h13 : (1 : ℝ) < 3 := by norm_num
      have h3_pos : (0 : ℝ) < (3 : ℝ) ^ integerComplexity n := by positivity
      exact le_antisymm
        ((Real.logb_le_logb h13 (pow_pos hn_pos 3) h3_pos).mp hlog_eq.le)
        ((Real.logb_le_logb h13 h3_pos (pow_pos hn_pos 3)).mp hlog_eq.ge)
    have hpow_nat : n ^ 3 = 3 ^ integerComplexity n := by exact_mod_cast hpow_real
    have hdvd : n ∣ 3 ^ integerComplexity n := by
      rw [← hpow_nat]
      exact ⟨n ^ 2, by ring⟩
    obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd
    refine ⟨k, ?_, rfl⟩
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    norm_num at h0
  · rintro ⟨k, hk1, rfl⟩
    exact integerDefect_three_pow hk1

end PaperLib.Nat
