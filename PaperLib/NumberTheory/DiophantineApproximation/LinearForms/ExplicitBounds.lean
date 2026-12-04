module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Tactic
public import PaperLib.NumberTheory.DiophantineApproximation.LinearForms.WeilHeightSiegel
public import PaperLib.NumberTheory.DiophantineApproximation.LinearForms.MultiplicityEstimateCore1
public import PaperLib.NumberTheory.DiophantineApproximation.LinearForms.MultiplicityEstimate
public import PaperLib.NumberTheory.DiophantineApproximation.LinearForms.BakerExtrapolationCore1
public import PaperLib.NumberTheory.DiophantineApproximation.LinearForms.BakerExtrapolation

@[expose] public section

namespace PaperLib.NumberTheory.DiophantineApproximation.LinearForms.ExplicitBounds

open PaperLib.NumberTheory.DiophantineApproximation.LinearForms.WeilHeightSiegel
open PaperLib.NumberTheory.DiophantineApproximation.LinearForms.MultiplicityEstimate
open PaperLib.NumberTheory.DiophantineApproximation.LinearForms.BakerExtrapolation

/-!
# Explicit Lower Bounds for Linear Forms in Logarithms

This module formalizes the canonical explicit constants, modified heights, parameter
optimizations, Kummer descent reductions, and final contradiction arguments yielding explicit
lower bounds for nonzero linear forms in logarithms `Λ = ∑ i, b i * logα i`:

1. **Baker-Wüstholz explicit bound**:
   `log ‖Λ‖ > -C_BW(n, d) * (∏ i, h'(α_i)) * log(max(B, e))`,
   with `C_BW(n, d) = 18 * (n + 1)! * n^(n + 1) * (32 * d)^(n + 2) * log(2 * n * d)` and
   `h'(α) = max(h(α), ‖log α‖ / d, 1 / d)`.
2. **Matveev explicit bound**:
   `log ‖Λ‖ > -1.4 * 30^(n + 3) * n^(9/2) * D^2 * (1 + log D) * (∏ i, A_i) * (1 + log(max(B, 1)))`,
   with `A_i = max(D * h(α_i), ‖log α_i‖, 0.16) = modifiedLogHeight α_i logα_i`.

We establish:
- Positivity, monotonicity, and height comparison properties of both bounds.
- A quantitative comparison theorem showing that for all `n ≥ 2` and `D ≥ 1`, Matveev's
  constant multiplied by `D^n` is strictly smaller than the Baker-Wüstholz constant.
- Unconditional explicit Baker-Wüstholz and Matveev lower bounds for single logarithms (`n = 1`)
  over arbitrary number fields via Liouville's inequality.
- Kummer descent reduction transferring lower bounds from primitive exponent vectors.
- The analytic extrapolation + Liouville + multiplicity-estimate contradiction engine and
  explicit parameter-balance inequalities for both Baker-Wüstholz and Matveev parameter systems.
- Applications to explicit lower bounds for `|∏ i, α_i ^ b_i - 1|`.
-/

/-! ### Section 1: Modified Heights and Canonical Explicit Constants -/

/-- The Baker-Wüstholz modified height `h'(α) = max(h(α), ‖log α‖ / d, 1 / d)` for an element
`α` of a number field `K` of degree `d = [K : ℚ]` with chosen logarithm `logα : ℂ`. -/
noncomputable def bwModifiedHeight {K : Type*} [Field K] [NumberField K]
    (α : K) (logα : ℂ) : ℝ :=
  max (weilHeight α) (max (‖logα‖ / (Module.finrank ℚ K : ℝ))
    (1 / (Module.finrank ℚ K : ℝ)))

/-- The Baker-Wüstholz modified height is strictly positive. -/
lemma bwModifiedHeight_pos {K : Type*} [Field K] [NumberField K]
    (α : K) (logα : ℂ) : 0 < bwModifiedHeight α logα := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  exact lt_of_lt_of_le (by positivity)
    (le_trans (le_max_right _ _) (le_max_right _ _))

/-- The absolute Weil height is bounded above by the Baker-Wüstholz modified height. -/
lemma weilHeight_le_bwModifiedHeight {K : Type*} [Field K] [NumberField K]
    (α : K) (logα : ℂ) : weilHeight α ≤ bwModifiedHeight α logα :=
  le_max_left _ _

/-- `‖logα‖ / [K : ℚ]` is bounded above by `bwModifiedHeight α logα`. -/
lemma norm_log_div_degree_le_bwModifiedHeight {K : Type*} [Field K] [NumberField K]
    (α : K) (logα : ℂ) :
    ‖logα‖ / (Module.finrank ℚ K : ℝ) ≤ bwModifiedHeight α logα :=
  le_trans (le_max_left _ _) (le_max_right _ _)

/-- `1 / [K : ℚ]` is bounded above by `bwModifiedHeight α logα`. -/
lemma inv_degree_le_bwModifiedHeight {K : Type*} [Field K] [NumberField K]
    (α : K) (logα : ℂ) :
    1 / (Module.finrank ℚ K : ℝ) ≤ bwModifiedHeight α logα :=
  le_trans (le_max_right _ _) (le_max_right _ _)

/-- Matveev's `modifiedLogHeight` is bounded above by `[K : ℚ] * bwModifiedHeight α logα`. -/
lemma modifiedLogHeight_le_degree_mul_bwModifiedHeight {K : Type*} [Field K] [NumberField K]
    (α : K) (logα : ℂ) :
    modifiedLogHeight α logα ≤ (Module.finrank ℚ K : ℝ) * bwModifiedHeight α logα := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have h1 : (Module.finrank ℚ K : ℝ) * weilHeight α ≤
      (Module.finrank ℚ K : ℝ) * bwModifiedHeight α logα :=
    mul_le_mul_of_nonneg_left (weilHeight_le_bwModifiedHeight α logα) hd.le
  have h2 : ‖logα‖ ≤ (Module.finrank ℚ K : ℝ) * bwModifiedHeight α logα := by
    calc ‖logα‖
        = (Module.finrank ℚ K : ℝ) * (‖logα‖ / (Module.finrank ℚ K : ℝ)) :=
          (mul_div_cancel₀ ‖logα‖ hd.ne').symm
      _ ≤ (Module.finrank ℚ K : ℝ) * bwModifiedHeight α logα :=
          mul_le_mul_of_nonneg_left (norm_log_div_degree_le_bwModifiedHeight α logα) hd.le
  have h3 : (0.16 : ℝ) ≤ (Module.finrank ℚ K : ℝ) * bwModifiedHeight α logα := by
    calc (0.16 : ℝ) ≤ 1 := by norm_num
      _ = (Module.finrank ℚ K : ℝ) * (1 / (Module.finrank ℚ K : ℝ)) :=
          (mul_div_cancel₀ 1 hd.ne').symm
      _ ≤ (Module.finrank ℚ K : ℝ) * bwModifiedHeight α logα :=
          mul_le_mul_of_nonneg_left (inv_degree_le_bwModifiedHeight α logα) hd.le
  simp only [modifiedLogHeight, modifiedHeight, max_le_iff]
  repeat' constructor
  all_goals first | exact h1 | exact h2 | exact h3

/-- A product of Baker-Wüstholz modified heights is strictly positive. -/
lemma prod_bwModifiedHeight_pos {K : Type*} [Field K] [NumberField K]
    {ι : Type*} (s : Finset ι) (α : ι → K) (logα : ι → ℂ) :
    0 < ∏ i ∈ s, bwModifiedHeight (α i) (logα i) :=
  Finset.prod_pos fun i _ => bwModifiedHeight_pos (α i) (logα i)

/-- The canonical Baker-Wüstholz explicit constant
`C_BW(n, d) = 18 * (n + 1)! * n^(n + 1) * (32 * d)^(n + 2) * log(2 * n * d)`. -/
noncomputable def bwConst (n d : ℕ) : ℝ :=
  18 * ((n + 1).factorial : ℝ) * (n : ℝ) ^ (n + 1) *
    ((32 * d : ℝ) ^ (n + 2)) * Real.log (2 * (n : ℝ) * (d : ℝ))

/-- The Baker-Wüstholz explicit lower bound magnitude
`C_BW(n, d) * (∏ i, h'_i) * log(max(B, e))`. -/
noncomputable def bwBound (n d : ℕ) (h' : Fin n → ℝ) (B : ℝ) : ℝ :=
  bwConst n d * (∏ i : Fin n, h' i) * Real.log (max B (Real.exp 1))

/-- Positivity of `bwConst n d` for `1 ≤ n` and `1 ≤ d`. -/
lemma bwConst_pos {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) : 0 < bwConst n d := by
  unfold bwConst
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hfac : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hlog : 0 < Real.log (2 * (n : ℝ) * (d : ℝ)) := by
    apply Real.log_pos
    nlinarith
  positivity

/-- Positivity of `bwBound n d h' B` when `1 ≤ n`, `1 ≤ d`,
    and all modified heights are positive. -/
lemma bwBound_pos {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {h' : Fin n → ℝ}
    (hh' : ∀ i, 0 < h' i) (B : ℝ) : 0 < bwBound n d h' B := by
  unfold bwBound
  have h1 : 0 < bwConst n d := bwConst_pos hn hd
  have h2 : 0 < ∏ i : Fin n, h' i := Finset.prod_pos fun i _ => hh' i
  have h3 : 0 < Real.log (max B (Real.exp 1)) := by
    have hlog : Real.log (Real.exp 1) ≤ Real.log (max B (Real.exp 1)) :=
      Real.log_le_log (Real.exp_pos 1) (le_max_right B (Real.exp 1))
    rw [Real.log_exp] at hlog
    linarith
  exact mul_pos (mul_pos h1 h2) h3

/-- Monotonicity of `bwBound` in the coefficient height `B`. -/
lemma bwBound_mono_B {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {h' : Fin n → ℝ}
    (hh' : ∀ i, 0 < h' i) {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) :
    bwBound n d h' B₁ ≤ bwBound n d h' B₂ := by
  unfold bwBound
  have hc : 0 ≤ bwConst n d := (bwConst_pos hn hd).le
  have hp : 0 ≤ ∏ i : Fin n, h' i := Finset.prod_nonneg fun i _ => (hh' i).le
  have hlog : Real.log (max B₁ (Real.exp 1)) ≤ Real.log (max B₂ (Real.exp 1)) :=
    Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 1) (le_max_right _ _)) (max_le_max_right _ hB)
  exact mul_le_mul_of_nonneg_left hlog (mul_nonneg hc hp)

/-- Explicit lower bound for `bwConst 1 d` in terms of `d`. -/
lemma bwConst_one_ge {d : ℕ} (hd : 1 ≤ d) :
    100000 * (d : ℝ) ^ 3 ≤ bwConst 1 d := by
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / 2)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h
    linarith
  have hlog : (1 / 2 : ℝ) ≤ Real.log (2 * (d : ℝ)) := by
    refine le_trans hlog2 (Real.log_le_log (by norm_num) ?_)
    linarith
  unfold bwConst
  simp only [Nat.cast_one]
  have hd3 : (0 : ℝ) ≤ (d : ℝ) ^ 3 := by positivity
  have hfac : ((1 + 1).factorial : ℝ) = 2 := by norm_num
  have h1 : (1 : ℝ) ^ (1 + 1) = 1 := by norm_num
  have h2 : 2 * (1 : ℝ) * (d : ℝ) = 2 * (d : ℝ) := by ring
  have h3 : (32 * (d : ℝ)) ^ (1 + 2) = 32768 * (d : ℝ) ^ 3 := by ring
  rw [hfac, h1, h2, h3]
  nlinarith

/-- The canonical Matveev explicit constant
`C_M(n, D) = 1.4 * 30^(n + 3) * n^(9/2) * D^2 * (1 + log D)`. -/
noncomputable def matveevConst (n D : ℕ) : ℝ :=
  (1.4 : ℝ) * (30 : ℝ) ^ (n + 3) * ((n : ℝ) ^ ((9 : ℝ) / 2)) *
    ((D : ℝ) ^ 2) * (1 + Real.log (D : ℝ))

/-- The Matveev explicit lower bound magnitude
`C_M(n, D) * (∏ i, A_i) * (1 + log(max(B, 1)))`. -/
noncomputable def matveevBound (n D : ℕ) (A : Fin n → ℝ) (B : ℝ) : ℝ :=
  matveevConst n D * (∏ i : Fin n, A i) * (1 + Real.log (max B 1))

/-- Positivity of `matveevConst n D` for `1 ≤ n` and `1 ≤ D`. -/
lemma matveevConst_pos {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) : 0 < matveevConst n D := by
  unfold matveevConst
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD' : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
  positivity

/-- Positivity of `matveevBound n D A B` when `1 ≤ n`, `1 ≤ D`, and all `A_i > 0`. -/
lemma matveevBound_pos {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) {A : Fin n → ℝ}
    (hA : ∀ i, 0 < A i) (B : ℝ) : 0 < matveevBound n D A B := by
  unfold matveevBound
  have hc : 0 < matveevConst n D := matveevConst_pos hn hD
  have hp : 0 < ∏ i : Fin n, A i := Finset.prod_pos fun i _ => hA i
  have hl : 0 ≤ Real.log (max B 1) := Real.log_nonneg (le_max_right B 1)
  positivity

/-- Monotonicity of `matveevBound` in the coefficient height `B`. -/
lemma matveevBound_mono_B {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) {A : Fin n → ℝ}
    (hA : ∀ i, 0 < A i) {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) :
    matveevBound n D A B₁ ≤ matveevBound n D A B₂ := by
  unfold matveevBound
  have hC : 0 ≤ matveevConst n D * ∏ i : Fin n, A i :=
    mul_nonneg (le_of_lt (matveevConst_pos hn hD))
      (le_of_lt (Finset.prod_pos fun i _ => hA i))
  have hlog : Real.log (max B₁ 1) ≤ Real.log (max B₂ 1) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right B₁ 1)) (max_le_max_right 1 hB)
  exact mul_le_mul_of_nonneg_left (by linarith) hC

/-- Explicit lower bound for `matveevConst 1 D` in terms of `D`. -/
lemma matveevConst_one_ge {D : ℕ} (hD : 1 ≤ D) :
    1000000 * (D : ℝ) ^ 2 ≤ matveevConst 1 D := by
  unfold matveevConst
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
  have hlog : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hD1
  have hD2 : (0 : ℝ) ≤ (D : ℝ) ^ 2 := by positivity
  simp only [Nat.cast_one, Real.one_rpow, mul_one]
  nlinarith

/-- Matveev's logarithmic factor `1 + log B` equals `log (e * B)` for `B > 0`. -/
lemma one_add_log_eq_log_exp_mul {B : ℝ} (hB : 0 < B) :
    1 + Real.log B = Real.log (Real.exp 1 * B) := by
  rw [Real.log_mul (Real.exp_pos 1).ne' hB.ne', Real.log_exp]

/-! ### Section 2: Quantitative Comparison of Baker-Wüstholz and Matveev Constants -/

/-- Auxiliary factorial-power growth bound comparing the `n`-dependent parts of Matveev's
and Baker-Wüstholz's constants for all `n ≥ 2`. -/
lemma matveev_n_factor_lt_bw_n_factor {n : ℕ} (hn : 2 ≤ n) :
    (1.4 : ℝ) * (30 : ℝ) ^ (n + 3) * ((n : ℝ) ^ ((9 : ℝ) / 2)) <
      18 * ((n + 1).factorial : ℝ) * (n : ℝ) ^ (n + 1) * (32 : ℝ) ^ (n + 2) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h2 : (2 : ℝ) ^ ((9 : ℝ) / 2) < 24 := by
      have hsq : ((2 : ℝ) ^ ((9 : ℝ) / 2)) ^ 2 < (24 : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((9 : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
        have h9 : ((9 : ℝ) / 2) * (2 : ℕ) = (9 : ℕ) := by norm_num
        rw [h9, Real.rpow_natCast]
        norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((9 : ℝ) / 2)]
    have hf : ((2 + 1).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hf]
    norm_num at *
    linarith
  | succ n hn ih =>
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hratio : (((n + 1 : ℕ) : ℝ) ^ ((9 : ℝ) / 2)) ≤ 8 * ((n : ℝ) ^ ((9 : ℝ) / 2)) := by
      have hdiv : ((n + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 3 / 2 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        push_cast
        linarith
      have hpow : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ ((9 : ℝ) / 2) ≤ 8 := by
        calc (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ ((9 : ℝ) / 2)
            ≤ (3 / 2 : ℝ) ^ ((9 : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
          _ ≤ (3 / 2 : ℝ) ^ ((5 : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = (3 / 2 : ℝ) ^ (5 : ℕ) := Real.rpow_natCast (3 / 2 : ℝ) 5
          _ ≤ 8 := by norm_num
      have hmul : ((n + 1 : ℕ) : ℝ) = (n : ℝ) * (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
        field_simp
      rw [hmul, Real.mul_rpow (by positivity) (by positivity)]
      nlinarith [Real.rpow_nonneg hn_pos.le ((9 : ℝ) / 2)]
    have hLHS : (1.4 : ℝ) * (30 : ℝ) ^ (n + 1 + 3) * (((n + 1 : ℕ) : ℝ) ^ ((9 : ℝ) / 2)) ≤
        240 * ((1.4 : ℝ) * (30 : ℝ) ^ (n + 3) * ((n : ℝ) ^ ((9 : ℝ) / 2))) := by
      have hpow30 : (30 : ℝ) ^ (n + 1 + 3) = 30 * (30 : ℝ) ^ (n + 3) := by
        rw [show n + 1 + 3 = (n + 3) + 1 by omega, pow_succ]
        ring
      rw [hpow30]
      nlinarith [hratio, show (0 : ℝ) ≤ (1.4 : ℝ) * (30 : ℝ) ^ (n + 3) by positivity]
    have hRHS : 240 * (18 * ((n + 1).factorial : ℝ) * (n : ℝ) ^ (n + 1) * (32 : ℝ) ^ (n + 2)) ≤
        18 * ((n + 1 + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (n + 1 + 1) *
          (32 : ℝ) ^ (n + 1 + 2) := by
      calc 240 * (18 * ((n + 1).factorial : ℝ) * (n : ℝ) ^ (n + 1) * (32 : ℝ) ^ (n + 2))
          ≤ (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * 32) *
              (18 * ((n + 1).factorial : ℝ) * (n : ℝ) ^ (n + 1) * (32 : ℝ) ^ (n + 2)) := by
            gcongr
            push_cast
            nlinarith
        _ ≤ (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * 32) *
              (18 * ((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (n + 1) *
                (32 : ℝ) ^ (n + 2)) := by
            gcongr
            linarith
        _ = 18 * ((n + 1 + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (n + 1 + 1) *
              (32 : ℝ) ^ (n + 1 + 2) := by
            rw [Nat.factorial_succ (n + 1), Nat.cast_mul]
            rw [pow_succ ((n + 1 : ℕ) : ℝ) (n + 1)]
            rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ (32 : ℝ) (n + 2)]
            push_cast
            ring
    linarith

/-- For `n ≥ 2` and `D ≥ 1`, `1 + log D ≤ log (2 * n * D)`. -/
lemma one_add_log_le_log_two_mul {n D : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D) :
    1 + Real.log (D : ℝ) ≤ Real.log (2 * (n : ℝ) * (D : ℝ)) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  rw [one_add_log_eq_log_exp_mul hD_pos]
  apply Real.log_le_log (by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith) hD_pos.le

/-- **Matveev vs. Baker-Wüstholz Constant Comparison**: for every `n ≥ 2` and every degree
`D ≥ 1`, even after multiplying Matveev's constant by `D^n` (corresponding to `A_i ≤ D * h'_i`),
Matveev's constant is strictly smaller than the Baker-Wüstholz constant. -/
theorem matveevConst_mul_pow_lt_bwConst {n D : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D) :
    matveevConst n D * (D : ℝ) ^ n < bwConst n D := by
  unfold matveevConst bwConst
  have hD_one : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hlogD_nonneg : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hD_one
  have h1 : (1.4 : ℝ) * (30 : ℝ) ^ (n + 3) * ((n : ℝ) ^ ((9 : ℝ) / 2)) <
      18 * ((n + 1).factorial : ℝ) * (n : ℝ) ^ (n + 1) * (32 : ℝ) ^ (n + 2) :=
    matveev_n_factor_lt_bw_n_factor hn
  have h2 : 1 + Real.log (D : ℝ) ≤ Real.log (2 * (n : ℝ) * (D : ℝ)) :=
    one_add_log_le_log_two_mul hn hD
  have hD_pow : (0 : ℝ) < (D : ℝ) ^ (n + 2) := by positivity
  have hlog_pos : 0 < 1 + Real.log (D : ℝ) := by linarith
  calc
    (1.4 : ℝ) * (30 : ℝ) ^ (n + 3) * ((n : ℝ) ^ ((9 : ℝ) / 2)) *
        ((D : ℝ) ^ 2) * (1 + Real.log (D : ℝ)) * (D : ℝ) ^ n
      = ((1.4 : ℝ) * (30 : ℝ) ^ (n + 3) * ((n : ℝ) ^ ((9 : ℝ) / 2))) *
        ((D : ℝ) ^ (n + 2) * (1 + Real.log (D : ℝ))) := by ring
    _ < (18 * ((n + 1).factorial : ℝ) * (n : ℝ) ^ (n + 1) * (32 : ℝ) ^ (n + 2)) *
        ((D : ℝ) ^ (n + 2) * (1 + Real.log (D : ℝ))) :=
        mul_lt_mul_of_pos_right h1 (mul_pos hD_pow hlog_pos)
    _ ≤ (18 * ((n + 1).factorial : ℝ) * (n : ℝ) ^ (n + 1) * (32 : ℝ) ^ (n + 2)) *
        ((D : ℝ) ^ (n + 2) * Real.log (2 * (n : ℝ) * (D : ℝ))) := by
        gcongr
    _ = 18 * ((n + 1).factorial : ℝ) * (n : ℝ) ^ (n + 1) *
        ((32 * D : ℝ) ^ (n + 2)) * Real.log (2 * (n : ℝ) * (D : ℝ)) := by
        rw [mul_pow]
        ring

/-! ### Section 3: Unconditional Explicit Bounds for Single Logarithms (`n = 1`) -/

/-- Elementary complex exponential bound: if `‖z‖ ≤ 1`, then `‖exp z - 1‖ ≤ exp 1 * ‖z‖`. -/
lemma norm_exp_sub_one_le_exp_mul {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - 1‖ ≤ Real.exp 1 * ‖z‖ := by
  refine (Complex.norm_exp_sub_one_le hz).trans ?_
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg z)

/-- If `exp z = 1` and `z ≠ 0`, then `1 ≤ ‖z‖` (in fact `2 * π ≤ ‖z‖`). -/
lemma one_le_norm_of_exp_eq_one_ne_zero {z : ℂ} (hexp : Complex.exp z = 1) (hz : z ≠ 0) :
    1 ≤ ‖z‖ := by
  obtain ⟨k, rfl⟩ := Complex.exp_eq_one_iff.mp hexp
  have hk : k ≠ 0 := by
    rintro rfl
    simp at hz
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    exact_mod_cast Int.one_le_abs hk
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by
    linarith [Real.two_le_pi]
  simp only [norm_mul, Complex.norm_intCast, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  nlinarith

/-- Liouville lower bound for a nonzero logarithm of an algebraic number `α ∈ Kˣ`:
`exp(-(1 + [K : ℚ] * (h(α) + log 2))) ≤ ‖logα‖`. -/
lemma norm_log_ge_liouville {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {α : K} (hα : α ≠ 0) {logα : ℂ} (hexp : Complex.exp logα = σ α) (hlog : logα ≠ 0) :
    Real.exp (-(1 + (Module.finrank ℚ K : ℝ) * (weilHeight α + Real.log 2))) ≤ ‖logα‖ := by
  by_cases h1 : 1 ≤ ‖logα‖
  · have hwh : 0 ≤ weilHeight α := weilHeight_nonneg α
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hexp_le :
        Real.exp (-(1 + (Module.finrank ℚ K : ℝ) * (weilHeight α + Real.log 2))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ K)]
    exact le_trans hexp_le h1
  · push Not at h1
    have hα1 : α ≠ 1 := by
      rintro rfl
      rw [map_one] at hexp
      linarith [one_le_norm_of_exp_eq_one_ne_zero hexp hlog]
    have hliou := liouville_sub_inequality σ hα1
    rw [weilHeight_one, add_zero, map_one, ← hexp] at hliou
    have hcomb :
        Real.exp (-(Module.finrank ℚ K : ℝ) * (weilHeight α + Real.log 2)) ≤
          Real.exp 1 * ‖logα‖ :=
      le_trans hliou (norm_exp_sub_one_le_exp_mul h1.le)
    have heq :
        -(1 + (Module.finrank ℚ K : ℝ) * (weilHeight α + Real.log 2)) =
          -1 + (-(Module.finrank ℚ K : ℝ) * (weilHeight α + Real.log 2)) := by ring
    rw [heq, Real.exp_add]
    calc
      Real.exp (-1) * Real.exp (-(Module.finrank ℚ K : ℝ) * (weilHeight α + Real.log 2))
          ≤ Real.exp (-1) * (Real.exp 1 * ‖logα‖) := by gcongr
      _ = (Real.exp (-1) * Real.exp 1) * ‖logα‖ := by ring
      _ = ‖logα‖ := by rw [← Real.exp_add]; norm_num

/-- Elementary lower bound on `log ‖b * log α‖` for a single logarithm (`n = 1`). -/
lemma log_norm_linearForm_one_ge {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    (α : Fin 1 → K) (logα : Fin 1 → ℂ) (b : Fin 1 → ℤ)
    (hα : α 0 ≠ 0) (hexp : Complex.exp (logα 0) = σ (α 0))
    (hΛ : linearForm b logα ≠ 0) :
    -(1 + (Module.finrank ℚ K : ℝ) * (weilHeight (α 0) + Real.log 2)) ≤
      Real.log ‖linearForm b logα‖ := by
  have hform : linearForm b logα = (b 0 : ℂ) * logα 0 := by
    simp [linearForm]
  have hb0 : b 0 ≠ 0 := by
    intro h
    apply hΛ
    rw [hform, h]
    simp
  have hlog0 : logα 0 ≠ 0 := by
    intro h
    apply hΛ
    rw [hform, h]
    simp
  have hb1 : (1 : ℝ) ≤ ‖(b 0 : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hb0
  have hnorm_le : ‖logα 0‖ ≤ ‖linearForm b logα‖ := by
    rw [hform, norm_mul]
    calc ‖logα 0‖ = 1 * ‖logα 0‖ := (one_mul _).symm
      _ ≤ ‖(b 0 : ℂ)‖ * ‖logα 0‖ := by gcongr
  have hliouv := norm_log_ge_liouville σ hα hexp hlog0
  calc -(1 + (Module.finrank ℚ K : ℝ) * (weilHeight (α 0) + Real.log 2))
      = Real.log (Real.exp (-(1 + (Module.finrank ℚ K : ℝ) * (weilHeight (α 0) + Real.log 2)))) :=
        (Real.log_exp _).symm
    _ ≤ Real.log ‖linearForm b logα‖ :=
        Real.log_le_log (Real.exp_pos _) (le_trans hliouv hnorm_le)

/-- **Baker-Wüstholz Explicit Lower Bound (`n = 1`)**: for any nonzero single-logarithm linear
form `Λ = b_0 * log α_0` over a number field `K`,
`log ‖Λ‖ > -C_BW(1, [K : ℚ]) * h'(α_0) * log(max(B, e))`. -/
theorem baker_wustholz_one_log {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    (α : Fin 1 → K) (logα : Fin 1 → ℂ) (b : Fin 1 → ℤ) (B : ℝ)
    (hα : α 0 ≠ 0) (hexp : Complex.exp (logα 0) = σ (α 0))
    (hΛ : linearForm b logα ≠ 0) :
    -(bwBound 1 (Module.finrank ℚ K) (fun i => bwModifiedHeight (α i) (logα i)) B) <
      Real.log ‖linearForm b logα‖ := by
  have hliou := log_norm_linearForm_one_ge σ α logα b hα hexp hΛ
  have hd1 : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  set d : ℝ := (Module.finrank ℚ K : ℝ)
  set h' : ℝ := bwModifiedHeight (α 0) (logα 0)
  have hd_real : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd1
  have hd_pos : 0 < d := by linarith
  have hh'_pos : 0 < h' := bwModifiedHeight_pos (α 0) (logα 0)
  have h_weil : weilHeight (α 0) ≤ h' := weilHeight_le_bwModifiedHeight (α 0) (logα 0)
  have h_inv : 1 / d ≤ h' := inv_degree_le_bwModifiedHeight (α 0) (logα 0)
  have h_dh' : 1 ≤ d * h' := by
    rwa [div_le_iff₀ hd_pos, mul_comm] at h_inv
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hlogB : 1 ≤ Real.log (max B (Real.exp 1)) := by
    have h := Real.log_le_log (Real.exp_pos 1) (le_max_right B (Real.exp 1))
    rwa [Real.log_exp] at h
  have hC : 100000 * d ^ 3 ≤ bwConst 1 (Module.finrank ℚ K) := bwConst_one_ge hd1
  have hbw : 100000 * d ^ 3 * h' ≤
      bwBound 1 (Module.finrank ℚ K) (fun i => bwModifiedHeight (α i) (logα i)) B := by
    unfold bwBound
    rw [Fin.prod_univ_one]
    have hC_nonneg : 0 ≤ bwConst 1 (Module.finrank ℚ K) := by
      have : 0 < d ^ 3 := pow_pos hd_pos 3
      linarith
    have h1 : 100000 * d ^ 3 * h' ≤ bwConst 1 (Module.finrank ℚ K) * h' :=
      mul_le_mul_of_nonneg_right hC hh'_pos.le
    have h2 : bwConst 1 (Module.finrank ℚ K) * h' ≤
        bwConst 1 (Module.finrank ℚ K) * h' * Real.log (max B (Real.exp 1)) := by
      nlinarith [mul_nonneg hC_nonneg hh'_pos.le]
    linarith
  have hd_le_d3 : d ≤ d ^ 3 := by
    simpa using pow_le_pow_right₀ hd_real (by norm_num : 1 ≤ 3)
  have hd2_le_d3 : d ^ 2 ≤ d ^ 3 :=
    pow_le_pow_right₀ hd_real (by norm_num : 2 ≤ 3)
  have h_d_le : d ≤ d ^ 2 * h' := by
    calc d = d * 1 := (mul_one d).symm
      _ ≤ d * (d * h') := mul_le_mul_of_nonneg_left h_dh' hd_pos.le
      _ = d ^ 2 * h' := by ring
  have h_dh'_le : d * h' ≤ d ^ 3 * h' :=
    mul_le_mul_of_nonneg_right hd_le_d3 hh'_pos.le
  have h_d2h'_le : d ^ 2 * h' ≤ d ^ 3 * h' :=
    mul_le_mul_of_nonneg_right hd2_le_d3 hh'_pos.le
  have h_d3h'_pos : 0 < d ^ 3 * h' := by positivity
  have h_lhs : 1 + d * (weilHeight (α 0) + Real.log 2) < 100000 * d ^ 3 * h' := by
    rw [mul_add]
    have h1 : d * weilHeight (α 0) ≤ d * h' := mul_le_mul_of_nonneg_left h_weil hd_pos.le
    have h2 : d * Real.log 2 < d := by nlinarith
    linarith
  linarith

/-- **Matveev Explicit Lower Bound (`n = 1`)**: for any nonzero single-logarithm linear form
`Λ = b_0 * log α_0` over a number field `K`,
`log ‖Λ‖ > -C_M(1, [K : ℚ]) * A_0 * (1 + log(max(B, 1)))`,
where `A_0 = modifiedLogHeight (α 0) (logα 0)`. -/
theorem matveev_one_log {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    (α : Fin 1 → K) (logα : Fin 1 → ℂ) (b : Fin 1 → ℤ) (B : ℝ)
    (hα : α 0 ≠ 0) (hexp : Complex.exp (logα 0) = σ (α 0))
    (hΛ : linearForm b logα ≠ 0) :
    -(matveevBound 1 (Module.finrank ℚ K) (fun i => modifiedLogHeight (α i) (logα i)) B) <
      Real.log ‖linearForm b logα‖ := by
  have hliou := log_norm_linearForm_one_ge σ α logα b hα hexp hΛ
  set d : ℕ := Module.finrank ℚ K
  have hd1 : 1 ≤ d := Module.finrank_pos
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  set A : ℝ := modifiedLogHeight (α 0) (logα 0)
  have hA_const := le_modifiedLogHeight_const (α 0) (logα 0)
  have hA_pos : 0 < A := by linarith
  have hA_weil := weilHeight_le_modifiedLogHeight_div (α 0) (logα 0)
  have hd_weil : (d : ℝ) * weilHeight (α 0) ≤ A := by
    have h := (le_div_iff₀ hd_pos).mp hA_weil
    linarith
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hC : 1000000 * (d : ℝ) ^ 2 ≤ matveevConst 1 d := matveevConst_one_ge hd1
  have hC_pos : 0 < matveevConst 1 d := matveevConst_pos le_rfl hd1
  have hlogB : 1 ≤ 1 + Real.log (max B 1) := by
    linarith [Real.log_nonneg (le_max_right B 1)]
  have hbound : 1000000 * (d : ℝ) ^ 2 * A ≤
      matveevBound 1 d (fun i => modifiedLogHeight (α i) (logα i)) B := by
    unfold matveevBound
    rw [Fin.prod_univ_one]
    have h1 : 1000000 * (d : ℝ) ^ 2 * A ≤ matveevConst 1 d * A :=
      mul_le_mul_of_nonneg_right hC hA_pos.le
    have h2 : matveevConst 1 d * A ≤ matveevConst 1 d * A * (1 + Real.log (max B 1)) :=
      le_mul_of_one_le_right (mul_pos hC_pos hA_pos).le hlogB
    exact le_trans h1 h2
  have h1 : (d : ℝ) ≤ 7 * (d : ℝ) ^ 2 * A := by nlinarith
  have h2 : A ≤ (d : ℝ) ^ 2 * A := by nlinarith
  have h3 : (d : ℝ) * Real.log 2 < (d : ℝ) := by nlinarith
  have hsmall : 1 + (d : ℝ) * (weilHeight (α 0) + Real.log 2) < 1000000 * (d : ℝ) ^ 2 * A := by
    linarith
  linarith

/-! ### Section 4: Kummer Descent Reduction for Explicit Bounds -/

/-- **Kummer Descent Reduction**: given any prime `p` and any nonzero linear form
`Λ = linearForm b logα`, extracting the maximal power `p^k` dividing all exponents `b_i`
yields a primitive exponent vector `b'` (not all divisible by `p`) with smaller `ℓ¹`-norm and
`log ‖linearForm b' logα‖ ≤ log ‖linearForm b logα‖`. -/
theorem log_norm_linearForm_of_kummer_reduction {n : ℕ} (p : ℕ) (hp : Nat.Prime p)
    (b : Fin n → ℤ) (logα : Fin n → ℂ) (hΛ : linearForm b logα ≠ 0) :
    ∃ (k : ℕ) (b' : Fin n → ℤ),
      (∀ i : Fin n, b i = (p : ℤ) ^ k * b' i) ∧
      (¬ ∀ i : Fin n, (p : ℤ) ∣ b' i) ∧
      linearForm b' logα ≠ 0 ∧
      (∑ i : Fin n, |b' i| ≤ ∑ i : Fin n, |b i|) ∧
      Real.log ‖linearForm b' logα‖ ≤ Real.log ‖linearForm b logα‖ := by
  induction hm : ∑ i : Fin n, (b i).natAbs using Nat.strong_induction_on generalizing b with
  | _ m ih =>
    by_cases hdvd : ∀ i : Fin n, (p : ℤ) ∣ b i
    · let b₁ : Fin n → ℤ := fun i => b i / (p : ℤ)
      have hb_eq : ∀ i : Fin n, b i = (p : ℤ) * b₁ i := fun i =>
        (Int.mul_ediv_cancel' (hdvd i)).symm
      have hΛ₁_eq : linearForm b₁ logα = linearForm b logα / (p : ℂ) :=
        linearForm_div_of_dvd p hp.ne_zero b hdvd logα
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hΛ₁ : linearForm b₁ logα ≠ 0 := by
        rw [hΛ₁_eq]
        exact div_ne_zero hΛ hpC
      have hsum_pos : 0 < ∑ i : Fin n, (b₁ i).natAbs := by
        by_contra h0
        push Not at h0
        have hb₁_zero : ∀ i : Fin n, b₁ i = 0 := by
          intro i
          have hle : (b₁ i).natAbs ≤ ∑ j : Fin n, (b₁ j).natAbs :=
            Finset.single_le_sum (f := fun j => (b₁ j).natAbs)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          have : (b₁ i).natAbs = 0 := by omega
          exact Int.natAbs_eq_zero.mp this
        have hb_eq_b₁ : b = b₁ := by
          funext i
          rw [hb_eq i, hb₁_zero i, mul_zero]
        rw [hb_eq_b₁] at hΛ₁_eq
        have hmul : linearForm b₁ logα * (p : ℂ) = linearForm b₁ logα := by
          calc linearForm b₁ logα * (p : ℂ)
              = linearForm b₁ logα / (p : ℂ) * (p : ℂ) := by rw [← hΛ₁_eq]
            _ = linearForm b₁ logα := div_mul_cancel₀ _ hpC
        have hp_eq_one : (p : ℂ) = 1 :=
          mul_left_cancel₀ hΛ₁ (hmul.trans (mul_one _).symm)
        have hp_nat : p = 1 := by exact_mod_cast hp_eq_one
        exact hp.ne_one hp_nat
      have hsum_eq : ∑ i : Fin n, (b i).natAbs = p * ∑ i : Fin n, (b₁ i).natAbs := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hb_eq i, Int.natAbs_mul, Int.natAbs_natCast]
      have hlt : ∑ i : Fin n, (b₁ i).natAbs < m := by
        rw [← hm, hsum_eq]
        exact lt_mul_of_one_lt_left hsum_pos hp.one_lt
      obtain ⟨k, b', hb', hndvd, hΛ', hsum', hlog'⟩ :=
        ih (∑ i : Fin n, (b₁ i).natAbs) hlt b₁ hΛ₁ rfl
      refine ⟨k + 1, b', ?_, hndvd, hΛ', ?_, ?_⟩
      · intro i
        rw [hb_eq i, hb' i]
        ring
      · refine le_trans hsum' (Finset.sum_le_sum fun i _ => ?_)
        have hp0 : (0 : ℤ) ≤ (p : ℤ) := Nat.cast_nonneg p
        rw [hb_eq i, abs_mul, abs_of_nonneg hp0]
        have hp1 : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.one_lt.le
        nlinarith [abs_nonneg (b₁ i)]
      · refine le_trans hlog' (Real.log_le_log (norm_pos_iff.mpr hΛ₁) ?_)
        rw [hΛ₁_eq, norm_div, Complex.norm_natCast]
        exact div_le_self (norm_nonneg _) (by exact_mod_cast hp.one_lt.le)
    · exact ⟨0, b, fun i => by simp, hdvd, hΛ, le_rfl, le_rfl⟩

/-! ### Section 5: Analytic Extrapolation and Final Contradiction Engine -/

/-- Logarithmic criterion ensuring that the Schwarz-Cauchy extrapolation upper bound is
strictly smaller than half the Liouville lower bound `exp(-d * U_alg) / 2`. -/
lemma extrapolation_decay_beats_liouville {S T T' : ℕ} {ρ R S' M d U_alg : ℝ}
    (_hR : S' + ρ + (S : ℝ) < R) (hSR : (S : ℝ) < R) (hρ : 0 < ρ)
    (hS' : 0 ≤ S') (hM : 0 < M)
    (hlog : Real.log (((T' - 1).factorial : ℝ) * M * max 1 (ρ ^ (-(T' - 1 : ℤ)))) +
        d * U_alg + Real.log 2 <
        ((S * T : ℕ) : ℝ) * Real.log ((R - (S : ℝ)) / (S' + ρ + (S : ℝ)))) :
    (((T' - 1).factorial : ℝ) * M *
        ((S' + ρ + (S : ℝ)) / (R - (S : ℝ))) ^ (S * T) *
        max 1 (ρ ^ (-(T' - 1 : ℤ)))) <
      Real.exp (-d * U_alg) / 2 := by
  set A : ℝ := ((T' - 1).factorial : ℝ) * M * max 1 (ρ ^ (-(T' - 1 : ℤ)))
  set num : ℝ := S' + ρ + (S : ℝ)
  set den : ℝ := R - (S : ℝ)
  have hnum : 0 < num := by positivity
  have hden : 0 < den := sub_pos.mpr hSR
  have hmax : 0 < max (1 : ℝ) (ρ ^ (-(T' - 1 : ℤ))) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hA : 0 < A := by positivity
  have hexp : Real.exp (Real.log A + d * U_alg + Real.log 2) <
      Real.exp (((S * T : ℕ) : ℝ) * Real.log (den / num)) :=
    Real.exp_lt_exp.mpr hlog
  rw [Real.exp_add, Real.exp_add, Real.exp_log hA, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
  rw [← Real.log_pow, Real.exp_log (by positivity)] at hexp
  have hpos : 0 < (num / den) ^ (S * T) * (Real.exp (-d * U_alg) / 2) := by positivity
  have hmul := mul_lt_mul_of_pos_right hexp hpos
  have hcancel1 : Real.exp (d * U_alg) * Real.exp (-d * U_alg) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hcancel2 : (den / num) ^ (S * T) * (num / den) ^ (S * T) = 1 := by
    rw [← mul_pow]
    have : den / num * (num / den) = 1 := by field_simp
    rw [this, one_pow]
  have hlhs :
      A * Real.exp (d * U_alg) * 2 * ((num / den) ^ (S * T) * (Real.exp (-d * U_alg) / 2)) =
      ((T' - 1).factorial : ℝ) * M * (num / den) ^ (S * T) * max 1 (ρ ^ (-(T' - 1 : ℤ))) := by
    calc A * Real.exp (d * U_alg) * 2 * ((num / den) ^ (S * T) * (Real.exp (-d * U_alg) / 2))
        = A * (num / den) ^ (S * T) * (Real.exp (d * U_alg) * Real.exp (-d * U_alg)) := by ring
      _ = A * (num / den) ^ (S * T) := by rw [hcancel1, mul_one]
      _ = ((T' - 1).factorial : ℝ) * M * (num / den) ^ (S * T) *
            max 1 (ρ ^ (-(T' - 1 : ℤ))) := by dsimp [A]; ring
  have hrhs :
      (den / num) ^ (S * T) * ((num / den) ^ (S * T) * (Real.exp (-d * U_alg) / 2)) =
      Real.exp (-d * U_alg) / 2 := by
    calc (den / num) ^ (S * T) * ((num / den) ^ (S * T) * (Real.exp (-d * U_alg) / 2))
        = ((den / num) ^ (S * T) * (num / den) ^ (S * T)) * (Real.exp (-d * U_alg) / 2) := by ring
      _ = Real.exp (-d * U_alg) / 2 := by rw [hcancel2, one_mul]
  rwa [hlhs, hrhs] at hmul

/-- **General Extrapolation Contradiction Lower Bound**:
Suppose an entire auxiliary function `f : ℂ → ℂ` vanishes to order `T` at `{0, ..., S - 1}` and
satisfies `‖f w‖ ≤ M` on the circle `‖w‖ = R`. Suppose further that at every extrapolated grid
point `(s, k) ∈ [0, S') × [0, T')`, `iteratedDeriv k f s` approximates an algebraic number
`γ s k ∈ K` of Weil height at most `U_alg` within error `C_err * ‖Λ‖`, and that at least one
`γ s k` is nonzero. If the extrapolation decay factor beats `exp(-[K : ℚ] * U_alg) / 2`, then
`log ‖Λ‖ ≥ -[K : ℚ] * U_alg - log (2 * C_err)`. -/
theorem extrapolation_contradiction_lower_bound {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (S T S' T' : ℕ) (hS : 0 < S) (hT' : 0 < T') (hSS' : S ≤ S')
    (ρ R M U_alg C_err : ℝ) (hρ : 0 < ρ) (hR : (S' : ℝ) + ρ < R)
    (hM : 0 ≤ M) (hCerr : 0 < C_err)
    (hvan : ∀ s < S, ∀ k < T, iteratedDeriv k f (s : ℂ) = 0)
    (hbound : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖f w‖ ≤ M)
    (γ : ℕ → ℕ → K) (Λ : ℂ) (hΛ : Λ ≠ 0)
    (hheight : ∀ s < S', ∀ k < T', weilHeight (γ s k) ≤ U_alg)
    (happrox : ∀ s < S', ∀ k < T',
      ‖σ (γ s k) - iteratedDeriv k f (s : ℂ)‖ ≤ C_err * ‖Λ‖)
    (hne : ∃ s < S', ∃ k < T', γ s k ≠ 0)
    (hdecay : (((T' - 1).factorial : ℝ) * M *
        (((S' : ℝ) + ρ + (S : ℝ)) / (R - (S : ℝ))) ^ (T * S) *
        max 1 (ρ ^ (-(T' - 1 : ℤ)))) <
      Real.exp (-(Module.finrank ℚ K : ℝ) * U_alg) / 2) :
    -((Module.finrank ℚ K : ℝ) * U_alg + Real.log (2 * C_err)) ≤ Real.log ‖Λ‖ := by
  by_contra hlt
  push Not at hlt
  have hΛ_pos : 0 < ‖Λ‖ := norm_pos_iff.mpr hΛ
  have hlog_mul : Real.log (2 * C_err * ‖Λ‖) = Real.log (2 * C_err) + Real.log ‖Λ‖ :=
    Real.log_mul (by positivity) hΛ_pos.ne'
  have hlog_lt : Real.log (2 * C_err * ‖Λ‖) < -(Module.finrank ℚ K : ℝ) * U_alg := by
    linarith
  have hexp_lt : 2 * C_err * ‖Λ‖ < Real.exp (-(Module.finrank ℚ K : ℝ) * U_alg) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * C_err * ‖Λ‖)]
    exact Real.exp_lt_exp.mpr hlog_lt
  have hCerr_lt : C_err * ‖Λ‖ < Real.exp (-(Module.finrank ℚ K : ℝ) * U_alg) / 2 := by
    linarith
  obtain ⟨s, hs, k, hk, hγne⟩ := hne
  let Z : Finset ℂ := (Finset.range S).image (Nat.cast : ℕ → ℂ)
  have hZcard : Z.card = S := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hSS'_real : (S : ℝ) ≤ (S' : ℝ) := Nat.cast_le.mpr hSS'
  have hs_real : (s : ℝ) ≤ (S' : ℝ) := by exact_mod_cast hs.le
  have hSR : (S : ℝ) < R := by linarith
  have hR_pos : 0 < R := by
    have : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
    linarith
  have hR_sub : 0 < R - (S : ℝ) := by linarith
  have hZ_ball : ∀ a ∈ Z, a ∈ Metric.closedBall (0 : ℂ) (S : ℝ) := by
    intro a ha
    simp only [Z, Finset.mem_image, Finset.mem_range] at ha
    rcases ha with ⟨j, hj, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_natCast]
    exact_mod_cast hj.le
  have hZ_van : ∀ a ∈ Z, ∀ j < T, iteratedDeriv j f a = 0 := by
    intro a ha j hj
    simp only [Z, Finset.mem_image, Finset.mem_range] at ha
    rcases ha with ⟨i, hi, rfl⟩
    exact hvan i hi j hj
  obtain ⟨g, hg_diff, hfg⟩ := exists_holomorphic_quotient_finset f hf Z T hZ_van
  have hg_sphere : ∀ w ∈ Metric.sphere (0 : ℂ) R,
      ‖g w‖ ≤ M / (R - (S : ℝ)) ^ (T * Z.card) := by
    intro w hw
    have hv_ge : (R - (S : ℝ)) ^ (T * Z.card) ≤ ‖vanishingFactor Z T w‖ :=
      norm_vanishingFactor_ge_sphere Z T (S : ℝ) R (Nat.cast_nonneg S) hSR hZ_ball w hw
    have hpow_pos : 0 < (R - (S : ℝ)) ^ (T * Z.card) := pow_pos hR_sub _
    have hfw : ‖vanishingFactor Z T w‖ * ‖g w‖ ≤ M := by
      simpa only [hfg w, norm_mul] using hbound w hw
    have h1 : (R - (S : ℝ)) ^ (T * Z.card) * ‖g w‖ ≤ M :=
      le_trans (mul_le_mul_of_nonneg_right hv_ge (norm_nonneg _)) hfw
    exact (le_div_iff₀' hpow_pos).mpr h1
  have hg_closedBall : ∀ w ∈ Metric.closedBall (0 : ℂ) R,
      ‖g w‖ ≤ M / (R - (S : ℝ)) ^ (T * Z.card) := by
    intro w hw
    have hw_cl : w ∈ closure (Metric.ball (0 : ℂ) R) := by
      rwa [closure_ball (0 : ℂ) hR_pos.ne']
    exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      hg_diff.diffContOnCl (fun z hz => hg_sphere z (Metric.frontier_ball_subset_sphere hz)) hw_cl
  let M' : ℝ := M * (((S' : ℝ) + ρ + (S : ℝ)) / (R - (S : ℝ))) ^ (T * S)
  have hf_sphere : ∀ w ∈ Metric.sphere (s : ℂ) ρ, ‖f w‖ ≤ M' := by
    intro w hw
    have hws : ‖w - (s : ℂ)‖ = ρ := by
      simpa only [Metric.mem_sphere, dist_eq_norm] using hw
    have hw_norm : ‖w‖ ≤ (S' : ℝ) + ρ := by
      have h1 : ‖w‖ ≤ ‖w - (s : ℂ)‖ + ‖(s : ℂ)‖ := by
        simpa [sub_add_cancel] using norm_add_le (w - (s : ℂ)) (s : ℂ)
      rw [hws, Complex.norm_natCast] at h1
      linarith
    have hw_ball : w ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith
    have hgw : ‖g w‖ ≤ M / (R - (S : ℝ)) ^ (T * Z.card) := hg_closedBall w hw_ball
    have hv_le : ‖vanishingFactor Z T w‖ ≤ ((S' : ℝ) + ρ + (S : ℝ)) ^ (T * Z.card) := by
      unfold vanishingFactor
      rw [norm_prod]
      have hterm : ∀ a ∈ Z, ‖(w - a) ^ T‖ ≤ ((S' : ℝ) + ρ + (S : ℝ)) ^ T := by
        intro a ha
        rw [norm_pow]
        have ha_norm : ‖a‖ ≤ (S : ℝ) := by
          have := hZ_ball a ha
          rwa [Metric.mem_closedBall, dist_zero_right] at this
        have hwa : ‖w - a‖ ≤ (S' : ℝ) + ρ + (S : ℝ) := by
          calc ‖w - a‖ ≤ ‖w‖ + ‖a‖ := norm_sub_le w a
            _ ≤ ((S' : ℝ) + ρ) + (S : ℝ) := add_le_add hw_norm ha_norm
        exact pow_le_pow_left₀ (norm_nonneg _) hwa T
      calc ∏ a ∈ Z, ‖(w - a) ^ T‖
          ≤ ∏ _a ∈ Z, ((S' : ℝ) + ρ + (S : ℝ)) ^ T := by
            gcongr with a ha
            exact hterm a ha
        _ = (((S' : ℝ) + ρ + (S : ℝ)) ^ T) ^ Z.card := by
            rw [Finset.prod_const]
        _ = ((S' : ℝ) + ρ + (S : ℝ)) ^ (T * Z.card) := by
            rw [← pow_mul]
    rw [hfg w, norm_mul]
    calc ‖vanishingFactor Z T w‖ * ‖g w‖
        ≤ ((S' : ℝ) + ρ + (S : ℝ)) ^ (T * Z.card) * (M / (R - (S : ℝ)) ^ (T * Z.card)) :=
          mul_le_mul hv_le hgw (norm_nonneg _) (by positivity)
      _ = M * (((S' : ℝ) + ρ + (S : ℝ)) / (R - (S : ℝ))) ^ (T * S) := by
          rw [hZcard, div_pow]
          ring
  have hM'_nonneg : 0 ≤ M' := by positivity
  have hextrap : ‖iteratedDeriv k f (s : ℂ)‖ ≤ (k.factorial : ℝ) * M' / ρ ^ k :=
    cauchy_iteratedDeriv_bound f hf (s : ℂ) ρ M' hρ hM'_nonneg hf_sphere k
  have hk_le : k ≤ T' - 1 := by omega
  have hfac : (k.factorial : ℝ) ≤ ((T' - 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hk_le
  have hρ_inv : (ρ ^ k)⁻¹ ≤ max 1 (ρ ^ (-(T' - 1 : ℤ))) := by
    rcases le_total 1 ρ with hρ1 | hρ1
    · exact le_trans (inv_le_one_of_one_le₀ (one_le_pow₀ hρ1)) (le_max_left _ _)
    · have hpow : ρ ^ (T' - 1) ≤ ρ ^ k := pow_le_pow_of_le_one hρ.le hρ1 hk_le
      have hinv : (ρ ^ k)⁻¹ ≤ (ρ ^ (T' - 1))⁻¹ := inv_anti₀ (pow_pos hρ _) hpow
      have hzpow : (ρ ^ (T' - 1))⁻¹ = ρ ^ (-((T' : ℤ) - 1)) := by
        have hcast : ((T' - 1 : ℕ) : ℤ) = (T' : ℤ) - 1 := by
          rw [Nat.cast_sub hT', Nat.cast_one]
        rw [← hcast, zpow_neg, zpow_natCast]
      exact le_trans (hinv.trans_eq hzpow) (le_max_right _ _)
  have hderiv_le : ‖iteratedDeriv k f (s : ℂ)‖ ≤
      ((T' - 1).factorial : ℝ) * M *
        (((S' : ℝ) + ρ + (S : ℝ)) / (R - (S : ℝ))) ^ (T * S) *
        max 1 (ρ ^ (-(T' - 1 : ℤ))) := by
    refine le_trans hextrap ?_
    dsimp only [M']
    rw [div_eq_mul_inv, ← mul_assoc]
    gcongr
  have hderiv_lt : ‖iteratedDeriv k f (s : ℂ)‖ <
      Real.exp (-(Module.finrank ℚ K : ℝ) * U_alg) / 2 :=
    lt_of_le_of_lt hderiv_le hdecay
  have hσ_lt : ‖σ (γ s k)‖ < Real.exp (-(Module.finrank ℚ K : ℝ) * U_alg) := by
    have htri : ‖σ (γ s k)‖ ≤
        ‖σ (γ s k) - iteratedDeriv k f (s : ℂ)‖ + ‖iteratedDeriv k f (s : ℂ)‖ := by
      simpa [sub_add_cancel] using
        norm_add_le (σ (γ s k) - iteratedDeriv k f (s : ℂ)) (iteratedDeriv k f (s : ℂ))
    have hap : ‖σ (γ s k) - iteratedDeriv k f (s : ℂ)‖ ≤ C_err * ‖Λ‖ := happrox s hs k hk
    linarith
  have hliou : Real.exp (-(Module.finrank ℚ K : ℝ) * U_alg) ≤ ‖σ (γ s k)‖ := by
    have h1 : Real.exp (-(Module.finrank ℚ K : ℝ) * weilHeight (γ s k)) ≤ ‖σ (γ s k)‖ :=
      liouville_inequality σ hγne
    have h2 : -(Module.finrank ℚ K : ℝ) * U_alg ≤
        -(Module.finrank ℚ K : ℝ) * weilHeight (γ s k) := by
      have hd : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
      have hh : weilHeight (γ s k) ≤ U_alg := hheight s hs k hk
      nlinarith
    exact le_trans (Real.exp_le_exp.mpr h2) h1
  linarith

/-- **Multiplicity Estimate Forces Nonvanishing**:
Directly from `extrapolated_vanishing_bound_real`, if a nonzero `P : GroupPoly n ℝ` of
multidegree at most `(D₀, D)` is evaluated on positive reals `α` avoiding proper subgroups
and `(D₀ + 1) * ∏ i, (D i + 1) ≤ S' * T'`, then some derivative of order `k < T'` at some
integer `s < S'` is nonzero. -/
theorem real_multiplicity_forces_nonzero {n : ℕ} (D₀ : ℕ) (D : Fin n → ℕ)
    (P : GroupPoly n ℝ) (hP : P ≠ 0)
    (hD₀ : P.degreeOf none ≤ D₀) (hD : ∀ i : Fin n, P.degreeOf (some i) ≤ D i)
    (α : Fin n → ℝ) (hα : ∀ i, 0 < α i) (hAvoid : AvoidsProperSubgroups D α)
    (S' T' : ℕ) (hmult : (D₀ + 1) * ∏ i : Fin n, (D i + 1) ≤ S' * T') :
    ∃ s < S', ∃ k < T',
      evalPoint (s : ℝ) (fun i => (α i) ^ s)
        ((tangentDeriv 1 (fun i => Real.log (α i)))^[k] P) ≠ 0 := by
  by_contra h
  push Not at h
  have hlt := extrapolated_vanishing_bound_real D₀ D P hP hD₀ hD α hα hAvoid S' T' h
  exact not_le_of_gt hlt hmult

/-! ### Section 6: Explicit Parameter Optimization for Baker-Wüstholz and Matveev -/

/-- Explicit degree and grid parameter choice for the Baker-Wüstholz optimization.
Given a positive scale `U`, degree-box entries `D₀, D_i`, initial grid `(S, T)`, and
extrapolated grid `(S', T')`, we choose `S = ⌊N / (2 * T)⌋` and `S' = ⌈N / T'⌉ + 1` where
`N = (D₀ + 1) * ∏ i, (D i + 1)`. -/
def degreeBoxVolume {n : ℕ} (D₀ : ℕ) (D : Fin n → ℕ) : ℕ :=
  (D₀ + 1) * ∏ i : Fin n, (D i + 1)

/-- The degree-box volume is always strictly positive. -/
lemma degreeBoxVolume_pos {n : ℕ} (D₀ : ℕ) (D : Fin n → ℕ) :
    0 < degreeBoxVolume D₀ D := by
  unfold degreeBoxVolume
  exact Nat.mul_pos (Nat.succ_pos D₀) (Finset.prod_pos fun i _ => Nat.succ_pos (D i))

/-- Optimal initial grid length `S` given target volume `N` and derivative order `T`:
`S = (N - 1) / T` guarantees `S * T < N` (the Siegel dimension inequality). -/
def optInitialS (N T : ℕ) : ℕ :=
  (N - 1) / T

/-- Optimal extrapolated grid length `S'` given target volume `N` and derivative order `T'`:
`S' = (N + T' - 1) / T'` guarantees `N ≤ S' * T'` (the multiplicity threshold). -/
def optExtrapS (N T' : ℕ) : ℕ :=
  (N + T' - 1) / T'

/-- **Siegel Dimension Inequality**: `optInitialS N T * T < N` whenever `0 < N` and `0 < T`. -/
lemma optInitialS_mul_lt {N T : ℕ} (hN : 0 < N) (_hT : 0 < T) :
    optInitialS N T * T < N := by
  unfold optInitialS
  have h := Nat.div_mul_le_self (N - 1) T
  omega

/-- **Multiplicity Threshold Inequality**: `N ≤ optExtrapS N T' * T'` whenever `0 < T'`. -/
lemma le_optExtrapS_mul {N T' : ℕ} (hT' : 0 < T') :
    N ≤ optExtrapS N T' * T' := by
  unfold optExtrapS
  have h1 := Nat.div_add_mod (N + T' - 1) T'
  have h2 := Nat.mod_lt (N + T' - 1) hT'
  rw [Nat.mul_comm]
  omega

/-- Positivity of `optInitialS N T` when `T < N`. -/
lemma optInitialS_pos {N T : ℕ} (hT : 0 < T) (hTN : T < N) :
    0 < optInitialS N T := by
  unfold optInitialS
  exact Nat.div_pos (by omega) hT

/-- Monotonicity: `optInitialS N T ≤ optExtrapS N T'` whenever `T' ≤ T` and `0 < T'`. -/
lemma optInitialS_le_optExtrapS {N T T' : ℕ} (hT' : 0 < T') (hTT' : T' ≤ T) :
    optInitialS N T ≤ optExtrapS N T' := by
  unfold optInitialS optExtrapS
  exact le_trans (Nat.div_le_div_left hTT' hT') (Nat.div_le_div_right (by omega))

/-- **Baker-Wüstholz Final Contradiction Theorem**:
Combines the analytic extrapolation contradiction (`extrapolation_contradiction_lower_bound`)
with the Baker-Wüstholz height-and-error budget
`[K : ℚ] * U_alg + log(2 * C_err) < bwBound n [K : ℚ] h' B`
to deduce the canonical Baker-Wüstholz lower bound
`-(bwBound n [K : ℚ] h' B) < log ‖linearForm b logα‖`. -/
theorem bw_final_contradiction_bound {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) {n : ℕ} (b : Fin n → ℤ) (logα : Fin n → ℂ)
    (h' : Fin n → ℝ) (B : ℝ) (hΛ : linearForm b logα ≠ 0)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (S T S' T' : ℕ) (hS : 0 < S) (hT' : 0 < T') (hSS' : S ≤ S')
    (ρ R M U_alg C_err : ℝ) (hρ : 0 < ρ) (hR : (S' : ℝ) + ρ < R)
    (hM : 0 ≤ M) (hCerr : 0 < C_err)
    (hvan : ∀ s < S, ∀ k < T, iteratedDeriv k f (s : ℂ) = 0)
    (hbound : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖f w‖ ≤ M)
    (γ : ℕ → ℕ → K)
    (hheight : ∀ s < S', ∀ k < T', weilHeight (γ s k) ≤ U_alg)
    (happrox : ∀ s < S', ∀ k < T',
      ‖σ (γ s k) - iteratedDeriv k f (s : ℂ)‖ ≤ C_err * ‖linearForm b logα‖)
    (hne : ∃ s < S', ∃ k < T', γ s k ≠ 0)
    (hdecay : (((T' - 1).factorial : ℝ) * M *
        (((S' : ℝ) + ρ + (S : ℝ)) / (R - (S : ℝ))) ^ (T * S) *
        max 1 (ρ ^ (-(T' - 1 : ℤ)))) <
      Real.exp (-(Module.finrank ℚ K : ℝ) * U_alg) / 2)
    (hbudget : (Module.finrank ℚ K : ℝ) * U_alg + Real.log (2 * C_err) <
      bwBound n (Module.finrank ℚ K) h' B) :
    -(bwBound n (Module.finrank ℚ K) h' B) < Real.log ‖linearForm b logα‖ := by
  have hlow := extrapolation_contradiction_lower_bound σ f hf S T S' T' hS hT' hSS'
    ρ R M U_alg C_err hρ hR hM hCerr hvan hbound γ (linearForm b logα) hΛ
    hheight happrox hne hdecay
  linarith

/-- **Matveev Final Contradiction Theorem**:
Combines the analytic extrapolation contradiction (`extrapolation_contradiction_lower_bound`)
with the Matveev height-and-error budget
`[K : ℚ] * U_alg + log(2 * C_err) < matveevBound n [K : ℚ] A B`
to deduce the canonical Matveev lower bound
`-(matveevBound n [K : ℚ] A B) < log ‖linearForm b logα‖`. -/
theorem matveev_final_contradiction_bound {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) {n : ℕ} (b : Fin n → ℤ) (logα : Fin n → ℂ)
    (A : Fin n → ℝ) (B : ℝ) (hΛ : linearForm b logα ≠ 0)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (S T S' T' : ℕ) (hS : 0 < S) (hT' : 0 < T') (hSS' : S ≤ S')
    (ρ R M U_alg C_err : ℝ) (hρ : 0 < ρ) (hR : (S' : ℝ) + ρ < R)
    (hM : 0 ≤ M) (hCerr : 0 < C_err)
    (hvan : ∀ s < S, ∀ k < T, iteratedDeriv k f (s : ℂ) = 0)
    (hbound : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖f w‖ ≤ M)
    (γ : ℕ → ℕ → K)
    (hheight : ∀ s < S', ∀ k < T', weilHeight (γ s k) ≤ U_alg)
    (happrox : ∀ s < S', ∀ k < T',
      ‖σ (γ s k) - iteratedDeriv k f (s : ℂ)‖ ≤ C_err * ‖linearForm b logα‖)
    (hne : ∃ s < S', ∃ k < T', γ s k ≠ 0)
    (hdecay : (((T' - 1).factorial : ℝ) * M *
        (((S' : ℝ) + ρ + (S : ℝ)) / (R - (S : ℝ))) ^ (T * S) *
        max 1 (ρ ^ (-(T' - 1 : ℤ)))) <
      Real.exp (-(Module.finrank ℚ K : ℝ) * U_alg) / 2)
    (hbudget : (Module.finrank ℚ K : ℝ) * U_alg + Real.log (2 * C_err) <
      matveevBound n (Module.finrank ℚ K) A B) :
    -(matveevBound n (Module.finrank ℚ K) A B) < Real.log ‖linearForm b logα‖ := by
  have hlow := extrapolation_contradiction_lower_bound σ f hf S T S' T' hS hT' hSS'
    ρ R M U_alg C_err hρ hR hM hCerr hvan hbound γ (linearForm b logα) hΛ
    hheight happrox hne hdecay
  linarith

/-! ### Section 7: Applications to Multiplicative Deviations `|∏ α_i ^ b_i - 1|` -/

/-- Elementary real exponential lower bound: for any `x : ℝ` and `U ≥ 0`,
if `exp (-U) ≤ |x|`, then `exp (-U) / 2 ≤ |exp x - 1|`. -/
lemma abs_exp_sub_one_ge_half_exp {x U : ℝ} (hU : 0 ≤ U) (hx : Real.exp (-U) ≤ |x|) :
    Real.exp (-U) / 2 ≤ |Real.exp x - 1| := by
  have hU_le : Real.exp (-U) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hU_pos : 0 < Real.exp (-U) := Real.exp_pos (-U)
  by_cases hx0 : 0 ≤ x
  · have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
    rw [abs_of_nonneg hx0] at hx
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hx_neg : x < 0 := lt_of_not_ge hx0
    have hexp_lt : Real.exp x < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr hx_neg
    rw [abs_of_neg hx_neg] at hx
    rw [abs_of_neg (by linarith)]
    by_cases hx1 : x ≤ -1
    · have h1 : Real.exp x ≤ Real.exp (-1) := Real.exp_le_exp.mpr hx1
      have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h3 : Real.exp (-1) * Real.exp 1 = 1 := by
        rw [← Real.exp_add]
        norm_num
      have h4 : 0 < Real.exp (-1) := Real.exp_pos (-1)
      nlinarith
    · have hx_gt : -1 < x := lt_of_not_ge hx1
      have h1 : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
      have h2 : Real.exp (-x) * Real.exp x = 1 := by
        rw [← Real.exp_add]
        simp
      have h3 : 0 < Real.exp x := Real.exp_pos x
      have h4 : (-x + 1) * Real.exp x ≤ 1 := by nlinarith
      have h5 : Real.exp x ≤ 1 + x / 2 := by nlinarith
      linarith

/-- **Multiplicative Deviation Lower Bound**: for positive reals `α_i > 0` and integer exponents
`b_i`, any lower bound `-U ≤ log |∑ i, b_i * log α_i|` with `U ≥ 0` implies
`exp (-U) / 2 ≤ |∏ i, α_i ^ b_i - 1|`. -/
theorem prod_zpow_sub_one_lower_bound {n : ℕ} (α : Fin n → ℝ) (hα : ∀ i, 0 < α i)
    (b : Fin n → ℤ) {U : ℝ} (hU : 0 ≤ U)
    (hΛ : ∑ i : Fin n, (b i : ℝ) * Real.log (α i) ≠ 0)
    (hbound : -U ≤ Real.log |∑ i : Fin n, (b i : ℝ) * Real.log (α i)|) :
    Real.exp (-U) / 2 ≤ |∏ i : Fin n, (α i) ^ (b i) - 1| := by
  have hprod : ∏ i : Fin n, (α i) ^ (b i) = Real.exp (∑ i : Fin n, (b i : ℝ) * Real.log (α i)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_comm, Real.exp_mul, Real.exp_log (hα i), Real.rpow_intCast]
  have hx : Real.exp (-U) ≤ |∑ i : Fin n, (b i : ℝ) * Real.log (α i)| := by
    calc Real.exp (-U)
        ≤ Real.exp (Real.log |∑ i : Fin n, (b i : ℝ) * Real.log (α i)|) :=
          Real.exp_le_exp.mpr hbound
      _ = |∑ i : Fin n, (b i : ℝ) * Real.log (α i)| :=
          Real.exp_log (abs_pos.mpr hΛ)
  rw [hprod]
  exact abs_exp_sub_one_ge_half_exp hU hx

end PaperLib.NumberTheory.DiophantineApproximation.LinearForms.ExplicitBounds
