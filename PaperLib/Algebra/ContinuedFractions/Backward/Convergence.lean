/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.ContinuedFractions.Backward.Basic
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.Real.Sqrt

/-!
# Backward Continued-Fraction Evaluation, Convergence, and Canonical Digits

Möbius parametrization, convergence, injectivity, irrationality, and canonical Rényi-digit
expansions for backward (negative/minus) continued fractions over `ℝ`, built on `renyiBranch`,
`renyiDigit`, `renyiMap`, `bcfDenSeq`, and `bcfNumSeq` from
`PaperLib.Algebra.ContinuedFractions.Backward.Basic`:

1. **Finite evaluation, Möbius parametrization, and diameter**: rational convergents
   `bcfFinEval b₀ b n = r_n / s_n`, the Möbius parametrization `bcfParamEval b₀ b n t`, exact
   bridge to `List.foldr renyiBranch`, determinant-based difference identity, orientation-preserving
   strict monotonicity on `[0, ∞)`, interval image formulas on `[0, 1]`, `[0, 1)`, and `(0, 1)`,
   and exact Euclidean diameter `1 / (s_n (s_n - s_{n-1})) ≤ 1 / (n + 1) → 0`.
2. **Infinite evaluation (`bcfInfEval`), injectivity, and irrationality**: monotone convergence of
   `bcfFinEval` and `bcfParamEval b₀ b · 0` to `bcfInfEval b₀ b`, additive head splitting, Rényi
   shift equations, injectivity of `bcfInfEval 1` on `{b | b 0 = 0 ∧ ∀ i ≥ 1, 2 ≤ b i}`, and the
   exact irrationality criterion `Irrational (bcfInfEval b₀ b) ↔ ∃ᶠ n in atTop, 3 ≤ b n`.
3. **Canonical BCF digits (`bcfDigit`)**: extraction of `bcfDigit x : ℕ → ℕ` via
   `renyiMap` iterates on `Int.fract x`, unconditional representation
   `x = bcfInfEval (⌊x⌋ + 1) (bcfDigit x)`, digit recovery `bcfDigit_bcfInfEval`, and irrationality
   characterization `Irrational x ↔ ∃ᶠ n in atTop, 3 ≤ bcfDigit x n`.

## Main definitions

- `PaperLib.GenContFract.bcfFinEval`, `PaperLib.GenContFract.bcfParamEval`,
  `PaperLib.GenContFract.bcfInfEval`: finite convergents, Möbius interval parametrization, and
  infinite backward continued-fraction evaluation.
- `PaperLib.GenContFract.bcfDigit`: canonical `1`-indexed backward continued-fraction partial
  quotients extracted via `renyiMap` iterates.

## Main results

- **Finite & Möbius evaluation**: `PaperLib.GenContFract.bcfFinEval_eq_add`,
  `PaperLib.GenContFract.bcfFinEval_sub_succ`, `PaperLib.GenContFract.bcfFinEval_succ_lt`,
  `PaperLib.GenContFract.bcfFinEval_one_succ`, `PaperLib.GenContFract.bcfParamEval_at_zero`,
  `PaperLib.GenContFract.bcfParamEval_at_one`, `PaperLib.GenContFract.bcfParamEval_succ`,
  `PaperLib.GenContFract.bcfParamEval_eq_foldr`, `PaperLib.GenContFract.bcfParamEval_sub`,
  `PaperLib.GenContFract.strictMonoOn_bcfParamEval`,
  `PaperLib.GenContFract.image_bcfParamEval_Icc`, `PaperLib.GenContFract.image_bcfParamEval_Ico`,
  `PaperLib.GenContFract.image_bcfParamEval_Ioo`,
  `PaperLib.GenContFract.diam_image_bcfParamEval_Icc`,
  `PaperLib.GenContFract.diam_image_bcfParamEval_Icc_le`.
- **Infinite evaluation & irrationality**:
  `PaperLib.GenContFract.tendsto_diam_image_bcfParamEval_Icc`,
  `PaperLib.GenContFract.strictAnti_bcfFinEval`, `PaperLib.GenContFract.tendsto_bcfFinEval`,
  `PaperLib.GenContFract.tendsto_bcfParamEval_at_zero`, `PaperLib.GenContFract.bcfInfEval_eq_add`,
  `PaperLib.GenContFract.bcfInfEval_one_mem_Ico`,
  `PaperLib.GenContFract.bcfInfEval_one_pos_of_exists_three_le`,
  `PaperLib.GenContFract.bcfInfEval_one_eq_renyiBranch`,
  `PaperLib.GenContFract.renyiDigit_bcfInfEval_one`,
  `PaperLib.GenContFract.renyiMap_bcfInfEval_one`,
  `PaperLib.GenContFract.iterate_renyiMap_bcfInfEval_one`,
  `PaperLib.GenContFract.bcfInfEval_eq_bcfParamEval`, `PaperLib.GenContFract.fract_bcfInfEval`,
  `PaperLib.GenContFract.floor_bcfInfEval_add_one`,
  `PaperLib.GenContFract.irrational_bcfInfEval_iff`,
  `PaperLib.GenContFract.bcfInfEval_one_injective`.
- **Canonical BCF digits**: `PaperLib.GenContFract.two_le_bcfDigit_succ`,
  `PaperLib.GenContFract.eq_bcfParamEval_renyiMap`,
  `PaperLib.GenContFract.tendsto_bcfFinEval_bcfDigit`,
  `PaperLib.GenContFract.eq_bcfInfEval_bcfDigit`,
  `PaperLib.GenContFract.eq_bcfInfEval_one_bcfDigit`,
  `PaperLib.GenContFract.bcfDigit_bcfInfEval`, `PaperLib.GenContFract.bcfDigit_bcfInfEval_eq`,
  `PaperLib.GenContFract.irrational_iff_frequently_three_le_bcfDigit`.

## References

- A. Rényi, *Representations for real numbers and their ergodic properties*,
  Acta Math. Acad. Sci. Hungar. 8 (1957), 477–493. DOI: `10.1007/bf02020331`.
- R. L. Adler and L. Flatto, *The backward continued fraction map and geodesic flow*,
  Ergodic Theory Dynam. Systems 4 (1984), 487–492. DOI: `10.1017/s0143385700002583`.
- K. Gröchenig and A. Haas, *Backward Continued Fractions and their Invariant Measures*,
  Canad. Math. Bull. 39 (1996), 186–198. DOI: `10.4153/cmb-1996-023-8`.
- K. Dajani and C. Kraaikamp, *The mother of all continued fractions*,
  Colloq. Math. 84/85 (2000), 109–123. DOI: `10.4064/cm-84/85-1-109-123`.
- K. Dajani and C. Kraaikamp, *Ergodic Theory of Numbers*, Carus Math. Monogr. 29, MAA/AMS, 2002.
  DOI: `10.5948/upo9781614440277`.
-/

public section

open Filter Function Set Topology

namespace PaperLib.GenContFract

private lemma range_map_append_last_bcf {α : Type*} (f : ℕ → α) (k : ℕ) :
    (List.range (k + 1)).map f = (List.range k).map f ++ [f k] := by
  rw [List.range_succ, List.map_append, List.map_singleton]

private lemma Ico_eq_Icc_sdiff_right (u v : ℝ) : Ico u v = Icc u v \ {v} :=
  Subset.antisymm (fun _ hx ↦ ⟨⟨hx.1, hx.2.le⟩, hx.2.ne⟩)
    (fun _ ⟨hx, hne⟩ ↦ ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩)

/-! ### Finite Evaluation, Möbius Parametrization, Diameter, and Convergence -/

section EvaluationAndConvergence

/-- `n`-th finite backward continued-fraction convergent `r_n(b₀, b) / s_n(b) ∈ ℝ`. -/
noncomputable def bcfFinEval (b₀ : ℤ) (b : ℕ → ℕ) (n : ℕ) : ℝ :=
  (bcfNumSeq b₀ b n : ℝ) / bcfDenSeq b n

theorem bcfFinEval_def (b₀ : ℤ) (b : ℕ → ℕ) (n : ℕ) :
    bcfFinEval b₀ b n = (bcfNumSeq b₀ b n : ℝ) / bcfDenSeq b n := by rfl

@[simp, grind =] theorem bcfFinEval_zero (b₀ : ℤ) (b : ℕ → ℕ) :
    bcfFinEval b₀ b 0 = (b₀ : ℝ) := by simp [bcfFinEval_def]

theorem bcfFinEval_one (b₀ : ℤ) (b : ℕ → ℕ) :
    bcfFinEval b₀ b 1 = ((b 1 : ℝ) * b₀ - 1) / b 1 := by simp [bcfFinEval_def]

theorem bcfFinEval_congr (b₀ : ℤ) {a b : ℕ → ℕ} {n : ℕ}
    (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) :
    bcfFinEval b₀ a n = bcfFinEval b₀ b n := by
  rw [bcfFinEval_def, bcfFinEval_def, bcfNumSeq_congr b₀ h, bcfDenSeq_congr h]

@[simp, grind =] theorem bcfFinEval_one_const_two (n : ℕ) :
    bcfFinEval 1 (fun _ ↦ 2) n = 1 / ((n : ℝ) + 1) := by
  rw [bcfFinEval_def, bcfNumSeq_one_const_two, bcfDenSeq_const_two]; push_cast; rfl

/-- Additive head splitting `bcfFinEval b₀ b n = (b₀ - 1) + bcfFinEval 1 b n`. -/
theorem bcfFinEval_eq_add (b₀ : ℤ) {b : ℕ → ℕ} {n : ℕ}
    (hb : ∀ j, 1 ≤ j → j ≤ n → 2 ≤ b j) :
    bcfFinEval b₀ b n = ((b₀ : ℝ) - 1) + bcfFinEval 1 b n := by
  have hs : (bcfDenSeq b n : ℝ) ≠ 0 := by exact_mod_cast (bcfDenSeq_pos hb).ne'
  rw [bcfFinEval_def, bcfFinEval_def, bcfNumSeq_eq_mul_add b₀ b n]
  push_cast
  rw [add_div, mul_div_cancel_right₀ _ hs]

/-- Exact one-step convergent drop `r_n / s_n - r_{n+1} / s_{n+1} = 1 / (s_n * s_{n+1})`. -/
theorem bcfFinEval_sub_succ (b₀ : ℤ) {b : ℕ → ℕ} {n : ℕ}
    (hb : ∀ j, 1 ≤ j → j ≤ n + 1 → 2 ≤ b j) :
    bcfFinEval b₀ b n - bcfFinEval b₀ b (n + 1) =
      1 / ((bcfDenSeq b n : ℝ) * bcfDenSeq b (n + 1)) := by
  have hsn : (bcfDenSeq b n : ℝ) ≠ 0 :=
    by exact_mod_cast (bcfDenSeq_pos fun j h1 h2 ↦ hb j h1 (by omega)).ne'
  have hsn1 : (bcfDenSeq b (n + 1) : ℝ) ≠ 0 :=
    by exact_mod_cast (bcfDenSeq_pos hb).ne'
  have hdet : (bcfNumSeq b₀ b n : ℝ) * bcfDenSeq b (n + 1) -
      (bcfNumSeq b₀ b (n + 1) : ℝ) * bcfDenSeq b n = 1 := by
    exact_mod_cast bcfNumSeq_mul_bcfDenSeq_succ_sub b₀ b n
  rw [bcfFinEval_def, bcfFinEval_def, div_sub_div _ _ hsn hsn1]
  congr 1
  linear_combination hdet

/-- Strict one-step decrease `bcfFinEval b₀ b (n + 1) < bcfFinEval b₀ b n`. -/
theorem bcfFinEval_succ_lt (b₀ : ℤ) {b : ℕ → ℕ} {n : ℕ}
    (hb : ∀ j, 1 ≤ j → j ≤ n + 1 → 2 ≤ b j) :
    bcfFinEval b₀ b (n + 1) < bcfFinEval b₀ b n := by
  have hsn : (0 : ℝ) < bcfDenSeq b n :=
    by exact_mod_cast bcfDenSeq_pos fun j h1 h2 ↦ hb j h1 (by omega)
  have hsn1 : (0 : ℝ) < bcfDenSeq b (n + 1) := by exact_mod_cast bcfDenSeq_pos hb
  have h := bcfFinEval_sub_succ b₀ hb
  have hpos : (0 : ℝ) < 1 / ((bcfDenSeq b n : ℝ) * bcfDenSeq b (n + 1)) := by positivity
  linarith

/-- Top-down Rényi-branch shift `bcfFinEval 1 b (n + 1) = renyiBranch (b 1) (bcfFinEval 1 b' n)`. -/
theorem bcfFinEval_one_succ {b : ℕ → ℕ} {n : ℕ}
    (hb : ∀ j, 1 ≤ j → j ≤ n + 1 → 2 ≤ b j) :
    bcfFinEval 1 b (n + 1) =
      renyiBranch (b 1 : ℝ) (bcfFinEval 1 (fun i ↦ b (i + 1)) n) := by
  set b' : ℕ → ℕ := fun i ↦ b (i + 1)
  have hb' : ∀ j, 1 ≤ j → j ≤ n → 2 ≤ b' j := fun j h1 h2 ↦ hb (j + 1) (by omega) (by omega)
  have hs1 : (bcfDenSeq b (n + 1) : ℝ) ≠ 0 := by exact_mod_cast (bcfDenSeq_pos hb).ne'
  have hs' : (bcfDenSeq b' n : ℝ) ≠ 0 := by exact_mod_cast (bcfDenSeq_pos hb').ne'
  have hnum : (bcfNumSeq 1 b (n + 1) : ℝ) = (bcfDenSeq b (n + 1) : ℝ) - bcfDenSeq b' n := by
    have hdiff : (bcfDenSeq b (n + 1) : ℝ) - bcfNumSeq 1 b (n + 1) = bcfDenSeq b' n := by
      exact_mod_cast bcfDenSeq_sub_bcfNumSeq_one_succ b n
    linarith
  have hsum : (bcfDenSeq b (n + 1) : ℝ) =
      ((b 1 : ℝ) - 1) * bcfDenSeq b' n + bcfNumSeq 1 b' n := by
    exact_mod_cast bcfDenSeq_succ_eq_shift b n
  have h1 : (bcfNumSeq 1 b (n + 1) : ℝ) / bcfDenSeq b (n + 1) =
      1 - (bcfDenSeq b' n : ℝ) / bcfDenSeq b (n + 1) := by
    rw [hnum, sub_div, div_self hs1]
  have h2 : (bcfNumSeq 1 b' n : ℝ) / bcfDenSeq b' n + (b 1 : ℝ) - 1 =
      (bcfDenSeq b (n + 1) : ℝ) / bcfDenSeq b' n := by
    rw [hsum]; field_simp [hs']; ring
  rw [bcfFinEval_def, bcfFinEval_def, renyiBranch_def, h1, h2, one_div_div]

/-- Möbius parametrization `((r_n - r_{n-1}) + t * r_{n-1}) / ((s_n - s_{n-1}) + t * s_{n-1})` of
the `n`-th backward continued-fraction fundamental interval. -/
noncomputable def bcfParamEval (b₀ : ℤ) (b : ℕ → ℕ) (n : ℕ) (t : ℝ) : ℝ :=
  (((bcfNumSeq b₀ b n : ℝ) - bcfNumPrev b₀ b n) + t * bcfNumPrev b₀ b n) /
    (((bcfDenSeq b n : ℝ) - bcfDenPrev b n) + t * bcfDenPrev b n)

theorem bcfParamEval_def (b₀ : ℤ) (b : ℕ → ℕ) (n : ℕ) (t : ℝ) :
    bcfParamEval b₀ b n t =
      (((bcfNumSeq b₀ b n : ℝ) - bcfNumPrev b₀ b n) + t * bcfNumPrev b₀ b n) /
        (((bcfDenSeq b n : ℝ) - bcfDenPrev b n) + t * bcfDenPrev b n) := by rfl

@[simp, grind =] theorem bcfParamEval_zero (b₀ : ℤ) (b : ℕ → ℕ) (t : ℝ) :
    bcfParamEval b₀ b 0 t = ((b₀ : ℝ) - 1) + t := by simp [bcfParamEval_def]

/-- Left endpoint formula `bcfParamEval b₀ b n 0 = (r_n - r_{n-1}) / (s_n - s_{n-1})`. -/
theorem bcfParamEval_at_zero (b₀ : ℤ) (b : ℕ → ℕ) (n : ℕ) :
    bcfParamEval b₀ b n 0 =
      ((bcfNumSeq b₀ b n : ℝ) - bcfNumPrev b₀ b n) /
        ((bcfDenSeq b n : ℝ) - bcfDenPrev b n) := by simp [bcfParamEval_def]

/-- Right endpoint formula `bcfParamEval b₀ b n 1 = bcfFinEval b₀ b n = r_n / s_n`. -/
theorem bcfParamEval_at_one (b₀ : ℤ) (b : ℕ → ℕ) (n : ℕ) :
    bcfParamEval b₀ b n 1 = bcfFinEval b₀ b n := by
  rw [bcfParamEval_def, bcfFinEval_def]; congr 1 <;> ring

theorem bcfParamEval_congr (b₀ : ℤ) {a b : ℕ → ℕ} {n : ℕ}
    (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) (t : ℝ) :
    bcfParamEval b₀ a n t = bcfParamEval b₀ b n t := by
  rw [bcfParamEval_def, bcfParamEval_def, bcfNumSeq_congr b₀ h,
    bcfNumPrev_congr b₀ fun j h1 h2 ↦ h j h1 (by omega), bcfDenSeq_congr h,
    bcfDenPrev_congr fun j h1 h2 ↦ h j h1 (by omega)]

/-- One-step composition law `bcfParamEval b₀ b (n + 1) t = bcfParamEval b₀ b n (ψ_{b(n+1)}(t))`
whenever `t + b (n + 1) - 1 ≠ 0`. -/
theorem bcfParamEval_succ (b₀ : ℤ) (b : ℕ → ℕ) (n : ℕ) {t : ℝ}
    (ht : t + (b (n + 1) : ℝ) - 1 ≠ 0) :
    bcfParamEval b₀ b (n + 1) t =
      bcfParamEval b₀ b n (renyiBranch (b (n + 1) : ℝ) t) := by
  rw [bcfParamEval_def, bcfParamEval_def, renyiBranch_def,
    bcfNumSeq_succ_eq_mul_sub_prev, bcfDenSeq_succ_eq_mul_sub_prev,
    bcfNumPrev_succ, bcfDenPrev_succ]
  push_cast
  have hnum : (t + (b (n + 1) : ℝ) - 1) *
      (((bcfNumSeq b₀ b n : ℝ) - bcfNumPrev b₀ b n) +
        (1 - 1 / (t + (b (n + 1) : ℝ) - 1)) * bcfNumPrev b₀ b n) =
      ((b (n + 1) : ℝ) * bcfNumSeq b₀ b n - bcfNumPrev b₀ b n - bcfNumSeq b₀ b n) +
        t * bcfNumSeq b₀ b n := by field_simp [ht]; ring
  have hden : (t + (b (n + 1) : ℝ) - 1) *
      (((bcfDenSeq b n : ℝ) - bcfDenPrev b n) +
        (1 - 1 / (t + (b (n + 1) : ℝ) - 1)) * bcfDenPrev b n) =
      ((b (n + 1) : ℝ) * bcfDenSeq b n - bcfDenPrev b n - bcfDenSeq b n) +
        t * bcfDenSeq b n := by field_simp [ht]; ring
  rw [← hnum, ← hden, mul_div_mul_left _ _ ht]

section ParamValid

variable {b : ℕ → ℕ} {n : ℕ} (hb : ∀ j, 1 ≤ j → j ≤ n → 2 ≤ b j)
include hb

/-- Positivity of the Möbius denominator `(s_n - s_{n-1}) + t * s_{n-1}` for `t ≥ 0`. -/
theorem bcfParamEval_den_pos {t : ℝ} (ht : 0 ≤ t) :
    0 < ((bcfDenSeq b n : ℝ) - bcfDenPrev b n) + t * bcfDenPrev b n := by
  have hdiff : (1 : ℝ) ≤ (bcfDenSeq b n : ℝ) - bcfDenPrev b n := by
    exact_mod_cast one_le_bcfDenSeq_sub_prev hb
  have hprev : (0 : ℝ) ≤ bcfDenPrev b n := by
    exact_mod_cast bcfDenPrev_nonneg fun j h1 h2 ↦ hb j h1 h2.le
  linarith [mul_nonneg ht hprev]

/-- Additive head splitting `bcfParamEval b₀ b n t = (b₀ - 1) + bcfParamEval 1 b n t`. -/
theorem bcfParamEval_eq_add (b₀ : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    bcfParamEval b₀ b n t = ((b₀ : ℝ) - 1) + bcfParamEval 1 b n t := by
  have hden := (bcfParamEval_den_pos hb ht).ne'
  rw [bcfParamEval_def, bcfParamEval_def, bcfNumSeq_eq_mul_add b₀ b n,
    bcfNumPrev_eq_mul_add b₀ b n]
  push_cast
  have hsplit : (((b₀ : ℝ) - 1) * bcfDenSeq b n + bcfNumSeq 1 b n -
        (((b₀ : ℝ) - 1) * bcfDenPrev b n + bcfNumPrev 1 b n) +
        t * (((b₀ : ℝ) - 1) * bcfDenPrev b n + bcfNumPrev 1 b n)) =
      ((b₀ : ℝ) - 1) * (((bcfDenSeq b n : ℝ) - bcfDenPrev b n) + t * bcfDenPrev b n) +
        (((bcfNumSeq 1 b n : ℝ) - bcfNumPrev 1 b n) + t * bcfNumPrev 1 b n) := by ring
  rw [hsplit, add_div, mul_div_cancel_right₀ _ hden]

/-- **Möbius fold identity**: for `2 ≤ b j` (`1 ≤ j ≤ n`) and `0 ≤ t`,
`bcfParamEval b₀ b n t = (b₀ - 1) + [b 1, …, b n].foldr renyiBranch t`. -/
theorem bcfParamEval_eq_foldr (b₀ : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    bcfParamEval b₀ b n t =
      ((b₀ : ℝ) - 1) + ((List.range n).map fun i ↦ (b (i + 1) : ℝ)).foldr renyiBranch t := by
  induction n generalizing t with
  | zero => simp
  | succ k ih =>
    have hbk : (2 : ℝ) ≤ b (k + 1) := by exact_mod_cast hb (k + 1) (by omega) le_rfl
    have hne : t + (b (k + 1) : ℝ) - 1 ≠ 0 := by linarith
    have ht' : 0 ≤ renyiBranch (b (k + 1) : ℝ) t := renyiBranch_nonneg_of_nonneg hbk ht
    rw [bcfParamEval_succ b₀ b k hne, ih (fun j h1 h2 ↦ hb j h1 (by omega)) ht',
      range_map_append_last_bcf (fun i ↦ (b (i + 1) : ℝ)) k, List.foldr_append, List.foldr_cons,
      List.foldr_nil]

/-- **Exact Möbius difference identity**:
`bcfParamEval b₀ b n t - bcfParamEval b₀ b n s = (t - s) / (den(t) * den(s))`. -/
theorem bcfParamEval_sub (b₀ : ℤ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    bcfParamEval b₀ b n t - bcfParamEval b₀ b n s = (t - s) /
      ((((bcfDenSeq b n : ℝ) - bcfDenPrev b n) + t * bcfDenPrev b n) *
        (((bcfDenSeq b n : ℝ) - bcfDenPrev b n) + s * bcfDenPrev b n)) := by
  have hdt := (bcfParamEval_den_pos hb ht).ne'
  have hds := (bcfParamEval_den_pos hb hs).ne'
  have hdet : (bcfNumPrev b₀ b n : ℝ) * bcfDenSeq b n -
      (bcfNumSeq b₀ b n : ℝ) * bcfDenPrev b n = 1 := by
    exact_mod_cast bcfNumPrev_mul_bcfDenSeq_sub b₀ b n
  rw [bcfParamEval_def, bcfParamEval_def, div_sub_div _ _ hdt hds]
  congr 1
  linear_combination (t - s) * hdet

/-- Orientation-preserving strict monotonicity of `bcfParamEval b₀ b n` on `[0, ∞)` for every
order `n : ℕ`. -/
theorem strictMonoOn_bcfParamEval (b₀ : ℤ) :
    StrictMonoOn (bcfParamEval b₀ b n) (Ici (0 : ℝ)) := fun s hs t ht hst ↦ by
  have hsub := bcfParamEval_sub hb b₀ hs ht
  have hpos := div_pos (sub_pos.mpr hst)
    (mul_pos (bcfParamEval_den_pos hb ht) (bcfParamEval_den_pos hb hs))
  linarith

theorem injOn_bcfParamEval (b₀ : ℤ) : InjOn (bcfParamEval b₀ b n) (Ici (0 : ℝ)) :=
  (strictMonoOn_bcfParamEval hb b₀).injOn

theorem continuousOn_bcfParamEval (b₀ : ℤ) :
    ContinuousOn (bcfParamEval b₀ b n) (Ici (0 : ℝ)) := by
  rw [funext (bcfParamEval_def b₀ b n)]
  exact (continuousOn_const.add (continuousOn_id.mul continuousOn_const)).div
    (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
    fun _ ht ↦ (bcfParamEval_den_pos hb ht).ne'

/-- Endpoint gap `bcfParamEval b₀ b n 1 - bcfParamEval b₀ b n 0 = 1 / (s_n * (s_n - s_{n-1}))`. -/
theorem bcfParamEval_at_one_sub_at_zero (b₀ : ℤ) :
    bcfParamEval b₀ b n 1 - bcfParamEval b₀ b n 0 =
      1 / ((bcfDenSeq b n : ℝ) * ((bcfDenSeq b n : ℝ) - bcfDenPrev b n)) := by
  rw [bcfParamEval_sub hb b₀ le_rfl zero_le_one]
  congr 1 <;> ring

/-- Exact closed-interval image `bcfParamEval b₀ b n '' [0, 1] = [φ_n(0), φ_n(1)]`. -/
theorem image_bcfParamEval_Icc (b₀ : ℤ) :
    bcfParamEval b₀ b n '' Icc (0 : ℝ) 1 =
      Icc (bcfParamEval b₀ b n 0) (bcfParamEval b₀ b n 1) := by
  have hcont : ContinuousOn (bcfParamEval b₀ b n) (Icc (0 : ℝ) 1) :=
    (continuousOn_bcfParamEval hb b₀).mono fun _ h ↦ h.1
  have hmono := (strictMonoOn_bcfParamEval hb b₀).monotoneOn
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨hmono le_rfl ht0 ht0, hmono ht0 zero_le_one ht1⟩
  · exact intermediate_value_Icc zero_le_one hcont

/-- Exact half-open image `bcfParamEval b₀ b n '' [0, 1) = [φ_n(0), φ_n(1))`. -/
theorem image_bcfParamEval_Ico (b₀ : ℤ) :
    bcfParamEval b₀ b n '' Ico (0 : ℝ) 1 =
      Ico (bcfParamEval b₀ b n 0) (bcfParamEval b₀ b n 1) := by
  have hinj : InjOn (bcfParamEval b₀ b n) (Icc (0 : ℝ) 1) :=
    (injOn_bcfParamEval hb b₀).mono fun _ h ↦ h.1
  have hinter : Icc (0 : ℝ) 1 ∩ {1} = {1} :=
    inter_eq_right.mpr (singleton_subset_iff.mpr ⟨zero_le_one, le_rfl⟩)
  rw [Ico_eq_Icc_sdiff_right 0 1, hinj.image_sdiff, hinter, image_singleton,
    image_bcfParamEval_Icc hb b₀, ← Ico_eq_Icc_sdiff_right]

/-- Exact open-interval image `bcfParamEval b₀ b n '' (0, 1) = (φ_n(0), φ_n(1))`. -/
theorem image_bcfParamEval_Ioo (b₀ : ℤ) :
    bcfParamEval b₀ b n '' Ioo (0 : ℝ) 1 =
      Ioo (bcfParamEval b₀ b n 0) (bcfParamEval b₀ b n 1) := by
  have hinj : InjOn (bcfParamEval b₀ b n) (Ico (0 : ℝ) 1) :=
    (injOn_bcfParamEval hb b₀).mono fun _ h ↦ h.1
  have hdiff : Ioo (0 : ℝ) 1 = Ico (0 : ℝ) 1 \ {0} :=
    (Ico_sdiff_left (a := (0 : ℝ)) (b := 1)).symm
  have hinter : Ico (0 : ℝ) 1 ∩ {0} = {0} :=
    inter_eq_right.mpr (singleton_subset_iff.mpr ⟨le_rfl, zero_lt_one⟩)
  rw [hdiff, hinj.image_sdiff, hinter, image_singleton, image_bcfParamEval_Ico hb b₀]
  exact Ico_sdiff_left

/-- Exact Euclidean diameter of `bcfParamEval b₀ b n '' [0, 1]`. -/
theorem diam_image_bcfParamEval_Icc (b₀ : ℤ) :
    Metric.diam (bcfParamEval b₀ b n '' Icc (0 : ℝ) 1) =
      1 / ((bcfDenSeq b n : ℝ) * ((bcfDenSeq b n : ℝ) - bcfDenPrev b n)) := by
  have hsn : (0 : ℝ) < bcfDenSeq b n := by exact_mod_cast bcfDenSeq_pos hb
  have hdiff : (1 : ℝ) ≤ (bcfDenSeq b n : ℝ) - bcfDenPrev b n := by
    exact_mod_cast one_le_bcfDenSeq_sub_prev hb
  rw [image_bcfParamEval_Icc hb b₀, Metric.diam, Real.ediam_Icc,
    bcfParamEval_at_one_sub_at_zero hb b₀, ENNReal.toReal_ofReal (by positivity)]

/-- Universal subharmonic diameter bound `diam (bcfParamEval b₀ b n '' [0, 1]) ≤ 1 / (n + 1)`. -/
theorem diam_image_bcfParamEval_Icc_le (b₀ : ℤ) :
    Metric.diam (bcfParamEval b₀ b n '' Icc (0 : ℝ) 1) ≤ 1 / ((n : ℝ) + 1) := by
  rw [diam_image_bcfParamEval_Icc hb b₀]
  have hsn : (n : ℝ) + 1 ≤ bcfDenSeq b n := by exact_mod_cast add_one_le_bcfDenSeq hb
  have hdiff : (1 : ℝ) ≤ (bcfDenSeq b n : ℝ) - bcfDenPrev b n := by
    exact_mod_cast one_le_bcfDenSeq_sub_prev hb
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

end ParamValid

/-- Infinite backward continued-fraction evaluation `[b₀; b 1, b 2, …]⁻ ∈ ℝ` via `limUnder`. -/
noncomputable def bcfInfEval (b₀ : ℤ) (b : ℕ → ℕ) : ℝ := limUnder atTop (bcfFinEval b₀ b)

theorem bcfInfEval_def (b₀ : ℤ) (b : ℕ → ℕ) :
    bcfInfEval b₀ b = limUnder atTop (bcfFinEval b₀ b) := by rfl

theorem bcfInfEval_congr (b₀ : ℤ) {a b : ℕ → ℕ} (h : ∀ i, 1 ≤ i → a i = b i) :
    bcfInfEval b₀ a = bcfInfEval b₀ b := by
  rw [bcfInfEval_def, bcfInfEval_def]
  congr 1; ext n; exact bcfFinEval_congr b₀ fun j hj _ ↦ h j hj

/-- All-`2` infinite evaluation `[1; 2, 2, …]⁻ = 0`. -/
@[simp, grind =] theorem bcfInfEval_one_const_two : bcfInfEval 1 (fun _ ↦ 2) = 0 := by
  have ht : Tendsto (bcfFinEval 1 (fun _ ↦ 2)) atTop (𝓝 0) := by
    convert tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) using 1
    ext n; exact bcfFinEval_one_const_two n
  rw [bcfInfEval_def, ht.limUnder_eq]

section InfConvergence

variable {b : ℕ → ℕ} (hb : ∀ i, 1 ≤ i → 2 ≤ b i)
include hb

/-- Diameter of `bcfParamEval b₀ b n '' [0, 1]` tends to `0` as `n → ∞`. -/
theorem tendsto_diam_image_bcfParamEval_Icc (b₀ : ℤ) :
    Tendsto (fun n ↦ Metric.diam (bcfParamEval b₀ b n '' Icc (0 : ℝ) 1)) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ Metric.diam_nonneg)
    (fun _ ↦ diam_image_bcfParamEval_Icc_le (fun j hj _ ↦ hb j hj) b₀)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- Finite convergents `bcfFinEval b₀ b` are strictly decreasing. -/
theorem strictAnti_bcfFinEval (b₀ : ℤ) : StrictAnti (bcfFinEval b₀ b) :=
  strictAnti_nat_of_succ_lt fun _ ↦ bcfFinEval_succ_lt b₀ fun j hj _ ↦ hb j hj

/-- Lower endpoints `n ↦ bcfParamEval b₀ b n 0` are nondecreasing. -/
theorem monotone_bcfParamEval_at_zero (b₀ : ℤ) :
    Monotone fun n ↦ bcfParamEval b₀ b n 0 :=
  monotone_nat_of_le_succ fun n ↦ by
    have hbn : (2 : ℝ) ≤ b (n + 1) := by exact_mod_cast hb (n + 1) (by omega)
    have hne : (0 : ℝ) + (b (n + 1) : ℝ) - 1 ≠ 0 := by linarith
    have hr0 : 0 ≤ renyiBranch (b (n + 1) : ℝ) 0 := renyiBranch_nonneg_of_nonneg hbn le_rfl
    rw [bcfParamEval_succ b₀ b n hne]
    exact (strictMonoOn_bcfParamEval (fun j hj _ ↦ hb j hj) b₀).monotoneOn le_rfl hr0 hr0

private lemma exists_tendsto_bcfFinEval (b₀ : ℤ) :
    ∃ L : ℝ, Tendsto (bcfFinEval b₀ b) atTop (𝓝 L) ∧
      (∀ n, bcfParamEval b₀ b n 0 ≤ L) ∧ (∀ n, L < bcfFinEval b₀ b n) := by
  have hant := strictAnti_bcfFinEval hb b₀
  have hmon := monotone_bcfParamEval_at_zero hb b₀
  have hlt_pt : ∀ n, bcfParamEval b₀ b n 0 < bcfFinEval b₀ b n := fun n ↦ by
    rw [← bcfParamEval_at_one]
    exact strictMonoOn_bcfParamEval (fun j hj _ ↦ hb j hj) b₀ le_rfl zero_le_one zero_lt_one
  have hbdd_lo : BddBelow (range (bcfFinEval b₀ b)) :=
    ⟨bcfParamEval b₀ b 0 0, by rintro _ ⟨n, rfl⟩; exact (hmon (Nat.zero_le n)).trans (hlt_pt n).le⟩
  have hbdd_hi : BddAbove (range fun n ↦ bcfParamEval b₀ b n 0) :=
    ⟨bcfFinEval b₀ b 0, by
      rintro _ ⟨n, rfl⟩; exact (hlt_pt n).le.trans (hant.antitone (Nat.zero_le n))⟩
  have ht_hi := tendsto_atTop_ciInf hant.antitone hbdd_lo
  have ht_lo := tendsto_atTop_ciSup hmon hbdd_hi
  have hgap : Tendsto (fun n ↦ bcfFinEval b₀ b n - bcfParamEval b₀ b n 0) atTop (𝓝 0) := by
    convert tendsto_diam_image_bcfParamEval_Icc hb b₀ using 1
    ext n
    rw [diam_image_bcfParamEval_Icc (fun j hj _ ↦ hb j hj) b₀,
      ← bcfParamEval_at_one_sub_at_zero (fun j hj _ ↦ hb j hj) b₀, bcfParamEval_at_one]
  have hLeq : (⨅ n, bcfFinEval b₀ b n) = ⨆ n, bcfParamEval b₀ b n 0 := by
    linarith [tendsto_nhds_unique (ht_hi.sub ht_lo) hgap]
  refine ⟨⨅ n, bcfFinEval b₀ b n, ht_hi,
    fun n ↦ hLeq ▸ le_ciSup hbdd_hi n,
    fun n ↦ lt_of_le_of_lt (ciInf_le hbdd_lo (n + 1)) (hant (Nat.lt_succ_self n))⟩

/-- **Convergence of BCF convergents**: `bcfFinEval b₀ b n → bcfInfEval b₀ b` as `n → ∞`. -/
theorem tendsto_bcfFinEval (b₀ : ℤ) :
    Tendsto (bcfFinEval b₀ b) atTop (𝓝 (bcfInfEval b₀ b)) := by
  obtain ⟨_, hL, -, -⟩ := exists_tendsto_bcfFinEval hb b₀
  rw [bcfInfEval_def, hL.limUnder_eq]; exact hL

/-- Left Möbius endpoints `bcfParamEval b₀ b n 0` also converge to `bcfInfEval b₀ b`. -/
theorem tendsto_bcfParamEval_at_zero (b₀ : ℤ) :
    Tendsto (fun n ↦ bcfParamEval b₀ b n 0) atTop (𝓝 (bcfInfEval b₀ b)) := by
  have hgap : Tendsto (fun n ↦ bcfFinEval b₀ b n - bcfParamEval b₀ b n 0) atTop (𝓝 0) := by
    convert tendsto_diam_image_bcfParamEval_Icc hb b₀ using 1
    ext n
    rw [diam_image_bcfParamEval_Icc (fun j hj _ ↦ hb j hj) b₀,
      ← bcfParamEval_at_one_sub_at_zero (fun j hj _ ↦ hb j hj) b₀, bcfParamEval_at_one]
  simpa using (tendsto_bcfFinEval hb b₀).sub hgap

/-- Lower bracketing `bcfParamEval b₀ b n 0 ≤ bcfInfEval b₀ b`. -/
theorem bcfParamEval_at_zero_le_bcfInfEval (b₀ : ℤ) (n : ℕ) :
    bcfParamEval b₀ b n 0 ≤ bcfInfEval b₀ b := by
  obtain ⟨_, hL, hlo, -⟩ := exists_tendsto_bcfFinEval hb b₀
  rw [bcfInfEval_def, hL.limUnder_eq]; exact hlo n

/-- Strict upper bracketing `bcfInfEval b₀ b < bcfFinEval b₀ b n` for every `n : ℕ`. -/
theorem bcfInfEval_lt_bcfFinEval (b₀ : ℤ) (n : ℕ) :
    bcfInfEval b₀ b < bcfFinEval b₀ b n := by
  obtain ⟨_, hL, -, hhi⟩ := exists_tendsto_bcfFinEval hb b₀
  rw [bcfInfEval_def, hL.limUnder_eq]; exact hhi n

/-- Additive head splitting `bcfInfEval b₀ b = (b₀ - 1) + bcfInfEval 1 b`. -/
theorem bcfInfEval_eq_add (b₀ : ℤ) :
    bcfInfEval b₀ b = ((b₀ : ℝ) - 1) + bcfInfEval 1 b :=
  tendsto_nhds_unique (tendsto_bcfFinEval hb b₀) <| by
    convert (tendsto_bcfFinEval hb 1).const_add ((b₀ : ℝ) - 1) using 1
    ext n; exact bcfFinEval_eq_add b₀ fun j hj _ ↦ hb j hj

/-- Unit-interval membership: `bcfInfEval 1 b ∈ [0, 1)` for every sequence with `2 ≤ b i`. -/
theorem bcfInfEval_one_mem_Ico : bcfInfEval 1 b ∈ Ico (0 : ℝ) 1 :=
  ⟨by simpa using bcfParamEval_at_zero_le_bcfInfEval hb 1 0,
    by simpa using bcfInfEval_lt_bcfFinEval hb 1 0⟩

/-- If `3 ≤ b i` for at least one `i ≥ 1`, then `0 < bcfInfEval 1 b`. -/
theorem bcfInfEval_one_pos_of_exists_three_le (h3 : ∃ i, 1 ≤ i ∧ 3 ≤ b i) :
    0 < bcfInfEval 1 b := by
  obtain ⟨i, hi1, hi3⟩ := h3
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi1
  have hbk3 : (3 : ℝ) ≤ b (k + 1) := by exact_mod_cast hi3
  have hr_pos : 0 < renyiBranch (b (k + 1) : ℝ) 0 := by
    rw [renyiBranch_zero_right, sub_pos]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have hne : (0 : ℝ) + (b (k + 1) : ℝ) - 1 ≠ 0 := by linarith
  have h0_le : 0 ≤ bcfParamEval 1 b k 0 := by
    simpa using monotone_bcfParamEval_at_zero hb 1 (Nat.zero_le k)
  have hlt : bcfParamEval 1 b k 0 < bcfParamEval 1 b (k + 1) 0 := by
    rw [bcfParamEval_succ 1 b k hne]
    exact strictMonoOn_bcfParamEval (fun j hj _ ↦ hb j hj) 1 le_rfl hr_pos.le hr_pos
  exact lt_of_le_of_lt h0_le (hlt.trans_le (bcfParamEval_at_zero_le_bcfInfEval hb 1 (k + 1)))

/-- Rényi-branch shift equation `bcfInfEval 1 b = renyiBranch (b 1) (bcfInfEval 1 (shift b))`. -/
theorem bcfInfEval_one_eq_renyiBranch :
    bcfInfEval 1 b = renyiBranch (b 1 : ℝ) (bcfInfEval 1 (fun i ↦ b (i + 1))) := by
  set b' : ℕ → ℕ := fun i ↦ b (i + 1)
  have hb' : ∀ i, 1 ≤ i → 2 ≤ b' i := fun i hi ↦ hb (i + 1) (by omega)
  have hy := bcfInfEval_one_mem_Ico hb'
  have hb1 : (2 : ℝ) ≤ b 1 := by exact_mod_cast hb 1 le_rfl
  have hne : bcfInfEval 1 b' + (b 1 : ℝ) - 1 ≠ 0 := by linarith [hy.1]
  have hcont : ContinuousAt (renyiBranch (b 1 : ℝ)) (bcfInfEval 1 b') :=
    (contDiffAt_renyiBranch 0 hne).continuousAt
  refine tendsto_nhds_unique ((tendsto_bcfFinEval hb 1).comp (tendsto_add_atTop_nat 1)) ?_
  convert hcont.tendsto.comp (tendsto_bcfFinEval hb' 1) using 1
  ext n; exact bcfFinEval_one_succ fun j hj _ ↦ hb j hj

/-- Extracting `renyiDigit` from `bcfInfEval 1 b` recovers `(b 1 : ℤ)`. -/
theorem renyiDigit_bcfInfEval_one : renyiDigit (bcfInfEval 1 b) = (b 1 : ℤ) := by
  have hb' : ∀ i, 1 ≤ i → 2 ≤ b (i + 1) := fun i hi ↦ hb (i + 1) (by omega)
  rw [bcfInfEval_one_eq_renyiBranch hb, ← Int.cast_natCast (b 1)]
  exact renyiDigit_renyiBranch (by exact_mod_cast hb 1 le_rfl) (bcfInfEval_one_mem_Ico hb')

/-- Applying `renyiMap` to `bcfInfEval 1 b` shifts the digit sequence by one step. -/
theorem renyiMap_bcfInfEval_one :
    renyiMap (bcfInfEval 1 b) = bcfInfEval 1 (fun i ↦ b (i + 1)) := by
  have hb' : ∀ i, 1 ≤ i → 2 ≤ b (i + 1) := fun i hi ↦ hb (i + 1) (by omega)
  rw [bcfInfEval_one_eq_renyiBranch hb, ← Int.cast_natCast (b 1)]
  exact renyiMap_renyiBranch (by exact_mod_cast hb 1 le_rfl) (bcfInfEval_one_mem_Ico hb')

/-- Iterated Rényi-map shift `renyiMap^[k] (bcfInfEval 1 b) = bcfInfEval 1 (fun i ↦ b (k + i))`. -/
theorem iterate_renyiMap_bcfInfEval_one (k : ℕ) :
    renyiMap^[k] (bcfInfEval 1 b) = bcfInfEval 1 (fun i ↦ b (k + i)) := by
  induction k generalizing b with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, renyiMap_bcfInfEval_one hb,
      ih fun i hi ↦ hb (i + 1) (by omega)]
    congr 1; ext i; congr 1; omega

/-- Folding expansion of `bcfInfEval 1 b` against its `n`-th tail. -/
theorem bcfInfEval_one_eq_foldr (n : ℕ) :
    bcfInfEval 1 b = ((List.range n).map fun i ↦ (b (i + 1) : ℝ)).foldr renyiBranch
      (bcfInfEval 1 (fun i ↦ b (n + i))) := by
  induction n generalizing b with
  | zero => simp
  | succ k ih =>
    have hb' : ∀ i, 1 ≤ i → 2 ≤ b (i + 1) := fun i hi ↦ hb (i + 1) (by omega)
    have hcons : ((List.range (k + 1)).map fun i ↦ (b (i + 1) : ℝ)) =
        (b 1 : ℝ) :: (List.range k).map fun i ↦ (b (i + 2) : ℝ) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
    rw [hcons, List.foldr_cons, bcfInfEval_one_eq_renyiBranch hb, ih hb',
      show (fun i ↦ b (k + i + 1)) = fun i ↦ b (k + 1 + i) by ext i; congr 1; omega]

/-- Möbius tail formula `bcfInfEval b₀ b = bcfParamEval b₀ b n (bcfInfEval 1 (shift^n b))`. -/
theorem bcfInfEval_eq_bcfParamEval (b₀ : ℤ) (n : ℕ) :
    bcfInfEval b₀ b = bcfParamEval b₀ b n (bcfInfEval 1 (fun i ↦ b (n + i))) := by
  have hb' : ∀ i, 1 ≤ i → 2 ≤ b (n + i) := fun i hi ↦ hb (n + i) (by omega)
  rw [bcfInfEval_eq_add hb b₀, bcfInfEval_one_eq_foldr hb n,
    bcfParamEval_eq_foldr (fun j hj _ ↦ hb j hj) b₀ (bcfInfEval_one_mem_Ico hb').1]

/-- Fractional part of `bcfInfEval b₀ b` equals `bcfInfEval 1 b`. -/
theorem fract_bcfInfEval (b₀ : ℤ) : Int.fract (bcfInfEval b₀ b) = bcfInfEval 1 b := by
  rw [bcfInfEval_eq_add hb b₀,
    show ((b₀ : ℝ) - 1) + bcfInfEval 1 b = bcfInfEval 1 b + ((b₀ - 1 : ℤ) : ℝ) by push_cast; ring,
    Int.fract_add_intCast, Int.fract_eq_self.mpr (bcfInfEval_one_mem_Ico hb)]

/-- Floor of `bcfInfEval b₀ b` plus `1` recovers `b₀`. -/
theorem floor_bcfInfEval_add_one (b₀ : ℤ) : ⌊bcfInfEval b₀ b⌋ + 1 = b₀ := by
  rw [bcfInfEval_eq_add hb b₀,
    show ((b₀ : ℝ) - 1) + bcfInfEval 1 b = bcfInfEval 1 b + ((b₀ - 1 : ℤ) : ℝ) by push_cast; ring,
    Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr (bcfInfEval_one_mem_Ico hb), zero_add,
    sub_add_cancel]

/-- **Exact irrationality characterization for BCF**: for `2 ≤ b i` (`i ≥ 1`),
`bcfInfEval b₀ b` is irrational if and only if `3 ≤ b n` for infinitely many `n`. -/
theorem irrational_bcfInfEval_iff (b₀ : ℤ) :
    Irrational (bcfInfEval b₀ b) ↔ ∃ᶠ n in atTop, 3 ≤ b n := by
  constructor
  · intro hirr
    by_contra hnot
    rw [Filter.not_frequently, Filter.eventually_atTop] at hnot
    obtain ⟨N, hN⟩ := hnot
    have htail : bcfInfEval 1 (fun i ↦ b (N + i)) = 0 := by
      rw [bcfInfEval_congr 1 (b := fun _ ↦ 2) fun i hi ↦ by
        have h2 := hb (N + i) (by omega)
        have hlt3 := hN (N + i) (by omega)
        omega]
      exact bcfInfEval_one_const_two
    let q : ℚ := ((bcfNumSeq b₀ b N - bcfNumPrev b₀ b N : ℤ) : ℚ) /
      ((bcfDenSeq b N - bcfDenPrev b N : ℤ) : ℚ)
    have heval : (q : ℝ) = bcfInfEval b₀ b := by
      rw [bcfInfEval_eq_bcfParamEval hb b₀ N, htail, bcfParamEval_at_zero]; push_cast [q]; rfl
    exact hirr ⟨q, heval⟩
  · intro hfreq ⟨r, hr⟩
    have hfract_rat : bcfInfEval 1 b = ((Int.fract r : ℚ) : ℝ) := by
      rw [← fract_bcfInfEval hb b₀, ← hr, Int.fract, Int.fract, Rat.floor_cast]; push_cast; rfl
    obtain ⟨N, hN⟩ := exists_iterate_renyiMap_eq_zero_of_rat
      (Int.fract_nonneg r) (Int.fract_lt_one r)
    rw [← hfract_rat] at hN
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨m, hmN, hm3⟩ := hfreq (N + 1)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    have hiter0 : renyiMap^[k] (bcfInfEval 1 b) = 0 := by
      rw [show k = (k - N) + N by omega, Function.iterate_add_apply, hN, iterate_renyiMap_zero]
    have hdig2 : (b (k + 1) : ℤ) = 2 := by
      have hd : renyiDigit (bcfInfEval 1 (fun i ↦ b (k + i))) = (b (k + 1) : ℤ) := by
        simpa [Nat.add_comm k 1] using
          renyiDigit_bcfInfEval_one (b := fun i ↦ b (k + i)) fun i hi ↦ hb (k + i) (by omega)
      rw [← hd, ← iterate_renyiMap_bcfInfEval_one hb k, hiter0, renyiDigit_zero]
    omega

end InfConvergence

end EvaluationAndConvergence

/-! ### Canonical BCF Digits and Domain-Authentic Witnesses -/

section CanonicalDigits

/-- Canonical `1`-indexed backward continued-fraction partial quotients `b_n(x)` of any `x : ℝ`,
extracted from `Int.fract x` via `renyiMap` and `renyiDigit`, with `b_0 = 0`. -/
noncomputable def bcfDigit (x : ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (renyiDigit (renyiMap^[k] (Int.fract x))).toNat

theorem bcfDigit_def (x : ℝ) (n : ℕ) :
    bcfDigit x n = match n with
      | 0 => 0
      | k + 1 => (renyiDigit (renyiMap^[k] (Int.fract x))).toNat := by
  cases n <;> rfl

@[simp, grind =] theorem bcfDigit_zero (x : ℝ) : bcfDigit x 0 = 0 := by rfl

@[simp, grind =] theorem bcfDigit_succ (x : ℝ) (k : ℕ) :
    bcfDigit x (k + 1) = (renyiDigit (renyiMap^[k] (Int.fract x))).toNat := by rfl

@[simp, grind =] theorem bcfDigit_fract (x : ℝ) : bcfDigit (Int.fract x) = bcfDigit x := by
  ext n; cases n <;> simp [Int.fract_fract]

theorem bcfDigit_add_intCast (x : ℝ) (m : ℤ) : bcfDigit (x + (m : ℝ)) = bcfDigit x := by
  ext n; cases n <;> simp [Int.fract_add_intCast]

/-- Shift compatibility on `[0, 1)`: `bcfDigit (renyiMap x) (k + 1) = bcfDigit x (k + 2)`. -/
theorem bcfDigit_renyiMap {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (k : ℕ) :
    bcfDigit (renyiMap x) (k + 1) = bcfDigit x (k + 2) := by
  rw [bcfDigit_succ, bcfDigit_succ, Int.fract_eq_self.mpr (renyiMap_mem_Ico x),
    Int.fract_eq_self.mpr hx, Function.iterate_succ_apply]

/-- Canonical BCF digits satisfy `2 ≤ bcfDigit x (k + 1)` for all `x : ℝ` and `k : ℕ`. -/
theorem two_le_bcfDigit_succ (x : ℝ) (k : ℕ) : 2 ≤ bcfDigit x (k + 1) := by
  have hd : 2 ≤ renyiDigit (renyiMap^[k] (Int.fract x)) :=
    two_le_renyiDigit (iterate_renyiMap_mem_Ico ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ k)
  rw [bcfDigit_succ]; omega

theorem two_le_bcfDigit (x : ℝ) {n : ℕ} (hn : 1 ≤ n) : 2 ≤ bcfDigit x n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact two_le_bcfDigit_succ x k

/-- Casting `bcfDigit x (k + 1)` to `ℤ` recovers `renyiDigit (renyiMap^[k] (Int.fract x))` without
any truncation loss. -/
theorem bcfDigit_succ_cast_int (x : ℝ) (k : ℕ) :
    (bcfDigit x (k + 1) : ℤ) = renyiDigit (renyiMap^[k] (Int.fract x)) := by
  have hd : 2 ≤ renyiDigit (renyiMap^[k] (Int.fract x)) :=
    two_le_renyiDigit (iterate_renyiMap_mem_Ico ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ k)
  rw [bcfDigit_succ]; exact Int.toNat_of_nonneg (by omega)

theorem bcfDigit_succ_cast_real (x : ℝ) (k : ℕ) :
    (bcfDigit x (k + 1) : ℝ) = (renyiDigit (renyiMap^[k] (Int.fract x)) : ℝ) := by
  rw [← Int.cast_natCast, bcfDigit_succ_cast_int]

private lemma eq_foldr_renyiBranch_bcfDigit {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    y = ((List.range n).map fun i ↦ (bcfDigit y (i + 1) : ℝ)).foldr renyiBranch
      (renyiMap^[n] y) := by
  induction n generalizing y with
  | zero => simp
  | succ k ih =>
    have hcons : ((List.range (k + 1)).map fun i ↦ (bcfDigit y (i + 1) : ℝ)) =
        (bcfDigit y 1 : ℝ) :: (List.range k).map fun i ↦ (bcfDigit (renyiMap y) (i + 1) : ℝ) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1; refine List.map_congr_left fun i _ ↦ ?_
      exact congrArg Nat.cast (bcfDigit_renyiMap hy i).symm
    rw [hcons, List.foldr_cons, Function.iterate_succ_apply, ← ih (renyiMap_mem_Ico y),
      bcfDigit_succ_cast_real y 0, Int.fract_eq_self.mpr hy, Function.iterate_zero_apply,
      renyiBranch_renyiDigit_renyiMap hy]

/-- Exact `n`-step Möbius remainder formula valid for every real number `x : ℝ`:
`x = bcfParamEval (⌊x⌋ + 1) (bcfDigit x) n (renyiMap^[n] (Int.fract x))`. -/
theorem eq_bcfParamEval_renyiMap (x : ℝ) (n : ℕ) :
    x = bcfParamEval (⌊x⌋ + 1) (bcfDigit x) n (renyiMap^[n] (Int.fract x)) := by
  have hy : Int.fract x ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hrem := iterate_renyiMap_mem_Ico hy n
  rw [bcfParamEval_eq_foldr (fun _ hj _ ↦ two_le_bcfDigit x hj) (⌊x⌋ + 1) hrem.1]
  have hmap : ((List.range n).map fun i ↦ (bcfDigit x (i + 1) : ℝ)) =
      (List.range n).map fun i ↦ (bcfDigit (Int.fract x) (i + 1) : ℝ) := by
    simp only [bcfDigit_fract]
  rw [hmap, ← eq_foldr_renyiBranch_bcfDigit hy n]
  push_cast; rw [add_sub_cancel_right, Int.floor_add_fract]

/-- Finite BCF convergents `bcfFinEval (⌊x⌋ + 1) (bcfDigit x) n` converge to `x` for all `x : ℝ`. -/
theorem tendsto_bcfFinEval_bcfDigit (x : ℝ) :
    Tendsto (bcfFinEval (⌊x⌋ + 1) (bcfDigit x)) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_diam_image_bcfParamEval_Icc (fun _ hi ↦ two_le_bcfDigit x hi) (⌊x⌋ + 1))
  have hb : ∀ j, 1 ≤ j → j ≤ n → 2 ≤ bcfDigit x j := fun _ hj _ ↦ two_le_bcfDigit x hj
  have hrem := iterate_renyiMap_mem_Ico ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ n
  have hx_mem : x ∈ bcfParamEval (⌊x⌋ + 1) (bcfDigit x) n '' Icc (0 : ℝ) 1 :=
    ⟨renyiMap^[n] (Int.fract x), ⟨hrem.1, hrem.2.le⟩, (eq_bcfParamEval_renyiMap x n).symm⟩
  have h1_mem : bcfFinEval (⌊x⌋ + 1) (bcfDigit x) n ∈
      bcfParamEval (⌊x⌋ + 1) (bcfDigit x) n '' Icc (0 : ℝ) 1 :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, bcfParamEval_at_one (⌊x⌋ + 1) (bcfDigit x) n⟩
  have hbdd : Bornology.IsBounded (bcfParamEval (⌊x⌋ + 1) (bcfDigit x) n '' Icc (0 : ℝ) 1) := by
    rw [image_bcfParamEval_Icc hb]; exact isCompact_Icc.isBounded
  simpa only [Real.norm_eq_abs, ← Real.dist_eq] using
    Metric.dist_le_diam_of_mem hbdd h1_mem hx_mem

/-- **Unconditional BCF representation theorem**: `x = bcfInfEval (⌊x⌋ + 1) (bcfDigit x)` for
every real number `x : ℝ` (both rational and irrational). -/
theorem eq_bcfInfEval_bcfDigit (x : ℝ) :
    x = bcfInfEval (⌊x⌋ + 1) (bcfDigit x) :=
  tendsto_nhds_unique (tendsto_bcfFinEval_bcfDigit x)
    (tendsto_bcfFinEval (fun _ hi ↦ two_le_bcfDigit x hi) (⌊x⌋ + 1))

/-- On `[0, 1)`, `x = bcfInfEval 1 (bcfDigit x)`. -/
theorem eq_bcfInfEval_one_bcfDigit {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    x = bcfInfEval 1 (bcfDigit x) := by
  simpa [Int.floor_eq_zero_iff.mpr hx] using eq_bcfInfEval_bcfDigit x

/-- **Digit recovery**: `bcfDigit (bcfInfEval b₀ b) n = b n` for all `n ≥ 1` whenever
`∀ i ≥ 1, 2 ≤ b i`. -/
theorem bcfDigit_bcfInfEval (b₀ : ℤ) {b : ℕ → ℕ} (hb : ∀ i, 1 ≤ i → 2 ≤ b i) {n : ℕ}
    (hn : 1 ≤ n) : bcfDigit (bcfInfEval b₀ b) n = b n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [bcfDigit_succ, fract_bcfInfEval hb b₀, iterate_renyiMap_bcfInfEval_one hb k]
  have hd : renyiDigit (bcfInfEval 1 (fun i ↦ b (k + i))) = (b (k + 1) : ℤ) := by
    simpa [Nat.add_comm k 1] using
      renyiDigit_bcfInfEval_one (b := fun i ↦ b (k + i)) fun i hi ↦ hb (k + i) (by omega)
  rw [hd]; exact Int.toNat_natCast (b (k + 1))

/-- Sequence-level digit recovery when `b 0 = 0` and `∀ i ≥ 1, 2 ≤ b i`. -/
theorem bcfDigit_bcfInfEval_eq (b₀ : ℤ) {b : ℕ → ℕ} (h0 : b 0 = 0)
    (hb : ∀ i, 1 ≤ i → 2 ≤ b i) : bcfDigit (bcfInfEval b₀ b) = b := by
  ext n; cases n with
  | zero => exact h0.symm
  | succ k => exact bcfDigit_bcfInfEval b₀ hb (Nat.succ_pos k)

/-- **Injectivity of `bcfInfEval 1`** on canonical digit sequences
`{b : ℕ → ℕ | b 0 = 0 ∧ ∀ i ≥ 1, 2 ≤ b i}`. -/
theorem bcfInfEval_one_injective :
    InjOn (bcfInfEval 1) {b : ℕ → ℕ | b 0 = 0 ∧ ∀ i, 1 ≤ i → 2 ≤ b i} := by
  intro b₁ hb₁ b₂ hb₂ heq
  rw [← bcfDigit_bcfInfEval_eq 1 hb₁.1 hb₁.2, ← bcfDigit_bcfInfEval_eq 1 hb₂.1 hb₂.2, heq]

/-- **Exact digit characterization of irrationality**: `x : ℝ` is irrational if and only if
`3 ≤ bcfDigit x n` for infinitely many `n`. -/
theorem irrational_iff_frequently_three_le_bcfDigit (x : ℝ) :
    Irrational x ↔ ∃ᶠ n in atTop, 3 ≤ bcfDigit x n := by
  conv_lhs => rw [eq_bcfInfEval_bcfDigit x]
  exact irrational_bcfInfEval_iff (fun _ hi ↦ two_le_bcfDigit x hi) (⌊x⌋ + 1)

end CanonicalDigits

/-! ### Concrete Examples -/

section Examples

/- Parabolic all-`2` and `0` example: `[1; 2, 2, …]⁻ = 0`, `bcfFinEval 1 (2, …) n = 1 / (n + 1)`,
and `bcfDigit 0 n = 2` for all `n ≥ 1`. -/
example :
    bcfInfEval 1 (fun _ ↦ 2) = 0 ∧
      (∀ n : ℕ, bcfFinEval 1 (fun _ ↦ 2) n = 1 / ((n : ℝ) + 1)) ∧
      (∀ n : ℕ, 1 ≤ n → bcfDigit 0 n = 2) ∧ ¬ Irrational (bcfInfEval 1 (fun _ ↦ 2)) :=
  ⟨bcfInfEval_one_const_two, bcfFinEval_one_const_two,
    fun n hn ↦ by
      rw [← bcfInfEval_one_const_two]
      exact bcfDigit_bcfInfEval 1 (fun _ _ ↦ le_rfl) hn,
    by rw [bcfInfEval_one_const_two]; exact not_irrational_zero⟩

/- Rational `1 / 2` example: `1 / 2 = [1; 3, 2, 2, …]⁻` has `bcfDigit (1 / 2) 1 = 3` and
`bcfDigit (1 / 2) n = 2` for all `n ≥ 2`. -/
example :
    let b : ℕ → ℕ := fun | 0 => 0 | 1 => 3 | _ + 2 => 2
    bcfInfEval 1 b = (1 / 2 : ℝ) ∧ bcfDigit (1 / 2 : ℝ) 1 = 3 ∧
      (∀ n : ℕ, 2 ≤ n → bcfDigit (1 / 2 : ℝ) n = 2) := by
  dsimp only
  let b : ℕ → ℕ := fun | 0 => 0 | 1 => 3 | _ + 2 => 2
  have hb : ∀ i, 1 ≤ i → 2 ≤ b i := by
    intro i hi
    rcases i with _ | _ | k
    · omega
    · norm_num [b]
    · change 2 ≤ 2; exact le_rfl
  have hshift : bcfInfEval 1 (fun i ↦ b (i + 1)) = 0 := by
    rw [bcfInfEval_congr 1 (b := fun _ ↦ 2) fun i hi ↦ by
      cases i with | zero => omega | succ _ => rfl]
    exact bcfInfEval_one_const_two
  have hval : bcfInfEval 1 b = (1 / 2 : ℝ) := by
    rw [bcfInfEval_one_eq_renyiBranch hb, hshift, renyiBranch_zero_right]
    norm_num [b]
  refine ⟨hval, ?_, fun n hn ↦ ?_⟩
  · rw [← hval]; exact bcfDigit_bcfInfEval 1 hb le_rfl
  · rw [← hval, bcfDigit_bcfInfEval 1 hb (by omega)]
    rcases n with _ | _ | k <;> [omega; omega; rfl]

/- Periodic irrational example: `[1; 3, 3, 3, …]⁻ = (√5 - 1) / 2` is irrational and has constant
canonical BCF digits `bcfDigit ((√5 - 1) / 2) n = 3` for all `n ≥ 1`. -/
example :
    bcfInfEval 1 (fun _ ↦ 3) = (√5 - 1) / 2 ∧
      Irrational (bcfInfEval 1 (fun _ ↦ 3)) ∧
      ∀ n : ℕ, 1 ≤ n → bcfDigit ((√5 - 1) / 2) n = 3 := by
  have hb : ∀ i, 1 ≤ i → 2 ≤ (fun _ : ℕ ↦ 3) i := fun _ _ ↦ by norm_num
  set x := bcfInfEval 1 (fun _ ↦ 3)
  have hx_mem := bcfInfEval_one_mem_Ico hb
  have hx_rec : x = 1 - 1 / (x + 2) := by
    have h := bcfInfEval_one_eq_renyiBranch hb
    rw [renyiBranch_def] at h
    convert h using 3; ring
  have hquad : (2 * x + 1) ^ 2 = 5 := by
    have hx2 : x + 2 ≠ 0 := by linarith [hx_mem.1]
    have hmul : x * (x + 2) = x + 1 := by
      have := congrArg (· * (x + 2)) hx_rec
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hx2] at this
      linarith
    nlinarith
  have hsqrt : 2 * x + 1 = √5 := by
    rw [← Real.sqrt_sq (by linarith [hx_mem.1] : 0 ≤ 2 * x + 1), hquad]
  have hx_eq : x = (√5 - 1) / 2 := by linarith
  have hirr : Irrational x := (irrational_bcfInfEval_iff hb 1).mpr
    (Filter.Eventually.frequently (Filter.Eventually.of_forall fun _ ↦ le_rfl))
  exact ⟨hx_eq, hirr, fun n hn ↦ by rw [← hx_eq]; exact bcfDigit_bcfInfEval 1 hb hn⟩

end Examples

end PaperLib.GenContFract
