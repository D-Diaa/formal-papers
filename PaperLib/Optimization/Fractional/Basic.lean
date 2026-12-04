module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.Complex.Norm

/-!
# Lagrangian Dual and Quadratic Transform for Fractional Programming

This module formalizes two fundamental convex-concave decoupling transforms in fractional
programming (Shen–Yu 2018):

1. **Lagrangian dual transform for sum-of-logarithms**
   (`PaperLib.Optimization.FractionalProgramming.lagrangianDualObj`): for nonnegative weights `w`,
   nonnegative signal powers `a`, positive interference-plus-noise powers `b`, and auxiliary
   variables `γ > -1`, `lagrangianDualObj w a b γ ≤ ∑ n, w n * Real.log (1 + a n / b n)`,
   with equality at `γ n = a n / b n` and (for `0 ≤ w n`) if and only if `γ n = a n / b n`
   on every positive-weight coordinate (`0 < w n`).
2. **Multidimensional quadratic transform**
   (`PaperLib.Optimization.FractionalProgramming.quadTransformObj`): for complex numerators `c`,
   positive real denominators `d`, and auxiliary variables `y`,
   `quadTransformObj c d y ≤ ∑ n, ‖c n‖ ^ 2 / d n`, with equality at
   `y n = star (c n) / (d n : ℂ)` and (for `0 < d n`) if and only if
   `y n = star (c n) / (d n : ℂ)` for every index `n`.

## Main declarations

- `PaperLib.Optimization.FractionalProgramming.lagrangianDualObj`,
  `PaperLib.Optimization.FractionalProgramming.lagrangianDualObj_def`,
  `PaperLib.Optimization.FractionalProgramming.lagrangianDualObj_zero_weight`,
  `PaperLib.Optimization.FractionalProgramming.lagrangianDualObj_le`,
  `PaperLib.Optimization.FractionalProgramming.lagrangianDualObj_eq_of_eq`,
  `PaperLib.Optimization.FractionalProgramming.lagrangianDualObj_eq_iff`.
- `PaperLib.Optimization.FractionalProgramming.quadTransformObj`,
  `PaperLib.Optimization.FractionalProgramming.quadTransformObj_def`,
  `PaperLib.Optimization.FractionalProgramming.quadTransformObj_zero_left`,
  `PaperLib.Optimization.FractionalProgramming.quadTransformObj_zero_right`,
  `PaperLib.Optimization.FractionalProgramming.quadTransformObj_le`,
  `PaperLib.Optimization.FractionalProgramming.quadTransformObj_eq_of_eq`,
  `PaperLib.Optimization.FractionalProgramming.quadTransformObj_eq_iff`.
- `PaperLib.Optimization.FractionalProgramming.exists_fin_two_lagrangianDualObj_strict_and_eq`,
  `PaperLib.Optimization.FractionalProgramming.exists_fin_two_quadTransformObj_strict_and_eq`.
-/

public section

namespace PaperLib.Optimization.FractionalProgramming

/-! ### Lagrangian Dual Transform -/

section LagrangianDual

/-- Lagrangian dual objective for weighted sum-of-logarithms fractional programming:
`∑ n, w n * Real.log (1 + γ n) - ∑ n, w n * γ n + ∑ n, w n * (1 + γ n) * a n / (a n + b n)`. -/
noncomputable def lagrangianDualObj {N : ℕ} (w a b γ : Fin N → ℝ) : ℝ :=
  ∑ n, w n * Real.log (1 + γ n) - ∑ n, w n * γ n +
    ∑ n, w n * (1 + γ n) * a n / (a n + b n)

/-- Definitional equality for `lagrangianDualObj`. -/
theorem lagrangianDualObj_def {N : ℕ} (w a b γ : Fin N → ℝ) :
    lagrangianDualObj w a b γ =
      ∑ n, w n * Real.log (1 + γ n) - ∑ n, w n * γ n +
        ∑ n, w n * (1 + γ n) * a n / (a n + b n) := by rfl

/-- Evaluating `lagrangianDualObj` at zero weights yields `0`. -/
@[simp]
theorem lagrangianDualObj_zero_weight {N : ℕ} (a b γ : Fin N → ℝ) :
    lagrangianDualObj 0 a b γ = 0 := by
  simp [lagrangianDualObj_def]

private lemma lagrangianDual_term_sub_eq {w a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hγ : -1 < γ) :
    w * Real.log (1 + a / b) -
        (w * Real.log (1 + γ) - w * γ + w * (1 + γ) * a / (a + b)) =
      w * ((b * (1 + γ) / (a + b) - 1) - Real.log (b * (1 + γ) / (a + b))) := by
  have hab : a + b ≠ 0 := by linarith
  have hb0 : b ≠ 0 := hb.ne'
  have h1γ : 0 < 1 + γ := by linarith
  have h1ab : 0 < 1 + a / b := by positivity
  have hratio : (1 + γ) / (1 + a / b) = b * (1 + γ) / (a + b) := by
    field_simp
    ring
  rw [← hratio, Real.log_div h1γ.ne' h1ab.ne', hratio]
  have halg : γ - (1 + γ) * a / (a + b) = b * (1 + γ) / (a + b) - 1 := by
    field_simp
    ring
  calc
    w * Real.log (1 + a / b) - (w * Real.log (1 + γ) - w * γ + w * (1 + γ) * a / (a + b))
        = w * (Real.log (1 + a / b) - Real.log (1 + γ)) +
            w * (γ - (1 + γ) * a / (a + b)) := by ring
    _ = w * (-(Real.log (1 + γ) - Real.log (1 + a / b))) +
            w * (b * (1 + γ) / (a + b) - 1) := by rw [halg]; ring
    _ = w * ((b * (1 + γ) / (a + b) - 1) -
            (Real.log (1 + γ) - Real.log (1 + a / b))) := by ring

private lemma lagrangianDual_sub_eq_sum {N : ℕ} (w : Fin N → ℝ) {a b γ : Fin N → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 < b n) (hγ : ∀ n, -1 < γ n) :
    (∑ n, w n * Real.log (1 + a n / b n)) - lagrangianDualObj w a b γ =
      ∑ n, w n *
        ((b n * (1 + γ n) / (a n + b n) - 1) - Real.log (b n * (1 + γ n) / (a n + b n))) := by
  rw [lagrangianDualObj_def]
  have hsum :
      (∑ n, w n * Real.log (1 + a n / b n)) -
          (∑ n, w n * Real.log (1 + γ n) - ∑ n, w n * γ n +
            ∑ n, w n * (1 + γ n) * a n / (a n + b n)) =
        ∑ n, (w n * Real.log (1 + a n / b n) -
          (w n * Real.log (1 + γ n) - w n * γ n + w n * (1 + γ n) * a n / (a n + b n))) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsum]
  exact Finset.sum_congr rfl fun n _ ↦ lagrangianDual_term_sub_eq (ha n) (hb n) (hγ n)

/-- Upper bound for the Lagrangian dual transform: for nonnegative weights `w`, nonnegative
numerators `a`, positive denominators `b`, and auxiliary variables `γ > -1`,
`lagrangianDualObj w a b γ ≤ ∑ n, w n * Real.log (1 + a n / b n)`. -/
theorem lagrangianDualObj_le {N : ℕ} {w a b γ : Fin N → ℝ}
    (hw : ∀ n, 0 ≤ w n) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 < b n) (hγ : ∀ n, -1 < γ n) :
    lagrangianDualObj w a b γ ≤ ∑ n, w n * Real.log (1 + a n / b n) := by
  rw [← sub_nonneg, lagrangianDual_sub_eq_sum w ha hb hγ]
  refine Finset.sum_nonneg fun n _ ↦ ?_
  have ht_pos : 0 < b n * (1 + γ n) / (a n + b n) := by
    have h1 : 0 < 1 + γ n := by linarith [hγ n]
    have h2 : 0 < a n + b n := by linarith [ha n, hb n]
    exact div_pos (mul_pos (hb n) h1) h2
  have hlog : Real.log (b n * (1 + γ n) / (a n + b n)) ≤
      b n * (1 + γ n) / (a n + b n) - 1 := Real.log_le_sub_one_of_pos ht_pos
  exact mul_nonneg (hw n) (sub_nonneg.mpr hlog)

/-- Exact attainment of the sum-of-logarithms objective by `lagrangianDualObj` when
`γ n = a n / b n` for all `n`. -/
theorem lagrangianDualObj_eq_of_eq {N : ℕ} (w : Fin N → ℝ) {a b γ : Fin N → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 < b n) (hγ : ∀ n, γ n = a n / b n) :
    lagrangianDualObj w a b γ = ∑ n, w n * Real.log (1 + a n / b n) := by
  have hγ' : ∀ n, -1 < γ n := fun n ↦ by
    rw [hγ n]
    have hnonneg : 0 ≤ a n / b n := div_nonneg (ha n) (hb n).le
    linarith
  rw [eq_comm, ← sub_eq_zero, lagrangianDual_sub_eq_sum w ha hb hγ']
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hab : a n + b n ≠ 0 := by linarith [ha n, hb n]
  have hb0 : b n ≠ 0 := (hb n).ne'
  have ht_one : b n * (1 + γ n) / (a n + b n) = 1 := by
    rw [hγ n]
    field_simp
    ring
  rw [ht_one, sub_self, Real.log_one, sub_zero, mul_zero]

/-- Characterization of equality in `lagrangianDualObj_le`: for `0 ≤ w n`, `0 ≤ a n`, `0 < b n`,
and `-1 < γ n`, equality holds if and only if `γ n = a n / b n` for all `n` with `0 < w n`. -/
theorem lagrangianDualObj_eq_iff {N : ℕ} {w a b γ : Fin N → ℝ}
    (hw : ∀ n, 0 ≤ w n) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 < b n) (hγ : ∀ n, -1 < γ n) :
    lagrangianDualObj w a b γ = ∑ n, w n * Real.log (1 + a n / b n) ↔
      ∀ n, 0 < w n → γ n = a n / b n := by
  rw [eq_comm, ← sub_eq_zero, lagrangianDual_sub_eq_sum w ha hb hγ]
  have ht_pos : ∀ n, 0 < b n * (1 + γ n) / (a n + b n) := fun n ↦ by
    have h1 : 0 < 1 + γ n := by linarith [hγ n]
    have h2 : 0 < a n + b n := by linarith [ha n, hb n]
    exact div_pos (mul_pos (hb n) h1) h2
  have hterm_nonneg : ∀ n ∈ Finset.univ, 0 ≤ w n *
      ((b n * (1 + γ n) / (a n + b n) - 1) - Real.log (b n * (1 + γ n) / (a n + b n))) :=
    fun n _ ↦ mul_nonneg (hw n) (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (ht_pos n)))
  rw [Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg]
  simp only [Finset.mem_univ, forall_true_left]
  refine forall_congr' fun n ↦ ?_
  have hab : a n + b n ≠ 0 := by linarith [ha n, hb n]
  have hb0 : b n ≠ 0 := (hb n).ne'
  have ht_iff : b n * (1 + γ n) / (a n + b n) = 1 ↔ γ n = a n / b n := by
    constructor
    · intro h
      have hmul : b n * (1 + γ n) = a n + b n := (div_eq_one_iff_eq hab).mp h
      field_simp
      linarith
    · intro h
      rw [h]
      field_simp
      ring
  constructor
  · intro hmul hw_pos
    rcases mul_eq_zero.mp hmul with hw0 | hlog0
    · exact False.elim (hw_pos.ne' hw0)
    · by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos (ht_pos n) (fun ht1 ↦ hne (ht_iff.mp ht1))
      linarith
  · intro h
    rcases eq_or_lt_of_le (hw n) with hw0 | hw_pos
    · rw [← hw0, zero_mul]
    · have ht1 : b n * (1 + γ n) / (a n + b n) = 1 := ht_iff.mpr (h hw_pos)
      rw [ht1, sub_self, Real.log_one, sub_zero, mul_zero]

end LagrangianDual

/-! ### Multidimensional Quadratic Transform -/

section QuadraticTransform

/-- Multidimensional quadratic transform objective for complex fractional programming:
`∑ n, 2 * Complex.re (y n * c n) - ∑ n, ‖y n‖ ^ 2 * d n`. -/
noncomputable def quadTransformObj {N : ℕ} (c : Fin N → ℂ) (d : Fin N → ℝ)
    (y : Fin N → ℂ) : ℝ :=
  ∑ n, 2 * Complex.re (y n * c n) - ∑ n, ‖y n‖ ^ 2 * d n

/-- Definitional equality for `quadTransformObj`. -/
theorem quadTransformObj_def {N : ℕ} (c : Fin N → ℂ) (d : Fin N → ℝ) (y : Fin N → ℂ) :
    quadTransformObj c d y = ∑ n, 2 * Complex.re (y n * c n) - ∑ n, ‖y n‖ ^ 2 * d n := by rfl

/-- Evaluating `quadTransformObj` at `c = 0` yields `-∑ n, ‖y n‖ ^ 2 * d n`. -/
@[simp]
theorem quadTransformObj_zero_left {N : ℕ} (d : Fin N → ℝ) (y : Fin N → ℂ) :
    quadTransformObj (0 : Fin N → ℂ) d y = -∑ n, ‖y n‖ ^ 2 * d n := by
  simp [quadTransformObj_def]

/-- Evaluating `quadTransformObj` at `y = 0` yields `0`. -/
@[simp]
theorem quadTransformObj_zero_right {N : ℕ} (c : Fin N → ℂ) (d : Fin N → ℝ) :
    quadTransformObj c d (0 : Fin N → ℂ) = 0 := by
  simp [quadTransformObj_def]

private lemma quadTransform_term_sub_eq (c : ℂ) {d : ℝ} (hd : d ≠ 0) (y : ℂ) :
    ‖c‖ ^ 2 / d - (2 * Complex.re (y * c) - ‖y‖ ^ 2 * d) =
      d * ‖y - star c / (d : ℂ)‖ ^ 2 := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := fun z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hre_div : (star c / (d : ℂ)).re = c.re / d := by
    simp [Complex.div_ofReal_re]
  have him_div : (star c / (d : ℂ)).im = -c.im / d := by
    simp [Complex.div_ofReal_im]
  rw [hsq c, hsq y, hsq (y - star c / (d : ℂ))]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, hre_div, him_div]
  field_simp
  ring

private lemma quadTransform_sub_eq_sum {N : ℕ} (c : Fin N → ℂ) {d : Fin N → ℝ}
    (y : Fin N → ℂ) (hd : ∀ n, d n ≠ 0) :
    (∑ n, ‖c n‖ ^ 2 / d n) - quadTransformObj c d y =
      ∑ n, d n * ‖y n - star (c n) / (d n : ℂ)‖ ^ 2 := by
  rw [quadTransformObj_def]
  have hsum :
      (∑ n, ‖c n‖ ^ 2 / d n) - (∑ n, 2 * Complex.re (y n * c n) - ∑ n, ‖y n‖ ^ 2 * d n) =
        ∑ n, (‖c n‖ ^ 2 / d n - (2 * Complex.re (y n * c n) - ‖y n‖ ^ 2 * d n)) := by
    simp only [Finset.sum_sub_distrib]
  rw [hsum]
  exact Finset.sum_congr rfl fun n _ ↦ quadTransform_term_sub_eq (c n) (hd n) (y n)

/-- Upper bound for the multidimensional quadratic transform: for positive real denominators `d`,
`quadTransformObj c d y ≤ ∑ n, ‖c n‖ ^ 2 / d n`. -/
theorem quadTransformObj_le {N : ℕ} (c : Fin N → ℂ) {d : Fin N → ℝ} (y : Fin N → ℂ)
    (hd : ∀ n, 0 < d n) :
    quadTransformObj c d y ≤ ∑ n, ‖c n‖ ^ 2 / d n := by
  rw [← sub_nonneg, quadTransform_sub_eq_sum c y fun n ↦ (hd n).ne']
  exact Finset.sum_nonneg fun n _ ↦ mul_nonneg (hd n).le (sq_nonneg _)

/-- Exact attainment of the quadratic ratio sum by `quadTransformObj` when
`y n = star (c n) / (d n : ℂ)` for all `n`. -/
theorem quadTransformObj_eq_of_eq {N : ℕ} (c : Fin N → ℂ) {d : Fin N → ℝ} {y : Fin N → ℂ}
    (hd : ∀ n, 0 < d n) (hy : ∀ n, y n = star (c n) / (d n : ℂ)) :
    quadTransformObj c d y = ∑ n, ‖c n‖ ^ 2 / d n := by
  rw [eq_comm, ← sub_eq_zero, quadTransform_sub_eq_sum c y fun n ↦ (hd n).ne']
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [hy n, sub_self, norm_zero, sq, mul_zero, mul_zero]

/-- Characterization of equality in `quadTransformObj_le`: for positive real denominators `d`,
`quadTransformObj c d y = ∑ n, ‖c n‖ ^ 2 / d n` if and only if
`y n = star (c n) / (d n : ℂ)` for every `n`. -/
theorem quadTransformObj_eq_iff {N : ℕ} (c : Fin N → ℂ) {d : Fin N → ℝ} (y : Fin N → ℂ)
    (hd : ∀ n, 0 < d n) :
    quadTransformObj c d y = ∑ n, ‖c n‖ ^ 2 / d n ↔
      ∀ n, y n = star (c n) / (d n : ℂ) := by
  rw [eq_comm, ← sub_eq_zero, quadTransform_sub_eq_sum c y fun n ↦ (hd n).ne']
  have hnonneg : ∀ n ∈ Finset.univ, 0 ≤ d n * ‖y n - star (c n) / (d n : ℂ)‖ ^ 2 :=
    fun n _ ↦ mul_nonneg (hd n).le (sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  simp only [Finset.mem_univ, forall_true_left]
  refine forall_congr' fun n ↦ ?_
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hd0 | hnorm0
    · exact False.elim ((hd n).ne' hd0)
    · rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hnorm0
      exact hnorm0
  · intro hy
    rw [hy, sub_self, norm_zero, sq, mul_zero, mul_zero]

end QuadraticTransform

/-! ### Concrete `Fin 2` Witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness exhibiting strict inequality for suboptimal `γ`, equality at
`γ n = a n / b n`, and non-uniqueness on a zero-weight coordinate in `lagrangianDualObj`. -/
theorem exists_fin_two_lagrangianDualObj_strict_and_eq :
    ∃ (w a b γOpt γSub : Fin 2 → ℝ),
      (∀ n, 0 ≤ w n) ∧ (∀ n, 0 ≤ a n) ∧ (∀ n, 0 < b n) ∧
      (∀ n, -1 < γOpt n) ∧ (∀ n, -1 < γSub n) ∧
      w 1 = 0 ∧ γOpt 1 ≠ a 1 / b 1 ∧
      lagrangianDualObj w a b γSub < ∑ n, w n * Real.log (1 + a n / b n) ∧
      lagrangianDualObj w a b γOpt = ∑ n, w n * Real.log (1 + a n / b n) := by
  refine ⟨![1, 0], ![3, 2], ![1, 5], ![3, 7], ![0, 7], ?_⟩
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num, rfl, by norm_num, ?_, ?_⟩
  · simp only [lagrangianDualObj_def, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, add_zero, zero_div, sub_zero, one_mul,
      Real.log_one]
    have hlog : Real.log 4 > 3 / 4 := by
      have h1 : Real.log (1 / 4) < 1 / 4 - 1 :=
        Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
      have h2 : Real.log (1 / 4) = -Real.log 4 := by
        rw [one_div, Real.log_inv]
      linarith
    linarith
  · rw [lagrangianDualObj_eq_iff]
    · intro i hi
      fin_cases i
      · norm_num
      · simp at hi
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num

/-- Concrete `Fin 2` witness exhibiting strict inequality for suboptimal `y` and exact equality at
`y n = star (c n) / (d n : ℂ)` in `quadTransformObj`. -/
theorem exists_fin_two_quadTransformObj_strict_and_eq :
    ∃ (c : Fin 2 → ℂ) (d : Fin 2 → ℝ) (yOpt ySub : Fin 2 → ℂ),
      (∀ n, 0 < d n) ∧
      quadTransformObj c d ySub < ∑ n, ‖c n‖ ^ 2 / d n ∧
      quadTransformObj c d yOpt = ∑ n, ‖c n‖ ^ 2 / d n := by
  refine ⟨![1 + Complex.I, 2 - Complex.I], ![2, 5],
    ![(1 - Complex.I) / 2, (2 + Complex.I) / 5], (0 : Fin 2 → ℂ),
    fun i ↦ by fin_cases i <;> norm_num, ?_, ?_⟩
  · simp only [quadTransformObj_zero_right, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.sq_norm, Complex.normSq_apply]
    norm_num
  · rw [quadTransformObj_eq_of_eq]
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> simp; ring

end Witnesses

end PaperLib.Optimization.FractionalProgramming
