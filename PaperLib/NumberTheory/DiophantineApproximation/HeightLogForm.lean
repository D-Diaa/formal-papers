module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.Height.Affine
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.NumberTheory.Height.FundamentalInequality
import TauCeti.NumberTheory.Height.LinearForm
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.Height.Rat

/-!
# Modified Logarithmic Weil Height, Liouville Inequalities, and Linear Forms in Logarithms

This module develops foundational estimates connecting the absolute logarithmic Weil height on a
number field `K` to Baker-type linear forms in complex and real logarithms, using standard Lean
axioms only.

## Main definitions

* `PaperLib.NumberField.BakerThueMahler.modifiedLogHeight`: the modified logarithmic height
  `h'(σ, α) = max (h(α), ‖log (σ α)‖ / [K : ℚ], 1 / [K : ℚ])` relative to a complex embedding
  `σ : K →+* ℂ`.
* `PaperLib.NumberField.BakerThueMahler.modifiedLogHeightReal`: the real-embedding analogue
  `h'ℝ(σ, α) = max (h(α), |log (σ α)| / [K : ℚ], 1 / [K : ℚ])` for `σ : K →+* ℝ`.
* `PaperLib.NumberField.BakerThueMahler.logForm`: the complex linear form in logarithms
  `∑ i, b i * Complex.log (σ (α i))`.
* `PaperLib.NumberField.BakerThueMahler.realLogForm`: the real linear form in logarithms
  `∑ i, b i * Real.log (σ (α i))`.

## Main results

* Height arithmetic for `NumberField.absLogHeight₁`: `absLogHeight₁_zpow`, `absLogHeight₁_mul_le`,
  `absLogHeight₁_prod_le`, `absLogHeight₁_add_le`, `absLogHeight₁_sub_le`, `absLogHeight₁_sum_le`,
  and `absLogHeight₁_neg`.
* Product-formula Liouville lower bounds for nonzero elements, differences, multiplicative
  combinations `∏ α i ^ b i - 1`, and nonzero determinants `(A.map σ).det`.
* Row-height bound `logHeightAff_intCast_mul_pow_mul_pow_le` for rows of the form
  `j ↦ (c j : K) * α₁ ^ r j * α₂ ^ s j` with bounded integer coefficients and exponents.
* Exact real and complex exponential-logarithm transition inequalities linking `|exp x - 1|` and
  `‖exp z - 1‖` to `|x|` and `min_{k ∈ ℤ} ‖z + 2πik‖`.
* Concrete non-vacuity and sanity witnesses on `ℚ` (`2`, `3`, and `3^2 * 2^(-3) - 1 = 1/8`).

## References

* A. Baker, *Linear forms in the logarithms of algebraic numbers*, Mathematika **13** (1966),
  204–216, doi:10.1112/s0025579300003971.
* A. Baker, *Transcendental Number Theory*, Cambridge University Press, 1975,
  doi:10.1017/cbo9780511565977.
* M. Laurent, M. Mignotte, and Yu. Nesterenko, *Formes linéaires en deux logarithmes et
  déterminants d'interpolation*, J. Number Theory **55** (1995), 285–321,
  doi:10.1006/jnth.1995.1141.
* M. Laurent, *Linear forms in two logarithms and interpolation determinants II*, Acta Arith.
  **133** (2008), 325–348, doi:10.4064/aa133-4-3.
* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren der
  mathematischen Wissenschaften **326**, Springer, 2000, doi:10.1007/978-3-662-11569-5.
-/

public section

namespace PaperLib.NumberField.BakerThueMahler

open scoped BigOperators

private lemma finrank_pos_real (K : Type*) [Field K] [NumberField K] :
    (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
  exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)

section ModifiedLogHeight

variable {K : Type*} [Field K] [NumberField K]

/-- The modified logarithmic Weil height of `α : K` relative to a complex embedding `σ : K →+* ℂ`,
defined as `max (h(α), ‖log (σ α)‖ / [K : ℚ], 1 / [K : ℚ])`. -/
noncomputable def modifiedLogHeight (σ : K →+* ℂ) (α : K) : ℝ :=
  max (NumberField.absLogHeight₁ α)
    (max (‖Complex.log (σ α)‖ / (Module.finrank ℚ K : ℝ))
      (1 / (Module.finrank ℚ K : ℝ)))

/-- The modified logarithmic Weil height of `α : K` relative to a real embedding `σ : K →+* ℝ`,
defined as `max (h(α), |log (σ α)| / [K : ℚ], 1 / [K : ℚ])`. -/
noncomputable def modifiedLogHeightReal (σ : K →+* ℝ) (α : K) : ℝ :=
  max (NumberField.absLogHeight₁ α)
    (max (|Real.log (σ α)| / (Module.finrank ℚ K : ℝ))
      (1 / (Module.finrank ℚ K : ℝ)))

/-- Definitional unfolding lemma for `modifiedLogHeight`. -/
theorem modifiedLogHeight_def (σ : K →+* ℂ) (α : K) :
    modifiedLogHeight σ α =
      max (NumberField.absLogHeight₁ α)
        (max (‖Complex.log (σ α)‖ / (Module.finrank ℚ K : ℝ))
          (1 / (Module.finrank ℚ K : ℝ))) := by
  rfl

/-- Definitional unfolding lemma for `modifiedLogHeightReal`. -/
theorem modifiedLogHeightReal_def (σ : K →+* ℝ) (α : K) :
    modifiedLogHeightReal σ α =
      max (NumberField.absLogHeight₁ α)
        (max (|Real.log (σ α)| / (Module.finrank ℚ K : ℝ))
          (1 / (Module.finrank ℚ K : ℝ))) := by
  rfl

/-- The absolute logarithmic Weil height is bounded above by the modified logarithmic height. -/
theorem absLogHeight₁_le_modifiedLogHeight (σ : K →+* ℂ) (α : K) :
    NumberField.absLogHeight₁ α ≤ modifiedLogHeight σ α := by
  rw [modifiedLogHeight_def]
  exact le_max_left _ _

/-- The normalized norm of the complex logarithm is bounded above by `modifiedLogHeight`. -/
theorem norm_log_div_finrank_le_modifiedLogHeight (σ : K →+* ℂ) (α : K) :
    ‖Complex.log (σ α)‖ / (Module.finrank ℚ K : ℝ) ≤ modifiedLogHeight σ α := by
  rw [modifiedLogHeight_def]
  exact le_trans (le_max_left _ _) (le_max_right _ _)

/-- The degree floor `1 / [K : ℚ]` is bounded above by `modifiedLogHeight`. -/
theorem one_div_finrank_le_modifiedLogHeight (σ : K →+* ℂ) (α : K) :
    1 / (Module.finrank ℚ K : ℝ) ≤ modifiedLogHeight σ α := by
  rw [modifiedLogHeight_def]
  exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- The modified logarithmic height is strictly positive. -/
theorem modifiedLogHeight_pos (σ : K →+* ℂ) (α : K) :
    0 < modifiedLogHeight σ α := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_pos_real K
  exact lt_of_lt_of_le (one_div_pos.mpr hd) (one_div_finrank_le_modifiedLogHeight σ α)

/-- The modified logarithmic height is nonnegative. -/
theorem modifiedLogHeight_nonneg (σ : K →+* ℂ) (α : K) :
    0 ≤ modifiedLogHeight σ α :=
  (modifiedLogHeight_pos σ α).le

/-- The modified logarithmic height of `1` equals `1 / [K : ℚ]`. -/
@[simp]
theorem modifiedLogHeight_one (σ : K →+* ℂ) :
    modifiedLogHeight σ 1 = 1 / (Module.finrank ℚ K : ℝ) := by
  have hd : (0 : ℝ) ≤ 1 / (Module.finrank ℚ K : ℝ) :=
    div_nonneg zero_le_one (finrank_pos_real K).le
  rw [modifiedLogHeight_def, NumberField.absLogHeight₁_one, map_one, Complex.log_one, norm_zero,
    zero_div, max_eq_right hd, max_eq_right hd]

/-- The modified logarithmic height of `0` equals `1 / [K : ℚ]`. -/
@[simp]
theorem modifiedLogHeight_zero (σ : K →+* ℂ) :
    modifiedLogHeight σ 0 = 1 / (Module.finrank ℚ K : ℝ) := by
  have hd : (0 : ℝ) ≤ 1 / (Module.finrank ℚ K : ℝ) :=
    div_nonneg zero_le_one (finrank_pos_real K).le
  rw [modifiedLogHeight_def, NumberField.absLogHeight₁_zero, map_zero, Complex.log_zero, norm_zero,
    zero_div, max_eq_right hd, max_eq_right hd]

/-- Multiplying `modifiedLogHeight` by `[K : ℚ]` yields at least `1`. -/
theorem one_le_finrank_mul_modifiedLogHeight (σ : K →+* ℂ) (α : K) :
    1 ≤ (Module.finrank ℚ K : ℝ) * modifiedLogHeight σ α := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_pos_real K
  calc
    (1 : ℝ) = (Module.finrank ℚ K : ℝ) * (1 / (Module.finrank ℚ K : ℝ)) := by
      field_simp [hd.ne']
    _ ≤ (Module.finrank ℚ K : ℝ) * modifiedLogHeight σ α :=
      mul_le_mul_of_nonneg_left (one_div_finrank_le_modifiedLogHeight σ α) hd.le

/-- The absolute logarithmic Weil height is bounded above by `modifiedLogHeightReal`. -/
theorem absLogHeight₁_le_modifiedLogHeightReal (σ : K →+* ℝ) (α : K) :
    NumberField.absLogHeight₁ α ≤ modifiedLogHeightReal σ α := by
  rw [modifiedLogHeightReal_def]
  exact le_max_left _ _

/-- The normalized absolute real logarithm is bounded above by `modifiedLogHeightReal`. -/
theorem abs_log_div_finrank_le_modifiedLogHeightReal (σ : K →+* ℝ) (α : K) :
    |Real.log (σ α)| / (Module.finrank ℚ K : ℝ) ≤ modifiedLogHeightReal σ α := by
  rw [modifiedLogHeightReal_def]
  exact le_trans (le_max_left _ _) (le_max_right _ _)

/-- The degree floor `1 / [K : ℚ]` is bounded above by `modifiedLogHeightReal`. -/
theorem one_div_finrank_le_modifiedLogHeightReal (σ : K →+* ℝ) (α : K) :
    1 / (Module.finrank ℚ K : ℝ) ≤ modifiedLogHeightReal σ α := by
  rw [modifiedLogHeightReal_def]
  exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- The real modified logarithmic height is strictly positive. -/
theorem modifiedLogHeightReal_pos (σ : K →+* ℝ) (α : K) :
    0 < modifiedLogHeightReal σ α := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_pos_real K
  exact lt_of_lt_of_le (one_div_pos.mpr hd) (one_div_finrank_le_modifiedLogHeightReal σ α)

/-- The real modified logarithmic height is nonnegative. -/
theorem modifiedLogHeightReal_nonneg (σ : K →+* ℝ) (α : K) :
    0 ≤ modifiedLogHeightReal σ α :=
  (modifiedLogHeightReal_pos σ α).le

/-- The real modified logarithmic height of `1` equals `1 / [K : ℚ]`. -/
@[simp]
theorem modifiedLogHeightReal_one (σ : K →+* ℝ) :
    modifiedLogHeightReal σ 1 = 1 / (Module.finrank ℚ K : ℝ) := by
  have hd : (0 : ℝ) ≤ 1 / (Module.finrank ℚ K : ℝ) :=
    div_nonneg zero_le_one (finrank_pos_real K).le
  rw [modifiedLogHeightReal_def, NumberField.absLogHeight₁_one, map_one, Real.log_one, abs_zero,
    zero_div, max_eq_right hd, max_eq_right hd]

/-- The real modified logarithmic height of `0` equals `1 / [K : ℚ]`. -/
@[simp]
theorem modifiedLogHeightReal_zero (σ : K →+* ℝ) :
    modifiedLogHeightReal σ 0 = 1 / (Module.finrank ℚ K : ℝ) := by
  have hd : (0 : ℝ) ≤ 1 / (Module.finrank ℚ K : ℝ) :=
    div_nonneg zero_le_one (finrank_pos_real K).le
  rw [modifiedLogHeightReal_def, NumberField.absLogHeight₁_zero, map_zero, Real.log_zero, abs_zero,
    zero_div, max_eq_right hd, max_eq_right hd]

/-- Inversion invariance of `modifiedLogHeightReal` for positive real images. -/
theorem modifiedLogHeightReal_inv (σ : K →+* ℝ) {α : K} (hα : 0 < σ α) :
    modifiedLogHeightReal σ α⁻¹ = modifiedLogHeightReal σ α := by
  rw [modifiedLogHeightReal_def, modifiedLogHeightReal_def, NumberField.absLogHeight₁_inv,
    map_inv₀, inv_eq_one_div, Real.log_div one_ne_zero hα.ne', Real.log_one, zero_sub, abs_neg]

/-- For elements with positive real image, `modifiedLogHeightReal` agrees with `modifiedLogHeight`
at the induced complex embedding `Complex.ofRealHom.comp σ`. -/
theorem modifiedLogHeightReal_eq_modifiedLogHeight (σ : K →+* ℝ) {α : K} (hα : 0 < σ α) :
    modifiedLogHeightReal σ α = modifiedLogHeight (Complex.ofRealHom.comp σ) α := by
  rw [modifiedLogHeightReal_def, modifiedLogHeight_def]
  have hlog : Complex.log ((Complex.ofRealHom.comp σ) α) = (Real.log (σ α) : ℂ) := by
    simp only [RingHom.coe_comp, Function.comp_apply, Complex.ofRealHom_eq_coe]
    exact (Complex.ofReal_log hα.le).symm
  rw [hlog, Complex.norm_real, Real.norm_eq_abs]

/-- Multiplying `modifiedLogHeightReal` by `[K : ℚ]` yields at least `1`. -/
theorem one_le_finrank_mul_modifiedLogHeightReal (σ : K →+* ℝ) (α : K) :
    1 ≤ (Module.finrank ℚ K : ℝ) * modifiedLogHeightReal σ α := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_pos_real K
  calc
    (1 : ℝ) = (Module.finrank ℚ K : ℝ) * (1 / (Module.finrank ℚ K : ℝ)) := by
      field_simp [hd.ne']
    _ ≤ (Module.finrank ℚ K : ℝ) * modifiedLogHeightReal σ α :=
      mul_le_mul_of_nonneg_left (one_div_finrank_le_modifiedLogHeightReal σ α) hd.le

/-- For a positive rational number `q`, its real modified logarithmic height over `ℚ` equals
`max (Real.log (max q.num.natAbs q.den : ℕ)) 1`. -/
theorem modifiedLogHeightReal_ratCast_pos {q : ℚ} (hq : 0 < q) :
    modifiedLogHeightReal (Rat.castHom ℝ) q =
      max (Real.log (max q.num.natAbs q.den : ℕ)) 1 := by
  rw [modifiedLogHeightReal_def]
  have hfin : (Module.finrank ℚ ℚ : ℝ) = 1 := by simp
  have habs : NumberField.absLogHeight₁ q = Real.log (max q.num.natAbs q.den : ℕ) := by
    rw [NumberField.absLogHeight₁_eq_div, hfin, div_one, Rat.logHeight₁_eq_log_max]
  rw [hfin, div_one, div_one, habs]
  have hM_pos : (0 : ℝ) < (max q.num.natAbs q.den : ℕ) := by
    exact_mod_cast lt_of_lt_of_le q.pos (le_max_right q.num.natAbs q.den)
  have hnum_pos : (0 : ℤ) < q.num := Rat.num_pos.mpr hq
  have hnum_eq : (q.num : ℝ) = (q.num.natAbs : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
  have hnum_ge_one : (1 : ℝ) ≤ (q.num.natAbs : ℝ) := by
    have : 1 ≤ q.num.natAbs := by omega
    exact_mod_cast this
  have hden_ge_one : (1 : ℝ) ≤ (q.den : ℝ) := by
    exact_mod_cast q.pos
  have hnum_le : (q.num.natAbs : ℝ) ≤ (max q.num.natAbs q.den : ℕ) := by
    exact_mod_cast le_max_left q.num.natAbs q.den
  have hden_le : (q.den : ℝ) ≤ (max q.num.natAbs q.den : ℕ) := by
    exact_mod_cast le_max_right q.num.natAbs q.den
  have hq_eq : ((Rat.castHom ℝ) q) = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    simp only [Rat.coe_castHom, Rat.cast_def, hnum_eq]
  have hq_le : (q.num.natAbs : ℝ) / (q.den : ℝ) ≤ (max q.num.natAbs q.den : ℕ) := by
    calc
      (q.num.natAbs : ℝ) / (q.den : ℝ) ≤ (q.num.natAbs : ℝ) / 1 := by
        exact div_le_div_of_nonneg_left (by positivity) zero_lt_one hden_ge_one
      _ = (q.num.natAbs : ℝ) := div_one _
      _ ≤ (max q.num.natAbs q.den : ℕ) := hnum_le
  have hq_ge : ((max q.num.natAbs q.den : ℕ) : ℝ)⁻¹ ≤ (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    rw [inv_eq_one_div]
    calc
      1 / ((max q.num.natAbs q.den : ℕ) : ℝ) ≤ 1 / (q.den : ℝ) := by
        exact one_div_le_one_div_of_le (by positivity) hden_le
      _ ≤ (q.num.natAbs : ℝ) / (q.den : ℝ) := by
        exact div_le_div_of_nonneg_right hnum_ge_one (by positivity)
  have hlog_abs : |Real.log ((Rat.castHom ℝ) q)| ≤ Real.log (max q.num.natAbs q.den : ℕ) := by
    rw [hq_eq, abs_le]
    have hq_pos : (0 : ℝ) < (q.num.natAbs : ℝ) / (q.den : ℝ) := by positivity
    constructor
    · rw [← Real.log_inv]
      exact Real.log_le_log (inv_pos.mpr hM_pos) hq_ge
    · exact Real.log_le_log hq_pos hq_le
  exact le_antisymm
    (max_le (le_max_left _ _) (max_le (le_trans hlog_abs (le_max_left _ _)) (le_max_right _ _)))
    (max_le (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

end ModifiedLogHeight

section HeightArithmetic

variable {K : Type*} [Field K] [NumberField K]

/-- Integer-power homogeneity of the absolute logarithmic Weil height. -/
theorem absLogHeight₁_zpow (x : K) (n : ℤ) :
    NumberField.absLogHeight₁ (x ^ n) = (n.natAbs : ℝ) * NumberField.absLogHeight₁ x := by
  rw [NumberField.absLogHeight₁_eq_div, NumberField.absLogHeight₁_eq_div, Height.logHeight₁_zpow,
    mul_div_assoc]

/-- Subadditivity of the absolute logarithmic Weil height under multiplication. -/
theorem absLogHeight₁_mul_le (x y : K) :
    NumberField.absLogHeight₁ (x * y) ≤
      NumberField.absLogHeight₁ x + NumberField.absLogHeight₁ y := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_pos_real K
  rw [NumberField.absLogHeight₁_eq_div, NumberField.absLogHeight₁_eq_div,
    NumberField.absLogHeight₁_eq_div, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) hd.le

/-- Subadditivity of the absolute logarithmic Weil height over finite products. -/
theorem absLogHeight₁_prod_le {ι : Type*} (s : Finset ι) (x : ι → K) :
    NumberField.absLogHeight₁ (∏ i ∈ s, x i) ≤
      ∑ i ∈ s, NumberField.absLogHeight₁ (x i) := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_pos_real K
  simp_rw [NumberField.absLogHeight₁_eq_div]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_prod_le s x) hd.le

/-- Upper bound for the absolute logarithmic Weil height of a sum of two elements. -/
theorem absLogHeight₁_add_le (x y : K) :
    NumberField.absLogHeight₁ (x + y) ≤
      Real.log 2 + NumberField.absLogHeight₁ x + NumberField.absLogHeight₁ y := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_pos_real K
  rw [NumberField.absLogHeight₁_eq_div, NumberField.absLogHeight₁_eq_div,
    NumberField.absLogHeight₁_eq_div]
  have h := Height.logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  have hdiv := div_le_div_of_nonneg_right h hd.le
  calc
    Height.logHeight₁ (x + y) / (Module.finrank ℚ K : ℝ) ≤
        ((Module.finrank ℚ K : ℝ) * Real.log 2 + Height.logHeight₁ x + Height.logHeight₁ y) /
          (Module.finrank ℚ K : ℝ) := hdiv
    _ = Real.log 2 + Height.logHeight₁ x / (Module.finrank ℚ K : ℝ) +
          Height.logHeight₁ y / (Module.finrank ℚ K : ℝ) := by
      field_simp [hd.ne']

/-- Upper bound for the absolute logarithmic Weil height of a difference of two elements. -/
theorem absLogHeight₁_sub_le (x y : K) :
    NumberField.absLogHeight₁ (x - y) ≤
      Real.log 2 + NumberField.absLogHeight₁ x + NumberField.absLogHeight₁ y := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_pos_real K
  rw [NumberField.absLogHeight₁_eq_div, NumberField.absLogHeight₁_eq_div,
    NumberField.absLogHeight₁_eq_div]
  have h := Height.logHeight₁_sub_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  have hdiv := div_le_div_of_nonneg_right h hd.le
  calc
    Height.logHeight₁ (x - y) / (Module.finrank ℚ K : ℝ) ≤
        ((Module.finrank ℚ K : ℝ) * Real.log 2 + Height.logHeight₁ x + Height.logHeight₁ y) /
          (Module.finrank ℚ K : ℝ) := hdiv
    _ = Real.log 2 + Height.logHeight₁ x / (Module.finrank ℚ K : ℝ) +
          Height.logHeight₁ y / (Module.finrank ℚ K : ℝ) := by
      field_simp [hd.ne']

/-- Upper bound for the absolute logarithmic Weil height of a finite sum. -/
theorem absLogHeight₁_sum_le {ι : Type*} (s : Finset ι) (x : ι → K) :
    NumberField.absLogHeight₁ (∑ i ∈ s, x i) ≤
      Real.log (s.card : ℝ) + ∑ i ∈ s, NumberField.absLogHeight₁ (x i) := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_pos_real K
  simp_rw [NumberField.absLogHeight₁_eq_div]
  rw [← Finset.sum_div]
  have h := Height.logHeight₁_sum_le s x
  rw [NumberField.totalWeight_eq_finrank] at h
  have hdiv := div_le_div_of_nonneg_right h hd.le
  calc
    Height.logHeight₁ (∑ i ∈ s, x i) / (Module.finrank ℚ K : ℝ) ≤
        ((Module.finrank ℚ K : ℝ) * Real.log (s.card : ℝ) + ∑ i ∈ s, Height.logHeight₁ (x i)) /
          (Module.finrank ℚ K : ℝ) := hdiv
    _ = Real.log (s.card : ℝ) + (∑ i ∈ s, Height.logHeight₁ (x i)) /
          (Module.finrank ℚ K : ℝ) := by
      field_simp [hd.ne']

/-- Negation invariance of the absolute logarithmic Weil height. -/
theorem absLogHeight₁_neg (x : K) :
    NumberField.absLogHeight₁ (-x) = NumberField.absLogHeight₁ x := by
  rw [NumberField.absLogHeight₁_eq_div, NumberField.absLogHeight₁_eq_div, Height.logHeight₁_neg]

end HeightArithmetic

section LiouvilleInequalities

variable {K : Type*} [Field K] [NumberField K]

/-- Product-formula Liouville lower bound in terms of the unnormalized logarithmic height
`Height.logHeight₁`. -/
theorem exp_neg_logHeight₁_le_norm (σ : K →+* ℂ) {α : K} (hα : α ≠ 0) :
    Real.exp (-Height.logHeight₁ α) ≤ ‖σ α‖ := by
  have hv := NumberField.InfinitePlace.inv_mulHeight₁_le_min_one_apply
    (NumberField.InfinitePlace.mk σ) hα
  have hnorm : (NumberField.InfinitePlace.mk σ) α = ‖σ α‖ := rfl
  rw [hnorm] at hv
  have hexp : Real.exp (-Height.logHeight₁ α) = (Height.mulHeight₁ α)⁻¹ := by
    rw [Real.exp_neg, Height.logHeight₁_eq_log_mulHeight₁,
      Real.exp_log (Height.mulHeight₁_pos α)]
  rw [hexp]
  exact le_trans hv (min_le_right 1 ‖σ α‖)

/-- Product-formula Liouville lower bound in terms of the absolute logarithmic Weil height
`NumberField.absLogHeight₁`. -/
theorem exp_neg_finrank_mul_absLogHeight₁_le_norm (σ : K →+* ℂ) {α : K} (hα : α ≠ 0) :
    Real.exp (-(Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ α) ≤ ‖σ α‖ := by
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := (finrank_pos_real K).ne'
  have hlog : -(Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ α = -Height.logHeight₁ α := by
    rw [NumberField.absLogHeight₁_eq_div]
    field_simp [hd]
  rw [hlog]
  exact exp_neg_logHeight₁_le_norm σ hα

/-- Logarithmic form of the product-formula Liouville lower bound for nonzero elements. -/
theorem neg_finrank_mul_absLogHeight₁_le_log_norm (σ : K →+* ℂ) {α : K} (hα : α ≠ 0) :
    -(Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ α ≤ Real.log ‖σ α‖ := by
  have h := Real.log_le_log (Real.exp_pos _) (exp_neg_finrank_mul_absLogHeight₁_le_norm σ hα)
  rwa [Real.log_exp] at h

/-- Real-embedding specialization of the product-formula Liouville lower bound. -/
theorem exp_neg_finrank_mul_absLogHeight₁_le_abs (σ : K →+* ℝ) {α : K} (hα : α ≠ 0) :
    Real.exp (-(Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ α) ≤ |σ α| := by
  have h := exp_neg_finrank_mul_absLogHeight₁_le_norm (Complex.ofRealHom.comp σ) hα
  simpa only [RingHom.coe_comp, Function.comp_apply, Complex.ofRealHom_eq_coe, Complex.norm_real,
    Real.norm_eq_abs] using h

/-- Liouville lower bound for the distance between two distinct algebraic numbers in `K`. -/
theorem liouville_sub_norm_ge (σ : K →+* ℂ) {α β : K} (h : α ≠ β) :
    Real.exp (-(Module.finrank ℚ K : ℝ) *
      (Real.log 2 + NumberField.absLogHeight₁ α + NumberField.absLogHeight₁ β)) ≤
      ‖σ α - σ β‖ := by
  have hne : α - β ≠ 0 := sub_ne_zero.mpr h
  have hsub := absLogHeight₁_sub_le α β
  have hexp :
      Real.exp (-(Module.finrank ℚ K : ℝ) *
        (Real.log 2 + NumberField.absLogHeight₁ α + NumberField.absLogHeight₁ β)) ≤
        Real.exp (-(Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ (α - β)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [(finrank_pos_real K).le]
  calc
    Real.exp (-(Module.finrank ℚ K : ℝ) *
      (Real.log 2 + NumberField.absLogHeight₁ α + NumberField.absLogHeight₁ β)) ≤
        Real.exp (-(Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ (α - β)) := hexp
    _ ≤ ‖σ (α - β)‖ := exp_neg_finrank_mul_absLogHeight₁_le_norm σ hne
    _ = ‖σ α - σ β‖ := by rw [map_sub]

/-- Liouville lower bound for a nontrivial multiplicative combination `∏ σ (α i) ^ b i - 1`. -/
theorem liouville_prod_zpow_sub_one_ge {n : ℕ} (σ : K →+* ℂ) (α : Fin n → K) (b : Fin n → ℤ)
    (hα : ∀ i, α i ≠ 0) (hne : ∏ i, α i ^ b i ≠ 1) :
    Real.exp (-(Module.finrank ℚ K : ℝ) *
      (Real.log 2 + ∑ i, ((b i).natAbs : ℝ) * NumberField.absLogHeight₁ (α i))) ≤
      ‖(∏ i, σ (α i) ^ b i) - 1‖ := by
  have hprod :
      NumberField.absLogHeight₁ (∏ i, α i ^ b i) ≤
        ∑ i, ((b i).natAbs : ℝ) * NumberField.absLogHeight₁ (α i) := by
    calc
      NumberField.absLogHeight₁ (∏ i, α i ^ b i) ≤
          ∑ i, NumberField.absLogHeight₁ (α i ^ b i) :=
        absLogHeight₁_prod_le Finset.univ (fun i ↦ α i ^ b i)
      _ = ∑ i, ((b i).natAbs : ℝ) * NumberField.absLogHeight₁ (α i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact absLogHeight₁_zpow (α i) (b i)
  have h1 := liouville_sub_norm_ge σ hne
  rw [NumberField.absLogHeight₁_one, add_zero, map_prod, map_one] at h1
  have hmap : (∏ i, σ (α i ^ b i)) = ∏ i, σ (α i) ^ b i := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hu := congrArg Units.val
      (map_zpow (Units.map σ.toMonoidHom) (Units.mk0 (α i) (hα i)) (b i))
    simp only [Units.coe_map, Units.val_zpow_eq_zpow_val, Units.val_mk0] at hu
    exact hu
  rw [hmap] at h1
  refine le_trans ?_ h1
  apply Real.exp_le_exp.mpr
  nlinarith [(finrank_pos_real K).le]

/-- Product-formula Liouville lower bound for the determinant of a nonsingular matrix over `K`,
expressed via the affine logarithmic heights of its rows. -/
theorem liouville_det_norm_ge {N : ℕ} (σ : K →+* ℂ) (A : Matrix (Fin N) (Fin N) K)
    (hdet : A.det ≠ 0) :
    Real.exp (-(Module.finrank ℚ K : ℝ) * Real.log (N.factorial : ℝ) -
      ∑ i : Fin N, Height.logHeightAff (fun j : Fin N ↦ A i j)) ≤
      ‖(A.map σ).det‖ := by
  have hle := Matrix.logHeight₁_det_le A.transpose
  rw [Matrix.det_transpose, NumberField.totalWeight_eq_finrank, Nat.card_eq_fintype_card,
    Fintype.card_fin] at hle
  have hmap : (A.map σ).det = σ A.det := (RingHom.map_det σ A).symm
  rw [hmap]
  refine le_trans ?_ (exp_neg_logHeight₁_le_norm σ hdet)
  apply Real.exp_le_exp.mpr
  have hrows :
      (∑ i : Fin N, Height.logHeightAff (fun j : Fin N ↦ A.transpose j i)) =
        ∑ i : Fin N, Height.logHeightAff (fun j : Fin N ↦ A i j) := by
    rfl
  rw [hrows] at hle
  linarith

/-- Determinant Liouville lower bound from explicit upper bounds on each row's affine logarithmic
height. -/
theorem liouville_det_norm_ge_of_row_logHeightAff_le {N : ℕ} (σ : K →+* ℂ)
    (A : Matrix (Fin N) (Fin N) K) (hdet : A.det ≠ 0) (B : Fin N → ℝ)
    (hB : ∀ i, Height.logHeightAff (fun j : Fin N ↦ A i j) ≤ B i) :
    Real.exp (-(Module.finrank ℚ K : ℝ) * Real.log (N.factorial : ℝ) - ∑ i : Fin N, B i) ≤
      ‖(A.map σ).det‖ := by
  refine le_trans ?_ (liouville_det_norm_ge σ A hdet)
  apply Real.exp_le_exp.mpr
  have hsum :
      ∑ i : Fin N, Height.logHeightAff (fun j : Fin N ↦ A i j) ≤ ∑ i : Fin N, B i :=
    Finset.sum_le_sum fun i _ ↦ hB i
  linarith

omit [NumberField K] in
private lemma infinitePlace_intCast (v : NumberField.InfinitePlace K) (n : ℤ) :
    v (n : K) = |(n : ℝ)| := by
  rw [← NumberField.InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]

private lemma mulHeightAff_intCast_mul_pow_mul_pow_le {ι : Type*} [Finite ι]
    (c : ι → ℤ) (α₁ α₂ : K) (r s : ι → ℕ) {C : ℝ} (hC : 1 ≤ C) (hc : ∀ j, |(c j : ℝ)| ≤ C)
    {R S : ℕ} (hr : ∀ j, r j ≤ R) (hs : ∀ j, s j ≤ S) :
    Height.mulHeightAff (fun j ↦ (c j : K) * α₁ ^ r j * α₂ ^ s j) ≤
      C ^ Module.finrank ℚ K * Height.mulHeight₁ α₁ ^ R * Height.mulHeight₁ α₂ ^ S := by
  classical
  set x : ι → K := fun j ↦ (c j : K) * α₁ ^ r j * α₂ ^ s j
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  have harch_bound : ∀ v : NumberField.InfinitePlace K,
      max (⨆ j, v (x j)) 1 ≤ C * max (v α₁) 1 ^ R * max (v α₂) 1 ^ S := by
    intro v
    have h1 : 1 ≤ max (v α₁) 1 := le_max_right _ _
    have h2 : 1 ≤ max (v α₂) 1 := le_max_right _ _
    have hrhs_ge : 1 ≤ C * max (v α₁) 1 ^ R * max (v α₂) 1 ^ S :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ h1)) (one_le_pow₀ h2)
    refine max_le ?_ hrhs_ge
    refine Real.iSup_le (fun j ↦ ?_) (le_trans zero_le_one hrhs_ge)
    change v ((c j : K) * α₁ ^ r j * α₂ ^ s j) ≤ C * max (v α₁) 1 ^ R * max (v α₂) 1 ^ S
    rw [map_mul, map_mul, map_pow, map_pow, infinitePlace_intCast]
    have hp1 : v α₁ ^ r j ≤ max (v α₁) 1 ^ R :=
      le_trans (pow_le_pow_left₀ (apply_nonneg v α₁) (le_max_left _ _) (r j))
        (pow_le_pow_right₀ h1 (hr j))
    have hp2 : v α₂ ^ s j ≤ max (v α₂) 1 ^ S :=
      le_trans (pow_le_pow_left₀ (apply_nonneg v α₂) (le_max_left _ _) (s j))
        (pow_le_pow_right₀ h2 (hs j))
    exact mul_le_mul (mul_le_mul (hc j) hp1 (pow_nonneg (apply_nonneg v α₁) _) hC0) hp2
      (pow_nonneg (apply_nonneg v α₂) _) (mul_nonneg hC0 (pow_nonneg (le_trans zero_le_one h1) _))
  have harch_prod :
      (∏ v : NumberField.InfinitePlace K, max (⨆ j, v (x j)) 1 ^ v.mult) ≤
        C ^ Module.finrank ℚ K *
          (∏ v : NumberField.InfinitePlace K, max (v α₁) 1 ^ v.mult) ^ R *
          (∏ v : NumberField.InfinitePlace K, max (v α₂) 1 ^ v.mult) ^ S := by
    calc
      (∏ v : NumberField.InfinitePlace K, max (⨆ j, v (x j)) 1 ^ v.mult) ≤
          ∏ v : NumberField.InfinitePlace K,
            (C * max (v α₁) 1 ^ R * max (v α₂) 1 ^ S) ^ v.mult := by
        refine Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ ?_
        exact pow_le_pow_left₀ (by positivity) (harch_bound v) v.mult
      _ = (∏ v : NumberField.InfinitePlace K, C ^ v.mult) *
            (∏ v : NumberField.InfinitePlace K, (max (v α₁) 1 ^ v.mult) ^ R) *
            (∏ v : NumberField.InfinitePlace K, (max (v α₂) 1 ^ v.mult) ^ S) := by
        simp_rw [mul_pow, Finset.prod_mul_distrib, pow_right_comm]
      _ = C ^ Module.finrank ℚ K *
            (∏ v : NumberField.InfinitePlace K, max (v α₁) 1 ^ v.mult) ^ R *
            (∏ v : NumberField.InfinitePlace K, max (v α₂) 1 ^ v.mult) ^ S := by
        rw [Finset.prod_pow_eq_pow_sum, ← NumberField.totalWeight_eq_sum_mult,
          NumberField.totalWeight_eq_finrank, Finset.prod_pow, Finset.prod_pow]
  have hnonarch_bound : ∀ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K),
      max (⨆ j, v.val (x j)) 1 ≤ max (v.val α₁) 1 ^ R * max (v.val α₂) 1 ^ S := by
    intro v
    have hna := Height.AdmissibleAbsValues.isNonarchimedean (K := K) v.val v.property
    have h1 : 1 ≤ max (v.val α₁) 1 := le_max_right _ _
    have h2 : 1 ≤ max (v.val α₂) 1 := le_max_right _ _
    have hrhs_ge : 1 ≤ max (v.val α₁) 1 ^ R * max (v.val α₂) 1 ^ S :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h2)
    refine max_le ?_ hrhs_ge
    refine Real.iSup_le (fun j ↦ ?_) (le_trans zero_le_one hrhs_ge)
    change v.val ((c j : K) * α₁ ^ r j * α₂ ^ s j) ≤ max (v.val α₁) 1 ^ R * max (v.val α₂) 1 ^ S
    rw [map_mul, map_mul, map_pow, map_pow]
    have hcj : v.val (c j : K) ≤ 1 :=
      hna.apply_intCast_le_one (by simp) v.val.map_one (fun a ↦ v.val.map_neg a)
    have hp1 : v.val α₁ ^ r j ≤ max (v.val α₁) 1 ^ R :=
      le_trans (pow_le_pow_left₀ (v.val.nonneg α₁) (le_max_left _ _) (r j))
        (pow_le_pow_right₀ h1 (hr j))
    have hp2 : v.val α₂ ^ s j ≤ max (v.val α₂) 1 ^ S :=
      le_trans (pow_le_pow_left₀ (v.val.nonneg α₂) (le_max_left _ _) (s j))
        (pow_le_pow_right₀ h2 (hs j))
    have hstep1 : v.val (c j : K) * v.val α₁ ^ r j ≤ max (v.val α₁) 1 ^ R := by
      calc
        v.val (c j : K) * v.val α₁ ^ r j ≤ 1 * max (v.val α₁) 1 ^ R :=
          mul_le_mul hcj hp1 (pow_nonneg (v.val.nonneg α₁) _) zero_le_one
        _ = max (v.val α₁) 1 ^ R := one_mul _
    exact mul_le_mul hstep1 hp2 (pow_nonneg (v.val.nonneg α₂) _)
      (pow_nonneg (le_trans zero_le_one h1) _)
  have hsupp_x :
      (fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) ↦
        max (⨆ j, v.val (x j)) 1).HasFiniteMulSupport :=
    Height.hasFiniteMulSupport_max_iSup_nonarchAbsVal x
  have hsupp_α₁ :
      (fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) ↦
        max (v.val α₁) 1).HasFiniteMulSupport := by
    simpa [ciSup_unique] using
      Height.hasFiniteMulSupport_max_iSup_nonarchAbsVal (fun _ : Unit ↦ α₁)
  have hsupp_α₂ :
      (fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) ↦
        max (v.val α₂) 1).HasFiniteMulSupport := by
    simpa [ciSup_unique] using
      Height.hasFiniteMulSupport_max_iSup_nonarchAbsVal (fun _ : Unit ↦ α₂)
  have hsupp_g₁ :
      (fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) ↦
        max (v.val α₁) 1 ^ R).HasFiniteMulSupport := by
    refine hsupp_α₁.subset fun v hv ↦ ?_
    simp only [Function.mem_mulSupport] at hv ⊢
    intro h1
    exact hv (by simp [h1])
  have hsupp_g₂ :
      (fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) ↦
        max (v.val α₂) 1 ^ S).HasFiniteMulSupport := by
    refine hsupp_α₂.subset fun v hv ↦ ?_
    simp only [Function.mem_mulSupport] at hv ⊢
    intro h1
    exact hv (by simp [h1])
  have hsupp_rhs :
      (fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) ↦
        max (v.val α₁) 1 ^ R * max (v.val α₂) 1 ^ S).HasFiniteMulSupport :=
    (hsupp_g₁.union hsupp_g₂).subset (Function.mulSupport_mul _ _)
  have hnonarch_prod :
      (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), max (⨆ j, v.val (x j)) 1) ≤
        (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), max (v.val α₁) 1) ^ R *
          (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), max (v.val α₂) 1) ^ S := by
    let F : Finset (Height.AdmissibleAbsValues.nonarchAbsVal (K := K)) :=
      hsupp_x.toFinset ∪ hsupp_rhs.toFinset
    have hL :
        (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), max (⨆ j, v.val (x j)) 1) =
          ∏ v ∈ F, max (⨆ j, v.val (x j)) 1 := by
      refine finprod_eq_prod_of_mulSupport_subset _ ?_
      intro v hv
      exact Finset.mem_union_left _ (hsupp_x.mem_toFinset.mpr hv)
    have hR :
        (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K),
          max (v.val α₁) 1 ^ R * max (v.val α₂) 1 ^ S) =
          ∏ v ∈ F, (max (v.val α₁) 1 ^ R * max (v.val α₂) 1 ^ S) := by
      refine finprod_eq_prod_of_mulSupport_subset _ ?_
      intro v hv
      exact Finset.mem_union_right _ (hsupp_rhs.mem_toFinset.mpr hv)
    have hle_finprod :
        (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), max (⨆ j, v.val (x j)) 1) ≤
          ∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K),
            (max (v.val α₁) 1 ^ R * max (v.val α₂) 1 ^ S) := by
      rw [hL, hR]
      refine Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ hnonarch_bound v
    have hdist :
        (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K),
          (max (v.val α₁) 1 ^ R * max (v.val α₂) 1 ^ S)) =
          (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), max (v.val α₁) 1) ^ R *
            (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), max (v.val α₂) 1) ^ S := by
      rw [finprod_mul_distrib hsupp_g₁ hsupp_g₂, finprod_pow hsupp_α₁, finprod_pow hsupp_α₂]
    rwa [hdist] at hle_finprod
  rw [Height.mulHeightAff_eq, NumberField.prod_archAbsVal_eq,
    Height.mulHeight₁_eq α₁, Height.mulHeight₁_eq α₂,
    NumberField.prod_archAbsVal_eq, NumberField.prod_archAbsVal_eq]
  have hna_nonneg :
      0 ≤ ∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), max (⨆ j, v.val (x j)) 1 := by
    rw [finprod_eq_prod_of_mulSupport_subset _ (fun v hv ↦ hsupp_x.mem_toFinset.mpr hv)]
    exact Finset.prod_nonneg fun v _ ↦ by positivity
  have harch_rhs_nonneg :
      0 ≤ C ^ Module.finrank ℚ K *
        (∏ v : NumberField.InfinitePlace K, max (v α₁) 1 ^ v.mult) ^ R *
        (∏ v : NumberField.InfinitePlace K, max (v α₂) 1 ^ v.mult) ^ S :=
    mul_nonneg (mul_nonneg (by positivity)
        (pow_nonneg (Finset.prod_nonneg fun v _ ↦ by positivity) _))
      (pow_nonneg (Finset.prod_nonneg fun v _ ↦ by positivity) _)
  calc
    (∏ v : NumberField.InfinitePlace K, max (⨆ j, v (x j)) 1 ^ v.mult) *
        (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), max (⨆ j, v.val (x j)) 1) ≤
      (C ^ Module.finrank ℚ K *
        (∏ v : NumberField.InfinitePlace K, max (v α₁) 1 ^ v.mult) ^ R *
        (∏ v : NumberField.InfinitePlace K, max (v α₂) 1 ^ v.mult) ^ S) *
      ((∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), max (v.val α₁) 1) ^ R *
        (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), max (v.val α₂) 1) ^ S) :=
      mul_le_mul harch_prod hnonarch_prod hna_nonneg harch_rhs_nonneg
    _ = C ^ Module.finrank ℚ K *
        ((∏ v : NumberField.InfinitePlace K, max (v α₁) 1 ^ v.mult) *
          ∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), max (v.val α₁) 1) ^ R *
        ((∏ v : NumberField.InfinitePlace K, max (v α₂) 1 ^ v.mult) *
          ∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), max (v.val α₂) 1) ^ S := by
      rw [mul_pow, mul_pow]
      ring

/-- Upper bound for the affine logarithmic height of a vector of integer multiples of monomials
`c j * α₁ ^ r j * α₂ ^ s j` with `|c j| ≤ C`, `r j ≤ R`, and `s j ≤ S`. -/
theorem logHeightAff_intCast_mul_pow_mul_pow_le {ι : Type*} [Finite ι]
    (c : ι → ℤ) (α₁ α₂ : K) (r s : ι → ℕ) {C : ℝ} (hC : 1 ≤ C) (hc : ∀ j, |(c j : ℝ)| ≤ C)
    {R S : ℕ} (hr : ∀ j, r j ≤ R) (hs : ∀ j, s j ≤ S) :
    Height.logHeightAff (fun j ↦ (c j : K) * α₁ ^ r j * α₂ ^ s j) ≤
      (Module.finrank ℚ K : ℝ) *
        (Real.log C + (R : ℝ) * NumberField.absLogHeight₁ α₁ +
          (S : ℝ) * NumberField.absLogHeight₁ α₂) := by
  have hmul := mulHeightAff_intCast_mul_pow_mul_pow_le c α₁ α₂ r s hC hc hr hs
  have hpos_lhs : 0 < Height.mulHeightAff (fun j ↦ (c j : K) * α₁ ^ r j * α₂ ^ s j) :=
    Height.mulHeightAff_pos _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have h1_pos : 0 < Height.mulHeight₁ α₁ := Height.mulHeight₁_pos α₁
  have h2_pos : 0 < Height.mulHeight₁ α₂ := Height.mulHeight₁_pos α₂
  rw [Height.logHeightAff_eq_log_mulHeightAff]
  have hlog := Real.log_le_log hpos_lhs hmul
  rw [Real.log_mul (mul_ne_zero (pow_ne_zero _ hC_pos.ne') (pow_ne_zero _ h1_pos.ne'))
      (pow_ne_zero _ h2_pos.ne'),
    Real.log_mul (pow_ne_zero _ hC_pos.ne') (pow_ne_zero _ h1_pos.ne'),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hα₁ : Height.logHeight₁ α₁ = (Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ α₁ := by
    have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := (finrank_pos_real K).ne'
    rw [NumberField.absLogHeight₁_eq_div]
    field_simp [hd]
  have hα₂ : Height.logHeight₁ α₂ = (Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ α₂ := by
    have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := (finrank_pos_real K).ne'
    rw [NumberField.absLogHeight₁_eq_div]
    field_simp [hd]
  rw [← Height.logHeight₁_eq_log_mulHeight₁, ← Height.logHeight₁_eq_log_mulHeight₁,
    hα₁, hα₂] at hlog
  linarith

end LiouvilleInequalities

section LinearLogForms

/-- A complex linear form in logarithms `∑ i, b i * Complex.log (σ (α i))` for a complex embedding
`σ : K →+* ℂ`, algebraic elements `α : Fin n → K`, and integer coefficients `b : Fin n → ℤ`. -/
noncomputable def logForm {K : Type*} [Field K] (σ : K →+* ℂ) {n : ℕ}
    (α : Fin n → K) (b : Fin n → ℤ) : ℂ :=
  ∑ i, (b i : ℂ) * Complex.log (σ (α i))

/-- A real linear form in logarithms `∑ i, b i * Real.log (σ (α i))` for a real embedding
`σ : K →+* ℝ`, algebraic elements `α : Fin n → K`, and integer coefficients `b : Fin n → ℤ`. -/
noncomputable def realLogForm {K : Type*} [Field K] (σ : K →+* ℝ) {n : ℕ}
    (α : Fin n → K) (b : Fin n → ℤ) : ℝ :=
  ∑ i, (b i : ℝ) * Real.log (σ (α i))

/-- Definitional unfolding lemma for `logForm`. -/
theorem logForm_def {K : Type*} [Field K] (σ : K →+* ℂ) {n : ℕ}
    (α : Fin n → K) (b : Fin n → ℤ) :
    logForm σ α b = ∑ i, (b i : ℂ) * Complex.log (σ (α i)) := by
  rfl

/-- Definitional unfolding lemma for `realLogForm`. -/
theorem realLogForm_def {K : Type*} [Field K] (σ : K →+* ℝ) {n : ℕ}
    (α : Fin n → K) (b : Fin n → ℤ) :
    realLogForm σ α b = ∑ i, (b i : ℝ) * Real.log (σ (α i)) := by
  rfl

/-- A complex linear form in logarithms with zero coefficients vanishes. -/
@[simp]
theorem logForm_zero_right {K : Type*} [Field K] (σ : K →+* ℂ) {n : ℕ} (α : Fin n → K) :
    logForm σ α 0 = 0 := by
  simp [logForm_def]

/-- A real linear form in logarithms with zero coefficients vanishes. -/
@[simp]
theorem realLogForm_zero_right {K : Type*} [Field K] (σ : K →+* ℝ) {n : ℕ} (α : Fin n → K) :
    realLogForm σ α 0 = 0 := by
  simp [realLogForm_def]

/-- A complex linear form in logarithms evaluated at the all-ones tuple vanishes. -/
@[simp]
theorem logForm_one_left {K : Type*} [Field K] (σ : K →+* ℂ) {n : ℕ} (b : Fin n → ℤ) :
    logForm σ 1 b = 0 := by
  simp [logForm_def]

/-- A real linear form in logarithms evaluated at the all-ones tuple vanishes. -/
@[simp]
theorem realLogForm_one_left {K : Type*} [Field K] (σ : K →+* ℝ) {n : ℕ} (b : Fin n → ℤ) :
    realLogForm σ 1 b = 0 := by
  simp [realLogForm_def]

/-- Negating the integer coefficients negates `logForm`. -/
@[simp]
theorem logForm_neg_right {K : Type*} [Field K] (σ : K →+* ℂ) {n : ℕ}
    (α : Fin n → K) (b : Fin n → ℤ) :
    logForm σ α (-b) = -logForm σ α b := by
  simp [logForm_def, Finset.sum_neg_distrib]

/-- Negating the integer coefficients negates `realLogForm`. -/
@[simp]
theorem realLogForm_neg_right {K : Type*} [Field K] (σ : K →+* ℝ) {n : ℕ}
    (α : Fin n → K) (b : Fin n → ℤ) :
    realLogForm σ α (-b) = -realLogForm σ α b := by
  simp [realLogForm_def, Finset.sum_neg_distrib]

/-- Additivity of `logForm` in the integer coefficient vector. -/
theorem logForm_add_right {K : Type*} [Field K] (σ : K →+* ℂ) {n : ℕ}
    (α : Fin n → K) (b₁ b₂ : Fin n → ℤ) :
    logForm σ α (b₁ + b₂) = logForm σ α b₁ + logForm σ α b₂ := by
  simp [logForm_def, add_mul, Finset.sum_add_distrib]

/-- Additivity of `realLogForm` in the integer coefficient vector. -/
theorem realLogForm_add_right {K : Type*} [Field K] (σ : K →+* ℝ) {n : ℕ}
    (α : Fin n → K) (b₁ b₂ : Fin n → ℤ) :
    realLogForm σ α (b₁ + b₂) = realLogForm σ α b₁ + realLogForm σ α b₂ := by
  simp [realLogForm_def, add_mul, Finset.sum_add_distrib]

/-- Subtractivity of `logForm` in the integer coefficient vector. -/
theorem logForm_sub_right {K : Type*} [Field K] (σ : K →+* ℂ) {n : ℕ}
    (α : Fin n → K) (b₁ b₂ : Fin n → ℤ) :
    logForm σ α (b₁ - b₂) = logForm σ α b₁ - logForm σ α b₂ := by
  simp [logForm_def, sub_mul, Finset.sum_sub_distrib]

/-- Subtractivity of `realLogForm` in the integer coefficient vector. -/
theorem realLogForm_sub_right {K : Type*} [Field K] (σ : K →+* ℝ) {n : ℕ}
    (α : Fin n → K) (b₁ b₂ : Fin n → ℤ) :
    realLogForm σ α (b₁ - b₂) = realLogForm σ α b₁ - realLogForm σ α b₂ := by
  simp [realLogForm_def, sub_mul, Finset.sum_sub_distrib]

/-- Exponential of a complex linear form in logarithms equals the corresponding product of
integer powers. -/
theorem exp_logForm {K : Type*} [Field K] (σ : K →+* ℂ) {n : ℕ}
    (α : Fin n → K) (b : Fin n → ℤ) (hα : ∀ i, α i ≠ 0) :
    Complex.exp (logForm σ α b) = ∏ i, σ (α i) ^ b i := by
  rw [logForm_def, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Complex.exp_int_mul, Complex.exp_log ((map_ne_zero σ).mpr (hα i))]

/-- Exponential of a real linear form in logarithms equals the corresponding product of
integer powers when all real images are positive. -/
theorem exp_realLogForm {K : Type*} [Field K] (σ : K →+* ℝ) {n : ℕ}
    (α : Fin n → K) (b : Fin n → ℤ) (hα : ∀ i, 0 < σ (α i)) :
    Real.exp (realLogForm σ α b) = ∏ i, σ (α i) ^ b i := by
  rw [realLogForm_def, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_comm, ← Real.rpow_def_of_pos (hα i), Real.rpow_intCast]

/-- Exact real transition inequality: if `|exp x - 1| ≤ 1 / 2`, then `|x| ≤ 2 * |exp x - 1|`. -/
theorem abs_le_two_mul_abs_exp_sub_one {x : ℝ} (hx : |Real.exp x - 1| ≤ 1 / 2) :
    |x| ≤ 2 * |Real.exp x - 1| := by
  set u : ℝ := Real.exp x - 1
  have hu_le : |u| ≤ 1 / 2 := hx
  have h1u_eq : 1 + u = Real.exp x := by ring
  have h1u_ge : (1 / 2 : ℝ) ≤ 1 + u := by
    have := (abs_le.mp hu_le).1
    linarith
  have h1u_pos : 0 < 1 + u := by linarith
  have hx_eq : x = Real.log (1 + u) := by
    rw [h1u_eq, Real.log_exp]
  rw [abs_le]
  constructor
  · have hinv : Real.log (1 + u)⁻¹ ≤ (1 + u)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
    rw [Real.log_inv, ← hx_eq] at hinv
    have hdiff : (1 + u)⁻¹ - 1 = -u / (1 + u) := by
      field_simp [h1u_pos.ne']
      ring
    rw [hdiff] at hinv
    have hbound : -u / (1 + u) ≤ 2 * |u| := by
      have h1 : -u ≤ |u| := neg_le_abs u
      calc
        -u / (1 + u) ≤ |u| / (1 + u) := div_le_div_of_nonneg_right h1 h1u_pos.le
        _ ≤ |u| / (1 / 2) := div_le_div_of_nonneg_left (abs_nonneg u) (by norm_num) h1u_ge
        _ = 2 * |u| := by ring
    linarith
  · have hup : Real.log (1 + u) ≤ (1 + u) - 1 :=
      Real.log_le_sub_one_of_pos h1u_pos
    rw [← hx_eq] at hup
    have hle : u ≤ |u| := le_abs_self u
    have hnonneg : 0 ≤ |u| := abs_nonneg u
    linarith

/-- Unconditional real transition lower bound: `min (1 / 2) (|x| / 2) ≤ |exp x - 1|`. -/
theorem min_half_div_two_le_abs_exp_sub_one (x : ℝ) :
    min (1 / 2 : ℝ) (|x| / 2) ≤ |Real.exp x - 1| := by
  by_cases h : |Real.exp x - 1| ≤ 1 / 2
  · have h1 := abs_le_two_mul_abs_exp_sub_one h
    exact le_trans (min_le_right _ _) (by linarith)
  · push Not at h
    exact le_trans (min_le_left _ _) h.le

/-- Exact real upper transition bound: for `|x| ≤ 1`, `|exp x - 1| ≤ 2 * |x|`. -/
theorem abs_exp_sub_one_le_two_mul_abs {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - 1| ≤ 2 * |x| := by
  by_cases hx0 : 0 ≤ x
  · have hx1 : x ≤ 1 := (abs_le.mp hx).2
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (show 0 ≤ 1 - x by linarith) hx0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
    have he : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hexp_ge : 1 ≤ Real.exp x := Real.one_le_exp hx0
    rw [abs_of_nonneg (sub_nonneg.mpr hexp_ge), abs_of_nonneg hx0]
    nlinarith
  · push Not at hx0
    have hexp_le : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx0.le
    have hadd : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
    rw [abs_of_nonpos (sub_nonpos.mpr hexp_le), abs_of_neg hx0]
    linarith

/-- Real linear-form transition inequality when the multiplicative combination is close to `1`. -/
theorem abs_realLogForm_le_two_mul_abs_prod_zpow_sub_one {K : Type*} [Field K] (σ : K →+* ℝ)
    {n : ℕ} (α : Fin n → K) (b : Fin n → ℤ) (hα : ∀ i, 0 < σ (α i))
    (h : |(∏ i, σ (α i) ^ b i) - 1| ≤ 1 / 2) :
    |realLogForm σ α b| ≤ 2 * |(∏ i, σ (α i) ^ b i) - 1| := by
  rw [← exp_realLogForm σ α b hα] at h ⊢
  exact abs_le_two_mul_abs_exp_sub_one h

/-- Unconditional lower bound for `|∏ σ (α i) ^ b i - 1|` in terms of `|realLogForm σ α b|`. -/
theorem min_half_div_two_le_abs_prod_zpow_sub_one {K : Type*} [Field K] (σ : K →+* ℝ)
    {n : ℕ} (α : Fin n → K) (b : Fin n → ℤ) (hα : ∀ i, 0 < σ (α i)) :
    min (1 / 2 : ℝ) (|realLogForm σ α b| / 2) ≤ |(∏ i, σ (α i) ^ b i) - 1| := by
  rw [← exp_realLogForm σ α b hα]
  exact min_half_div_two_le_abs_exp_sub_one (realLogForm σ α b)

/-- Exact complex upper transition bound: for `‖z‖ ≤ 1`, `‖Complex.exp z - 1‖ ≤ 2 * ‖z‖`. -/
theorem norm_cexp_sub_one_le_two_mul_norm {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := by
  have h := Complex.exp_bound hz (n := 1) Nat.zero_lt_one
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.succ_eq_add_one, Nat.reduceAdd, Nat.cast_ofNat, Nat.factorial_one, mul_one, inv_one] at h
  linarith

/-- Complex logarithm transition inequality: if `‖Complex.exp z - 1‖ ≤ 1 / 2`, then there exists
an integer `k` such that `‖z + 2πik‖ ≤ (3 / 2) * ‖Complex.exp z - 1‖`. -/
theorem exists_int_norm_add_two_pi_I_le_of_norm_cexp_sub_one_le {z : ℂ}
    (hz : ‖Complex.exp z - 1‖ ≤ 1 / 2) :
    ∃ k : ℤ, ‖z + (2 * Real.pi * k : ℂ) * Complex.I‖ ≤ (3 / 2) * ‖Complex.exp z - 1‖ := by
  obtain ⟨k, hk⟩ := Complex.log_exp_exists z
  refine ⟨k, ?_⟩
  have hrew : z + (2 * Real.pi * k : ℂ) * Complex.I = Complex.log (1 + (Complex.exp z - 1)) := by
    rw [add_sub_cancel, hk]
    ring
  rw [hrew]
  exact Complex.norm_log_one_add_half_le_self hz

/-- Complex linear-form transition inequality: if `‖∏ σ (α i) ^ b i - 1‖ ≤ 1 / 2`, then there
exists `k : ℤ` such that `‖logForm σ α b + 2πik‖ ≤ (3 / 2) * ‖∏ σ (α i) ^ b i - 1‖`. -/
theorem exists_int_norm_logForm_add_two_pi_I_le {K : Type*} [Field K] (σ : K →+* ℂ)
    {n : ℕ} (α : Fin n → K) (b : Fin n → ℤ) (hα : ∀ i, α i ≠ 0)
    (h : ‖(∏ i, σ (α i) ^ b i) - 1‖ ≤ 1 / 2) :
    ∃ k : ℤ, ‖logForm σ α b + (2 * Real.pi * k : ℂ) * Complex.I‖ ≤
      (3 / 2) * ‖(∏ i, σ (α i) ^ b i) - 1‖ := by
  rw [← exp_logForm σ α b hα] at h ⊢
  exact exists_int_norm_add_two_pi_I_le_of_norm_cexp_sub_one_le h

end LinearLogForms

section SanityWitnesses

/-- Concrete witness: over `ℚ`, `modifiedLogHeightReal (Rat.castHom ℝ) 2 = 1`
because `log 2 < 1`. -/
theorem modifiedLogHeightReal_rat_two :
    modifiedLogHeightReal (Rat.castHom ℝ) (2 : ℚ) = 1 := by
  have h := modifiedLogHeightReal_ratCast_pos (q := (2 : ℚ)) (by norm_num)
  have hnum : (2 : ℚ).num.natAbs = 2 := by decide
  have hden : (2 : ℚ).den = 1 := by decide
  rw [hnum, hden] at h
  have hmax : (max 2 1 : ℕ) = 2 := by decide
  rw [hmax] at h
  have hlt : Real.log (2 : ℕ) ≤ 1 := by
    push_cast
    linarith [Real.log_two_lt_d9]
  rw [h, max_eq_right hlt]

/-- Concrete witness: over `ℚ`, `modifiedLogHeightReal (Rat.castHom ℝ) 3 = Real.log 3` because
`1 < log 3`. -/
theorem modifiedLogHeightReal_rat_three :
    modifiedLogHeightReal (Rat.castHom ℝ) (3 : ℚ) = Real.log 3 := by
  have h := modifiedLogHeightReal_ratCast_pos (q := (3 : ℚ)) (by norm_num)
  have hnum : (3 : ℚ).num.natAbs = 3 := by decide
  have hden : (3 : ℚ).den = 1 := by decide
  rw [hnum, hden] at h
  have hmax : (max 3 1 : ℕ) = 3 := by decide
  rw [hmax] at h
  have hgt : (1 : ℝ) ≤ Real.log (3 : ℕ) := by
    push_cast
    linarith [Real.log_three_gt_d9]
  rw [h, max_eq_left hgt]
  norm_cast

/-- Concrete non-vacuity witness verifying `realLogForm`, the Liouville multiplicative lower bound,
and the real exponential-logarithm transition inequality on `3 ^ 2 * 2 ^ (-3) - 1 = 1 / 8`. -/
theorem liouville_witness_three_sq_sub_two_cube :
    realLogForm (Rat.castHom ℝ) ![(3 : ℚ), 2] ![2, -3] = 2 * Real.log 3 - 3 * Real.log 2 ∧
      (∏ i : Fin 2, ((Rat.castHom ℝ) (![(3 : ℚ), 2] i)) ^ (![2, -3] i : ℤ)) - 1 = 1 / 8 ∧
      Real.exp (-(Real.log 2 + 2 * Real.log 3 + 3 * Real.log 2)) ≤
        ‖(∏ i : Fin 2, ((Rat.castHom ℂ) (![(3 : ℚ), 2] i)) ^ (![2, -3] i : ℤ)) - 1‖ ∧
      |realLogForm (Rat.castHom ℝ) ![(3 : ℚ), 2] ![2, -3]| ≤
        2 * |(∏ i : Fin 2, ((Rat.castHom ℝ) (![(3 : ℚ), 2] i)) ^ (![2, -3] i : ℤ)) - 1| := by
  have hform :
      realLogForm (Rat.castHom ℝ) ![(3 : ℚ), 2] ![2, -3] = 2 * Real.log 3 - 3 * Real.log 2 := by
    rw [realLogForm_def, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Rat.coe_castHom,
      Rat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
    ring
  have hprod_real :
      (∏ i : Fin 2, ((Rat.castHom ℝ) (![(3 : ℚ), 2] i)) ^ (![2, -3] i : ℤ)) - 1 = 1 / 8 := by
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Rat.coe_castHom, Rat.cast_ofNat]
    norm_num
  refine ⟨hform, hprod_real, ?_, ?_⟩
  · have hα : ∀ i : Fin 2, (![(3 : ℚ), 2] i) ≠ 0 := by
      intro i
      fin_cases i <;> norm_num
    have hne : (∏ i : Fin 2, (![(3 : ℚ), 2] i) ^ (![2, -3] i : ℤ)) ≠ 1 := by
      rw [Fin.prod_univ_two]
      norm_num
    have hliou := liouville_prod_zpow_sub_one_ge (Rat.castHom ℂ) ![(3 : ℚ), 2] ![2, -3] hα hne
    have hfin : (Module.finrank ℚ ℚ : ℝ) = 1 := by simp
    have hh3 : NumberField.absLogHeight₁ (3 : ℚ) = Real.log 3 := by
      rw [NumberField.absLogHeight₁_eq_div, hfin, div_one]
      simpa using Rat.logHeight₁_natCast 3
    have hh2 : NumberField.absLogHeight₁ (2 : ℚ) = Real.log 2 := by
      rw [NumberField.absLogHeight₁_eq_div, hfin, div_one]
      simpa using Rat.logHeight₁_natCast 2
    rw [hfin, Fin.sum_univ_two] at hliou
    have h2nat : ((2 : ℤ).natAbs : ℝ) = 2 := by norm_num
    have h3nat : ((-3 : ℤ).natAbs : ℝ) = 3 := by norm_num
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hh3, hh2, h2nat, h3nat,
      neg_mul, one_mul] at hliou
    simpa only [add_assoc] using hliou
  · have hpos : ∀ i : Fin 2, 0 < (Rat.castHom ℝ) (![(3 : ℚ), 2] i) := by
      intro i
      fin_cases i <;> norm_num
    have hle : |(∏ i : Fin 2, ((Rat.castHom ℝ) (![(3 : ℚ), 2] i)) ^ (![2, -3] i : ℤ)) - 1| ≤
        1 / 2 := by
      rw [hprod_real]
      norm_num
    exact abs_realLogForm_le_two_mul_abs_prod_zpow_sub_one (Rat.castHom ℝ)
      ![(3 : ℚ), 2] ![2, -3] hpos hle

end SanityWitnesses

end PaperLib.NumberField.BakerThueMahler
