module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Complex Quadratic Transform, Lagrangian Dual Transform, and Hermitian QCQP Optimality

Convex-analytic and algebraic foundations for fractional programming of ratio-sums and
sum-of-logarithms objectives (Shen–Yu 2018, Part I):

1. **Complex quadratic transform**: `Optimization.complexQuadraticTransformTerm`, upper bound
   `complexQuadraticTransformTerm a b y ≤ ‖a‖ ^ 2 / b`, and unique attainment at
   `y = a / (b : ℂ)`.
2. **Lagrangian dual transform for log-ratios**: `Optimization.lagrangianDualRatioTerm`, upper
   bound `lagrangianDualRatioTerm γ ρ ≤ Real.log (1 + γ)`, unique attainment at `ρ = γ`, and
   closed-form constrained maximizer `Optimization.lagrangianDualRhoOpt` over `Set.Ici (0 : ℝ)`.
3. **Combined sum-rate fractional programming transform**: `Optimization.fpSumRateTerm` and
   equivalence with `Real.log (1 + ‖a‖ ^ 2 / b)`.
4. **Complex Hermitian quadratic optimality (KKT sufficiency)**:
   `Optimization.hermitianQuadraticObj`, positive-definiteness preservation under conic shifts,
   and KKT global optimality for quadratically constrained complex Hermitian quadratic maximization.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Optimization

private lemma log_le_sub_one_of_pos {t : ℝ} (ht : 0 < t) : Real.log t ≤ t - 1 := by
  have h := Real.add_one_le_exp (Real.log t)
  rw [Real.exp_log ht] at h
  linarith

private lemma log_eq_sub_one_iff {t : ℝ} (ht : 0 < t) : Real.log t = t - 1 ↔ t = 1 := by
  constructor
  · intro h
    by_contra hne
    have hlog_ne : Real.log t ≠ 0 := by
      intro hz
      rcases Real.log_eq_zero.mp hz with h0 | h1 | hm1
      · exact ht.ne' h0
      · exact hne h1
      · linarith
    have hlt := Real.add_one_lt_exp hlog_ne
    rw [Real.exp_log ht] at hlt
    linarith
  · rintro rfl
    simp

/-! ### 1. Complex quadratic transform -/

/-- Complex quadratic transform surrogate `2 * Re(y^* a) - ‖y‖^2 * b` for a complex-numerator,
positive-denominator ratio `‖a‖^2 / b`. -/
def complexQuadraticTransformTerm (a : ℂ) (b : ℝ) (y : ℂ) : ℝ :=
  2 * (star y * a).re - ‖y‖ ^ 2 * b

lemma complexQuadraticTransformTerm_def :
    complexQuadraticTransformTerm =
      fun (a : ℂ) (b : ℝ) (y : ℂ) ↦ 2 * (star y * a).re - ‖y‖ ^ 2 * b := by rfl

@[simp, grind =] lemma complexQuadraticTransformTerm_apply (a : ℂ) (b : ℝ) (y : ℂ) :
    complexQuadraticTransformTerm a b y = 2 * (star y * a).re - ‖y‖ ^ 2 * b := by rfl

/-- Completing-the-square identity for `Optimization.complexQuadraticTransformTerm` when
`b ≠ 0`. -/
theorem complexQuadraticTransformTerm_eq_sub (a : ℂ) {b : ℝ} (hb : b ≠ 0) (y : ℂ) :
    complexQuadraticTransformTerm a b y =
      ‖a‖ ^ 2 / b - b * ‖y - a / (b : ℂ)‖ ^ 2 := by
  rw [complexQuadraticTransformTerm_apply]
  have hre : (y * star (a / (b : ℂ))).re = (star y * a).re / b := by
    have hconj : star (a / (b : ℂ)) = star a / (b : ℂ) := by simp
    rw [hconj, mul_div_assoc', Complex.div_ofReal_re]
    congr 1
    rw [← Complex.conj_re (y * star a)]
    simp [mul_comm]
  have hsq : ‖y - a / (b : ℂ)‖ ^ 2 =
      ‖y‖ ^ 2 - 2 * (star y * a).re / b + ‖a‖ ^ 2 / b ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_div, Complex.normSq_ofReal]
    rw [← Complex.star_def, hre]
    ring
  rw [hsq]
  field_simp
  ring

/-- The complex quadratic transform surrogate is globally upper-bounded by `‖a‖^2 / b` for
`0 < b`. -/
theorem complexQuadraticTransformTerm_le (a : ℂ) {b : ℝ} (hb : 0 < b) (y : ℂ) :
    complexQuadraticTransformTerm a b y ≤ ‖a‖ ^ 2 / b := by
  rw [complexQuadraticTransformTerm_eq_sub a hb.ne' y]
  have hnonneg : 0 ≤ b * ‖y - a / (b : ℂ)‖ ^ 2 := by positivity
  linarith

/-- Evaluating `Optimization.complexQuadraticTransformTerm` at `y = a / b` recovers
`‖a‖^2 / b`. -/
theorem complexQuadraticTransformTerm_opt (a : ℂ) {b : ℝ} (hb : b ≠ 0) :
    complexQuadraticTransformTerm a b (a / (b : ℂ)) = ‖a‖ ^ 2 / b := by
  rw [complexQuadraticTransformTerm_eq_sub a hb, sub_self, norm_zero]
  ring

/-- For `0 < b`, equality `complexQuadraticTransformTerm a b y = ‖a‖^2 / b` holds iff
`y = a / b`. -/
theorem complexQuadraticTransformTerm_eq_iff (a : ℂ) {b : ℝ} (hb : 0 < b) (y : ℂ) :
    complexQuadraticTransformTerm a b y = ‖a‖ ^ 2 / b ↔ y = a / (b : ℂ) := by
  rw [complexQuadraticTransformTerm_eq_sub a hb.ne' y]
  constructor
  · intro h
    have hmul : b * ‖y - a / (b : ℂ)‖ ^ 2 = 0 := by linarith
    have hnorm : ‖y - a / (b : ℂ)‖ = 0 := by
      rcases mul_eq_zero.mp hmul with h0 | h0
      · exact absurd h0 hb.ne'
      · exact sq_eq_zero_iff.mp h0
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · rintro rfl
    simp

/-- For `0 < b`, `‖a‖^2 / b` is the maximum of `complexQuadraticTransformTerm a b` over `ℂ`. -/
theorem isGreatest_range_complexQuadraticTransformTerm (a : ℂ) {b : ℝ} (hb : 0 < b) :
    IsGreatest (Set.range (complexQuadraticTransformTerm a b)) (‖a‖ ^ 2 / b) :=
  ⟨⟨a / (b : ℂ), complexQuadraticTransformTerm_opt a hb.ne'⟩, by
    rintro _ ⟨y, rfl⟩
    exact complexQuadraticTransformTerm_le a hb y⟩

/-! ### 2. Lagrangian dual transform for logarithmic ratio objectives -/

/-- Lagrangian dual surrogate `log (1 + ρ) - ρ + (1 + ρ) * γ / (1 + γ)` for `log (1 + γ)`. -/
def lagrangianDualRatioTerm (γ ρ : ℝ) : ℝ :=
  Real.log (1 + ρ) - ρ + (1 + ρ) * γ / (1 + γ)

lemma lagrangianDualRatioTerm_def :
    lagrangianDualRatioTerm =
      fun γ ρ : ℝ ↦ Real.log (1 + ρ) - ρ + (1 + ρ) * γ / (1 + γ) := by rfl

@[simp, grind =] lemma lagrangianDualRatioTerm_apply (γ ρ : ℝ) :
    lagrangianDualRatioTerm γ ρ = Real.log (1 + ρ) - ρ + (1 + ρ) * γ / (1 + γ) := by rfl

/-- Evaluating `Optimization.lagrangianDualRatioTerm` at `ρ = γ` recovers `Real.log (1 + γ)`. -/
theorem lagrangianDualRatioTerm_self {γ : ℝ} (hγ : -1 < γ) :
    lagrangianDualRatioTerm γ γ = Real.log (1 + γ) := by
  rw [lagrangianDualRatioTerm_apply]
  have h1γ : 1 + γ ≠ 0 := by linarith
  field_simp
  ring

private lemma lagrangianDualRatioTerm_sub_log {γ ρ : ℝ} (hγ : -1 < γ) (hρ : -1 < ρ) :
    lagrangianDualRatioTerm γ ρ - Real.log (1 + γ) =
      Real.log ((1 + ρ) / (1 + γ)) - ((1 + ρ) / (1 + γ) - 1) := by
  have h1γ : 0 < 1 + γ := by linarith
  have h1ρ : 0 < 1 + ρ := by linarith
  rw [lagrangianDualRatioTerm_apply, Real.log_div h1ρ.ne' h1γ.ne']
  field_simp
  ring

/-- For `γ > -1` and `ρ > -1`, `lagrangianDualRatioTerm γ ρ ≤ Real.log (1 + γ)`. -/
theorem lagrangianDualRatioTerm_le {γ ρ : ℝ} (hγ : -1 < γ) (hρ : -1 < ρ) :
    lagrangianDualRatioTerm γ ρ ≤ Real.log (1 + γ) := by
  have hpos : 0 < (1 + ρ) / (1 + γ) := div_pos (by linarith) (by linarith)
  have hsub := lagrangianDualRatioTerm_sub_log hγ hρ
  have hle := log_le_sub_one_of_pos hpos
  linarith

/-- For `γ > -1` and `ρ > -1`, `lagrangianDualRatioTerm γ ρ = Real.log (1 + γ)` iff `ρ = γ`. -/
theorem lagrangianDualRatioTerm_eq_iff {γ ρ : ℝ} (hγ : -1 < γ) (hρ : -1 < ρ) :
    lagrangianDualRatioTerm γ ρ = Real.log (1 + γ) ↔ ρ = γ := by
  have hpos : 0 < (1 + ρ) / (1 + γ) := div_pos (by linarith) (by linarith)
  have h1γ : 1 + γ ≠ 0 := by linarith
  rw [← sub_eq_zero, lagrangianDualRatioTerm_sub_log hγ hρ, sub_eq_zero,
    log_eq_sub_one_iff hpos, div_eq_one_iff_eq h1γ]
  constructor <;> intro h <;> linarith

/-- For `0 ≤ γ`, `Real.log (1 + γ)` is the maximum of `lagrangianDualRatioTerm γ` on
`[0, ∞)`. -/
theorem isGreatest_image_Ici_lagrangianDualRatioTerm {γ : ℝ} (hγ : 0 ≤ γ) :
    IsGreatest (lagrangianDualRatioTerm γ '' Set.Ici 0) (Real.log (1 + γ)) :=
  ⟨⟨γ, hγ, lagrangianDualRatioTerm_self (by linarith)⟩, by
    rintro _ ⟨ρ, hρ, rfl⟩
    exact lagrangianDualRatioTerm_le (by linarith) (by linarith [Set.mem_Ici.mp hρ])⟩

/-- Closed-form maximizer of `ρ ↦ log (1 + ρ) - ρ + 2 * √(1 + ρ) * ξ` over `ρ ∈ [0, ∞)`,
taking `(ξ^2 + ξ * √(ξ^2 + 4)) / 2` for `ξ ≥ 0` and `0` for `ξ < 0`. -/
def lagrangianDualRhoOpt (ξ : ℝ) : ℝ :=
  max 0 ((ξ ^ 2 + ξ * Real.sqrt (ξ ^ 2 + 4)) / 2)

lemma lagrangianDualRhoOpt_def :
    lagrangianDualRhoOpt =
      fun ξ : ℝ ↦ max 0 ((ξ ^ 2 + ξ * Real.sqrt (ξ ^ 2 + 4)) / 2) := by rfl

@[simp, grind =] lemma lagrangianDualRhoOpt_apply (ξ : ℝ) :
    lagrangianDualRhoOpt ξ = max 0 ((ξ ^ 2 + ξ * Real.sqrt (ξ ^ 2 + 4)) / 2) := by rfl

/-- `lagrangianDualRhoOpt ξ` is always nonnegative. -/
theorem lagrangianDualRhoOpt_nonneg (ξ : ℝ) : 0 ≤ lagrangianDualRhoOpt ξ := le_max_left _ _

/-- For `0 ≤ ξ`, `lagrangianDualRhoOpt ξ` equals `(ξ^2 + ξ * √(ξ^2 + 4)) / 2`. -/
theorem lagrangianDualRhoOpt_of_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) :
    lagrangianDualRhoOpt ξ = (ξ ^ 2 + ξ * Real.sqrt (ξ ^ 2 + 4)) / 2 := by
  rw [lagrangianDualRhoOpt_apply, max_eq_right]
  positivity

/-- For `ξ ≤ 0`, `lagrangianDualRhoOpt ξ` equals `0`. -/
theorem lagrangianDualRhoOpt_of_nonpos {ξ : ℝ} (hξ : ξ ≤ 0) :
    lagrangianDualRhoOpt ξ = 0 := by
  rw [lagrangianDualRhoOpt_apply, max_eq_left]
  have h1 : ξ ^ 2 < ξ ^ 2 + 4 := by linarith
  have h2 : |ξ| = -ξ := abs_of_nonpos hξ
  have h3 : |ξ| < Real.sqrt (ξ ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg ξ) h1
  nlinarith

private lemma one_add_lagrangianDualRhoOpt_of_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) :
    1 + lagrangianDualRhoOpt ξ = ((ξ + Real.sqrt (ξ ^ 2 + 4)) / 2) ^ 2 := by
  rw [lagrangianDualRhoOpt_of_nonneg hξ]
  have hsq : Real.sqrt (ξ ^ 2 + 4) ^ 2 = ξ ^ 2 + 4 := Real.sq_sqrt (by positivity)
  nlinarith

/-- For any `ξ : ℝ`, `lagrangianDualRhoOpt ξ` globally maximizes
`ρ ↦ log (1 + ρ) - ρ + 2 * √(1 + ρ) * ξ` over `[0, ∞)`. -/
theorem isMaxOn_Ici_lagrangianDualAux (ξ : ℝ) :
    IsMaxOn (fun ρ : ℝ ↦ Real.log (1 + ρ) - ρ + 2 * Real.sqrt (1 + ρ) * ξ)
      (Set.Ici 0) (lagrangianDualRhoOpt ξ) := by
  intro ρ hρ
  have hρ0 : 0 ≤ ρ := Set.mem_Ici.mp hρ
  set u : ℝ := Real.sqrt (1 + ρ)
  have hu_ge : 1 ≤ u := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hu_pos : 0 < u := by linarith
  have hu_sq : u ^ 2 = 1 + ρ := Real.sq_sqrt (by linarith)
  have hlog_u : Real.log (1 + ρ) = 2 * Real.log u := by
    rw [← hu_sq, Real.log_pow]; norm_num
  change Real.log (1 + ρ) - ρ + 2 * u * ξ ≤
      Real.log (1 + lagrangianDualRhoOpt ξ) - lagrangianDualRhoOpt ξ +
        2 * Real.sqrt (1 + lagrangianDualRhoOpt ξ) * ξ
  by_cases hξ : 0 ≤ ξ
  · set u₀ : ℝ := (ξ + Real.sqrt (ξ ^ 2 + 4)) / 2
    have hu₀_pos : 0 < u₀ := by positivity
    have hsqrt_ge : 2 ≤ Real.sqrt (ξ ^ 2 + 4) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ξ])
    have hu₀_ge : 1 ≤ u₀ := by dsimp [u₀]; linarith
    have hu₀_sq : u₀ ^ 2 - 1 = ξ * u₀ := by
      dsimp [u₀]
      have hs : Real.sqrt (ξ ^ 2 + 4) ^ 2 = ξ ^ 2 + 4 := Real.sq_sqrt (by positivity)
      nlinarith
    have hopt_sq : 1 + lagrangianDualRhoOpt ξ = u₀ ^ 2 :=
      one_add_lagrangianDualRhoOpt_of_nonneg hξ
    have hsqrt_opt : Real.sqrt (1 + lagrangianDualRhoOpt ξ) = u₀ := by
      rw [hopt_sq, Real.sqrt_sq hu₀_pos.le]
    have hlog_opt : Real.log (1 + lagrangianDualRhoOpt ξ) = 2 * Real.log u₀ := by
      rw [hopt_sq, Real.log_pow]; norm_num
    have hlog_div : Real.log (u / u₀) ≤ u / u₀ - 1 :=
      log_le_sub_one_of_pos (div_pos hu_pos hu₀_pos)
    rw [Real.log_div hu_pos.ne' hu₀_pos.ne'] at hlog_div
    have hid : 2 * (u / u₀ - 1) - (u ^ 2 - u₀ ^ 2) + 2 * (u - u₀) * ξ = -(u - u₀) ^ 2 := by
      have hu₀_ne : u₀ ≠ 0 := hu₀_pos.ne'
      have hchar : 1 / u₀ + ξ = u₀ := by
        field_simp
        linarith
      calc
        2 * (u / u₀ - 1) - (u ^ 2 - u₀ ^ 2) + 2 * (u - u₀) * ξ
            = 2 * (u - u₀) * (1 / u₀ + ξ) - (u - u₀) * (u + u₀) := by
              field_simp; ring
        _ = 2 * (u - u₀) * u₀ - (u - u₀) * (u + u₀) := by rw [hchar]
        _ = -(u - u₀) ^ 2 := by ring
    rw [hlog_u, hlog_opt, hsqrt_opt]
    nlinarith [sq_nonneg (u - u₀)]
  · have hξle : ξ ≤ 0 := le_of_not_ge hξ
    rw [lagrangianDualRhoOpt_of_nonpos hξle]
    have hlog_div : Real.log u ≤ u - 1 := log_le_sub_one_of_pos hu_pos
    rw [hlog_u]
    simp only [add_zero, Real.log_one, Real.sqrt_one, sub_zero, mul_one]
    have hneg_prod : 2 * (u - 1) * ξ ≤ 0 := by
      nlinarith [sub_nonneg.mpr hu_ge]
    nlinarith [sq_nonneg (u - 1)]

/-! ### 3. Combined sum-rate fractional programming surrogate -/

/-- Combined Lagrangian dual and quadratic transform term
`log (1 + ρ) - ρ + 2 * √(1 + ρ) * Re(y^* a) - ‖y‖^2 * (‖a‖^2 + b)` for
`log (1 + ‖a‖^2 / b)`. -/
def fpSumRateTerm (a : ℂ) (b ρ : ℝ) (y : ℂ) : ℝ :=
  Real.log (1 + ρ) - ρ + 2 * Real.sqrt (1 + ρ) * (star y * a).re - ‖y‖ ^ 2 * (‖a‖ ^ 2 + b)

lemma fpSumRateTerm_def :
    fpSumRateTerm =
      fun (a : ℂ) (b ρ : ℝ) (y : ℂ) ↦
        Real.log (1 + ρ) - ρ + 2 * Real.sqrt (1 + ρ) * (star y * a).re -
          ‖y‖ ^ 2 * (‖a‖ ^ 2 + b) := by rfl

@[simp, grind =] lemma fpSumRateTerm_apply (a : ℂ) (b ρ : ℝ) (y : ℂ) :
    fpSumRateTerm a b ρ y =
      Real.log (1 + ρ) - ρ + 2 * Real.sqrt (1 + ρ) * (star y * a).re -
        ‖y‖ ^ 2 * (‖a‖ ^ 2 + b) := by rfl

/-- Decomposition of `Optimization.fpSumRateTerm` via
`Optimization.complexQuadraticTransformTerm`. -/
theorem fpSumRateTerm_eq_complexQuadraticTransformTerm (a : ℂ) (b ρ : ℝ) (y : ℂ) :
    fpSumRateTerm a b ρ y =
      Real.log (1 + ρ) - ρ +
        complexQuadraticTransformTerm ((Real.sqrt (1 + ρ) : ℂ) * a) (‖a‖ ^ 2 + b) y := by
  rw [fpSumRateTerm_apply, complexQuadraticTransformTerm_apply]
  have hre : (star y * ((Real.sqrt (1 + ρ) : ℂ) * a)).re =
      Real.sqrt (1 + ρ) * (star y * a).re := by
    rw [show star y * ((Real.sqrt (1 + ρ) : ℂ) * a) =
        (Real.sqrt (1 + ρ) : ℂ) * (star y * a) by ring, Complex.re_ofReal_mul]
  rw [hre]
  ring

private lemma norm_sq_ofReal_mul (r : ℝ) (a : ℂ) : ‖(r : ℂ) * a‖ ^ 2 = r ^ 2 * ‖a‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- For `0 < b` and `ρ > -1`, `fpSumRateTerm a b ρ y ≤ Real.log (1 + ‖a‖^2 / b)`. -/
theorem fpSumRateTerm_le_log_sinr (a : ℂ) {b ρ : ℝ} (hb : 0 < b) (hρ : -1 < ρ) (y : ℂ) :
    fpSumRateTerm a b ρ y ≤ Real.log (1 + ‖a‖ ^ 2 / b) := by
  have h1ρ : 0 ≤ 1 + ρ := by linarith
  have hden : 0 < ‖a‖ ^ 2 + b := by positivity
  rw [fpSumRateTerm_eq_complexQuadraticTransformTerm a b ρ y]
  have hqt := complexQuadraticTransformTerm_le ((Real.sqrt (1 + ρ) : ℂ) * a) hden y
  rw [norm_sq_ofReal_mul, Real.sq_sqrt h1ρ] at hqt
  have hratio : (1 + ρ) * ‖a‖ ^ 2 / (‖a‖ ^ 2 + b) =
      (1 + ρ) * (‖a‖ ^ 2 / b) / (1 + ‖a‖ ^ 2 / b) := by
    field_simp
    ring
  have hdual := lagrangianDualRatioTerm_le (γ := ‖a‖ ^ 2 / b) (ρ := ρ)
    (by linarith [div_nonneg (sq_nonneg ‖a‖) hb.le]) hρ
  rw [lagrangianDualRatioTerm_apply] at hdual
  linarith

/-- Optimal auxiliary variables achieve `Real.log (1 + ‖a‖^2 / b)` in `fpSumRateTerm`. -/
theorem fpSumRateTerm_opt_eq (a : ℂ) {b : ℝ} (hb : 0 < b) :
    fpSumRateTerm a b (‖a‖ ^ 2 / b)
        (((Real.sqrt (1 + ‖a‖ ^ 2 / b) : ℂ) * a) / ((‖a‖ ^ 2 + b : ℝ) : ℂ)) =
      Real.log (1 + ‖a‖ ^ 2 / b) := by
  have hden : 0 < ‖a‖ ^ 2 + b := by positivity
  have hρ : 0 ≤ ‖a‖ ^ 2 / b := by positivity
  rw [fpSumRateTerm_eq_complexQuadraticTransformTerm a b (‖a‖ ^ 2 / b),
    complexQuadraticTransformTerm_opt _ hden.ne', norm_sq_ofReal_mul,
    Real.sq_sqrt (by linarith)]
  have hratio : (1 + ‖a‖ ^ 2 / b) * ‖a‖ ^ 2 / (‖a‖ ^ 2 + b) = ‖a‖ ^ 2 / b := by
    field_simp
    ring
  rw [hratio]
  ring

/-- Characterization of equality in `Optimization.fpSumRateTerm_le_log_sinr` for `0 < b`,
`ρ > -1`. -/
theorem fpSumRateTerm_eq_log_sinr_iff (a : ℂ) {b ρ : ℝ} (hb : 0 < b) (hρ : -1 < ρ) (y : ℂ) :
    fpSumRateTerm a b ρ y = Real.log (1 + ‖a‖ ^ 2 / b) ↔
      ρ = ‖a‖ ^ 2 / b ∧
        y = ((Real.sqrt (1 + ρ) : ℂ) * a) / ((‖a‖ ^ 2 + b : ℝ) : ℂ) := by
  have h1ρ : 0 ≤ 1 + ρ := by linarith
  have hden : 0 < ‖a‖ ^ 2 + b := by positivity
  rw [fpSumRateTerm_eq_complexQuadraticTransformTerm a b ρ y]
  have hqt := complexQuadraticTransformTerm_le ((Real.sqrt (1 + ρ) : ℂ) * a) hden y
  rw [norm_sq_ofReal_mul, Real.sq_sqrt h1ρ] at hqt
  have hratio : (1 + ρ) * ‖a‖ ^ 2 / (‖a‖ ^ 2 + b) =
      (1 + ρ) * (‖a‖ ^ 2 / b) / (1 + ‖a‖ ^ 2 / b) := by
    field_simp
    ring
  have hdual := lagrangianDualRatioTerm_le (γ := ‖a‖ ^ 2 / b) (ρ := ρ)
    (by linarith [div_nonneg (sq_nonneg ‖a‖) hb.le]) hρ
  rw [lagrangianDualRatioTerm_apply] at hdual
  constructor
  · intro heq
    have hqeq :
        complexQuadraticTransformTerm ((Real.sqrt (1 + ρ) : ℂ) * a) (‖a‖ ^ 2 + b) y =
          (1 + ρ) * ‖a‖ ^ 2 / (‖a‖ ^ 2 + b) := by linarith
    have hdeq : lagrangianDualRatioTerm (‖a‖ ^ 2 / b) ρ = Real.log (1 + ‖a‖ ^ 2 / b) := by
      rw [lagrangianDualRatioTerm_apply]; linarith
    have hρeq := (lagrangianDualRatioTerm_eq_iff
      (by linarith [div_nonneg (sq_nonneg ‖a‖) hb.le]) hρ).mp hdeq
    have hyeq := (complexQuadraticTransformTerm_eq_iff ((Real.sqrt (1 + ρ) : ℂ) * a)
      hden y).mp (by rwa [norm_sq_ofReal_mul, Real.sq_sqrt h1ρ])
    exact ⟨hρeq, hyeq⟩
  · rintro ⟨rfl, rfl⟩
    rw [← fpSumRateTerm_eq_complexQuadraticTransformTerm a b (‖a‖ ^ 2 / b)]
    exact fpSumRateTerm_opt_eq a hb

/-- For `0 < b`, `Real.log (1 + ‖a‖^2 / b)` is the joint maximum of `fpSumRateTerm a b` over
`ρ ∈ [0, ∞)` and `y ∈ ℂ`. -/
theorem isGreatest_fpSumRateTerm (a : ℂ) {b : ℝ} (hb : 0 < b) :
    IsGreatest
      (Set.range fun p : Set.Ici (0 : ℝ) × ℂ ↦ fpSumRateTerm a b p.1.1 p.2)
      (Real.log (1 + ‖a‖ ^ 2 / b)) := by
  refine ⟨⟨(⟨‖a‖ ^ 2 / b, div_nonneg (sq_nonneg _) hb.le⟩,
      ((Real.sqrt (1 + ‖a‖ ^ 2 / b) : ℂ) * a) / ((‖a‖ ^ 2 + b : ℝ) : ℂ)),
      fpSumRateTerm_opt_eq a hb⟩, ?_⟩
  rintro _ ⟨⟨⟨ρ, hρ⟩, y⟩, rfl⟩
  exact fpSumRateTerm_le_log_sinr a hb (by linarith [Set.mem_Ici.mp hρ]) y

/-! ### 4. Hermitian quadratic form optimality and KKT sufficiency -/

/-- Real quadratic objective `2 * Re(bᴴ x) - Re(xᴴ A x)` for complex matrix `A` and vectors
`b, x : n → ℂ`. -/
def hermitianQuadraticObj {n : Type*} [Fintype n] (A : Matrix n n ℂ) (b x : n → ℂ) : ℝ :=
  2 * (star b ⬝ᵥ x).re - (star x ⬝ᵥ (A *ᵥ x)).re

lemma hermitianQuadraticObj_def {n : Type*} [Fintype n] :
    hermitianQuadraticObj (n := n) =
      fun A b x ↦ 2 * (star b ⬝ᵥ x).re - (star x ⬝ᵥ (A *ᵥ x)).re := by rfl

@[simp, grind =] lemma hermitianQuadraticObj_apply {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) (b x : n → ℂ) :
    hermitianQuadraticObj A b x = 2 * (star b ⬝ᵥ x).re - (star x ⬝ᵥ (A *ᵥ x)).re := by rfl

private lemma re_star_dotProduct_comm {n : Type*} [Fintype n] (u v : n → ℂ) :
    (star u ⬝ᵥ v).re = (star v ⬝ᵥ u).re := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.conj_re (star (u i) * v i), ← Complex.star_def, star_mul', star_star, mul_comm]

private lemma re_dotProduct_hermitian_symm {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (x y : n → ℂ) :
    (star x ⬝ᵥ (A *ᵥ y)).re = (star y ⬝ᵥ (A *ᵥ x)).re := by
  have h1 : star x ⬝ᵥ (A *ᵥ y) = (star x ᵥ* A) ⬝ᵥ y :=
    Matrix.dotProduct_mulVec (star x) A y
  have h2 : star x ᵥ* A = star (A *ᵥ x) := by
    rw [Matrix.star_mulVec, hA.eq]
  rw [h1, h2, re_star_dotProduct_comm]

/-- Exact second-order expansion around a stationary point `A *ᵥ x₀ = b` for Hermitian `A`. -/
theorem hermitianQuadraticObj_sub_of_isHermitian {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {b x₀ : n → ℂ} (hstat : A *ᵥ x₀ = b) (x : n → ℂ) :
    hermitianQuadraticObj A b x₀ - hermitianQuadraticObj A b x =
      (star (x - x₀) ⬝ᵥ (A *ᵥ (x - x₀))).re := by
  have h1 : (star (x - x₀) ⬝ᵥ (A *ᵥ (x - x₀))).re =
      (star x ⬝ᵥ (A *ᵥ x)).re - 2 * (star x₀ ⬝ᵥ (A *ᵥ x)).re +
        (star x₀ ⬝ᵥ (A *ᵥ x₀)).re := by
    have hsym := re_dotProduct_hermitian_symm hA x₀ x
    simp only [Matrix.mulVec_sub, star_sub, dotProduct_sub, sub_dotProduct, Complex.sub_re]
    linarith
  have h2 : (star x₀ ⬝ᵥ (A *ᵥ x)).re = (star b ⬝ᵥ x).re := by
    rw [re_dotProduct_hermitian_symm hA x₀ x, hstat, re_star_dotProduct_comm]
  have h3 : (star x₀ ⬝ᵥ (A *ᵥ x₀)).re = (star b ⬝ᵥ x₀).re := by
    rw [hstat, re_star_dotProduct_comm]
  rw [hermitianQuadraticObj_apply, hermitianQuadraticObj_apply, h1, h2, h3]
  ring

/-- Global unconstrained optimality at `A *ᵥ x₀ = b` when `A` is Hermitian positive
semidefinite. -/
theorem hermitianQuadraticObj_le_of_mulVec_eq {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {b x₀ : n → ℂ} (hstat : A *ᵥ x₀ = b) (x : n → ℂ) :
    hermitianQuadraticObj A b x ≤ hermitianQuadraticObj A b x₀ := by
  have hdiff := hermitianQuadraticObj_sub_of_isHermitian hA.isHermitian hstat x
  have hnonneg : 0 ≤ (star (x - x₀) ⬝ᵥ (A *ᵥ (x - x₀))).re := by
    have hp := hA.dotProduct_mulVec_nonneg (x - x₀)
    exact (Complex.nonneg_iff.mp hp).1
  linarith

/-- Sum of a positive semidefinite matrix and a positive multiple of a positive definite matrix
is strictly positive definite. -/
theorem posDef_add_pos_smul_of_posDef {n : Type*}
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosDef) {c : ℝ} (hc : 0 < c) :
    (A + (c : ℂ) • B).PosDef := by
  have hsmul : ((c : ℂ) • B).PosDef := by
    simpa [Complex.real_smul] using hB.smul hc
  exact Matrix.PosDef.posSemidef_add hA hsmul

/-- Positive semidefinite matrices shifted by a positive scalar multiple of the identity are
strictly positive definite. -/
theorem posDef_add_pos_smul_one {n : Type*} [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 < c) :
    (A + (c : ℂ) • (1 : Matrix n n ℂ)).PosDef :=
  posDef_add_pos_smul_of_posDef hA Matrix.PosDef.one hc

/-- Pointwise KKT upper bound for quadratically constrained complex Hermitian quadratic
maximization: if `x₀` satisfies stationarity for `A + lam1 I + lam2 Ξ` with nonnegative
multipliers and complementary slackness, then `x₀` beats every vector `x` satisfying both
quadratic constraints. -/
theorem hermitianQuadraticObj_le_of_kkt {n : Type*} [Fintype n] [DecidableEq n]
    {A Ξ : Matrix n n ℂ} (hA : A.PosSemidef) (hΞ : Ξ.PosSemidef)
    {b x₀ : n → ℂ} {lam1 lam2 P₁ P₂ : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hstat : (A + (lam1 : ℂ) • (1 : Matrix n n ℂ) + (lam2 : ℂ) • Ξ) *ᵥ x₀ = b)
    (hcs₁ : lam1 * ((star x₀ ⬝ᵥ x₀).re - P₁) = 0)
    (hcs₂ : lam2 * ((star x₀ ⬝ᵥ (Ξ *ᵥ x₀)).re - P₂) = 0)
    {x : n → ℂ} (hx₁ : (star x ⬝ᵥ x).re ≤ P₁) (hx₂ : (star x ⬝ᵥ (Ξ *ᵥ x)).re ≤ P₂) :
    hermitianQuadraticObj A b x ≤ hermitianQuadraticObj A b x₀ := by
  set M := A + (lam1 : ℂ) • (1 : Matrix n n ℂ) + (lam2 : ℂ) • Ξ
  have hM : M.PosSemidef := by
    have h1 : ((lam1 : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
      simpa [Complex.real_smul] using Matrix.PosSemidef.one.smul hlam1
    have h2 : ((lam2 : ℂ) • Ξ).PosSemidef := by
      simpa [Complex.real_smul] using hΞ.smul hlam2
    exact (hA.add h1).add h2
  have hquad_le := hermitianQuadraticObj_le_of_mulVec_eq hM hstat x
  have hM_expand (z : n → ℂ) :
      hermitianQuadraticObj M b z =
        hermitianQuadraticObj A b z - lam1 * (star z ⬝ᵥ z).re -
          lam2 * (star z ⬝ᵥ (Ξ *ᵥ z)).re := by
    have h1 : ((lam1 : ℂ) • (1 : Matrix n n ℂ)) *ᵥ z = (lam1 : ℂ) • z := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 : ((lam2 : ℂ) • Ξ) *ᵥ z = (lam2 : ℂ) • (Ξ *ᵥ z) := Matrix.smul_mulVec _ _ _
    simp only [M, hermitianQuadraticObj_apply, Matrix.add_mulVec, h1, h2, dotProduct_add,
      dotProduct_smul, Complex.add_re, smul_eq_mul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hM_expand x, hM_expand x₀] at hquad_le
  have h1 : lam1 * (star x₀ ⬝ᵥ x₀).re = lam1 * P₁ := by linarith
  have h2 : lam2 * (star x₀ ⬝ᵥ (Ξ *ᵥ x₀)).re = lam2 * P₂ := by linarith
  have h1' : lam1 * (star x ⬝ᵥ x).re ≤ lam1 * P₁ := mul_le_mul_of_nonneg_left hx₁ hlam1
  have h2' : lam2 * (star x ⬝ᵥ (Ξ *ᵥ x)).re ≤ lam2 * P₂ := mul_le_mul_of_nonneg_left hx₂ hlam2
  linarith

/-- KKT sufficiency phrased as feasibility and `IsMaxOn` on the two-constraint quadratic
feasible set. -/
theorem isMaxOn_hermitianQuadraticObj_of_kkt {n : Type*} [Fintype n] [DecidableEq n]
    {A Ξ : Matrix n n ℂ} (hA : A.PosSemidef) (hΞ : Ξ.PosSemidef)
    {b x₀ : n → ℂ} {lam1 lam2 P₁ P₂ : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hx₀₁ : (star x₀ ⬝ᵥ x₀).re ≤ P₁) (hx₀₂ : (star x₀ ⬝ᵥ (Ξ *ᵥ x₀)).re ≤ P₂)
    (hstat : (A + (lam1 : ℂ) • (1 : Matrix n n ℂ) + (lam2 : ℂ) • Ξ) *ᵥ x₀ = b)
    (hcs₁ : lam1 * ((star x₀ ⬝ᵥ x₀).re - P₁) = 0)
    (hcs₂ : lam2 * ((star x₀ ⬝ᵥ (Ξ *ᵥ x₀)).re - P₂) = 0) :
    x₀ ∈ {x : n → ℂ | (star x ⬝ᵥ x).re ≤ P₁ ∧ (star x ⬝ᵥ (Ξ *ᵥ x)).re ≤ P₂} ∧
      IsMaxOn (hermitianQuadraticObj A b)
        {x : n → ℂ | (star x ⬝ᵥ x).re ≤ P₁ ∧ (star x ⬝ᵥ (Ξ *ᵥ x)).re ≤ P₂} x₀ := by
  refine ⟨⟨hx₀₁, hx₀₂⟩, fun x hx ↦ ?_⟩
  exact hermitianQuadraticObj_le_of_kkt hA hΞ hlam1 hlam2 hstat hcs₁ hcs₂ hx.1 hx.2

/-- Non-vacuous finite-dimensional witness realizing `fpSumRateTerm` equality and
KKT Hermitian quadratic optimality on `Fin 2`. -/
theorem exists_finTwo_complexQuadraticTransform_witness :
    ∃ (a : ℂ) (b : ℝ), 0 < b ∧
      fpSumRateTerm a b (‖a‖ ^ 2 / b)
          (((Real.sqrt (1 + ‖a‖ ^ 2 / b) : ℂ) * a) / ((‖a‖ ^ 2 + b : ℝ) : ℂ)) =
        Real.log (1 + ‖a‖ ^ 2 / b) ∧
      ∃ (A Ξ : Matrix (Fin 2) (Fin 2) ℂ) (b_vec x₀ : Fin 2 → ℂ),
        A.PosSemidef ∧ Ξ.PosSemidef ∧
          ((star x₀ ⬝ᵥ x₀).re ≤ 1 ∧ (star x₀ ⬝ᵥ (Ξ *ᵥ x₀)).re ≤ 2) ∧
          IsMaxOn (hermitianQuadraticObj A b_vec)
            {x : Fin 2 → ℂ | (star x ⬝ᵥ x).re ≤ 1 ∧ (star x ⬝ᵥ (Ξ *ᵥ x)).re ≤ 2} x₀ := by
  let Ξ0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]
  have hΞ0 : Ξ0.PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i
    · exact Complex.nonneg_iff.mpr ⟨zero_le_one, rfl⟩
    · exact Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩
  have hfeas01 : (star (![1, 0] : Fin 2 → ℂ) ⬝ᵥ ![1, 0]).re ≤ 1 := by
    norm_num [dotProduct, Fin.sum_univ_two]
  have hfeas02 : (star (![1, 0] : Fin 2 → ℂ) ⬝ᵥ (Ξ0 *ᵥ ![1, 0])).re ≤ 2 := by
    norm_num [Ξ0, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  refine ⟨1 + Complex.I, 1, one_pos, fpSumRateTerm_opt_eq (1 + Complex.I) one_pos,
    1, Ξ0, ![2, 0], ![1, 0], Matrix.PosSemidef.one, hΞ0, ⟨hfeas01, hfeas02⟩, ?_⟩
  refine (isMaxOn_hermitianQuadraticObj_of_kkt Matrix.PosSemidef.one hΞ0
    (lam1 := 1) (lam2 := 0) (P₁ := 1) (P₂ := 2) zero_le_one le_rfl hfeas01 hfeas02
    ?_ ?_ ?_).2
  · ext i
    (fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]); norm_num
  · norm_num [dotProduct, Fin.sum_univ_two]
  · norm_num

end Optimization
