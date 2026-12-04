module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lagrangian Dual Transform, Complex Quadratic Transform, and Unit-Circle Phase Alignment

Foundational variational majorization-minimization transforms for sum-of-logarithmic-ratios and
sum-of-complex-quadratic-ratios fractional programs, together with unit-circle linear phase
alignment over continuous and `M`-ary PSK phase constellations:

1. **Lagrangian dual transform**: `PaperLib.Optimization.lagrangianDualTerm`,
   `PaperLib.Optimization.lagrangianDualSum`, the concave variational upper bound
   `lagrangianDualTerm r η ≤ Real.log (1 + r)` on `0 ≤ r`, `-1 < η`, and exact tightness
   characterization `η = r`.
2. **Complex quadratic transform**: `PaperLib.Optimization.complexQuadraticTerm`,
   `PaperLib.Optimization.optComplexQuadraticAux`, `PaperLib.Optimization.complexQuadraticSum`,
   completing-the-square remainder identity `complexQuadraticTerm_eq_sub_sq`, upper bound
   `complexQuadraticTerm_le`, and exact attainment at `optComplexQuadraticAux w d z`.
3. **Unit-circle linear phase alignment**: `PaperLib.Optimization.unitCircleLinearObj`, exact
   cosine identity `unitCircleLinearObj_eq_two_mul_norm_mul_cos`, continuous global maximum at
   `Complex.arg a`, and existence of optimal quantized phase shifts on `M`-ary PSK grids
   `PaperLib.Optimization.discretePskAngle`.

## Main declarations

- **Lagrangian dual transform**: `PaperLib.Optimization.lagrangianDualTerm`,
  `PaperLib.Optimization.lagrangianDualSum`, `PaperLib.Optimization.lagrangianDualTerm_le_log`,
  `PaperLib.Optimization.lagrangianDualTerm_eq_log_iff`,
  `PaperLib.Optimization.lagrangianDualTerm_self`,
  `PaperLib.Optimization.lagrangianDualSum_le_sum_log`,
  `PaperLib.Optimization.lagrangianDualSum_eq_sum_log_iff`.
- **Complex quadratic transform**: `PaperLib.Optimization.complexQuadraticTerm`,
  `PaperLib.Optimization.optComplexQuadraticAux`,
  `PaperLib.Optimization.complexQuadraticTerm_eq_sub_sq`,
  `PaperLib.Optimization.complexQuadraticTerm_le`,
  `PaperLib.Optimization.complexQuadraticTerm_eq_iff`,
  `PaperLib.Optimization.complexQuadraticTerm_opt`, `PaperLib.Optimization.complexQuadraticSum`,
  `PaperLib.Optimization.complexQuadraticSum_le`,
  `PaperLib.Optimization.complexQuadraticSum_eq_iff`.
- **Unit-circle phase alignment**: `PaperLib.Optimization.unitCircleLinearObj`,
  `PaperLib.Optimization.unitCircleLinearObj_le`, `PaperLib.Optimization.unitCircleLinearObj_arg`,
  `PaperLib.Optimization.unitCircleLinearObj_eq_two_mul_norm_mul_cos`,
  `PaperLib.Optimization.unitCircleLinearObj_eq_two_mul_norm_iff`,
  `PaperLib.Optimization.discretePskAngle`, `PaperLib.Optimization.exists_opt_discretePskAngle`.
-/

public section

namespace PaperLib.Optimization

/-! ### 1. Lagrangian dual transform for logarithmic ratios -/

section LagrangianDual

/-- Scalar Lagrangian dual surrogate
`Real.log (1 + η) - η + (1 + η) * (r / (1 + r))` for `Real.log (1 + r)` with auxiliary variable
`η > -1`. -/
noncomputable def lagrangianDualTerm (r η : ℝ) : ℝ :=
  Real.log (1 + η) - η + (1 + η) * (r / (1 + r))

lemma lagrangianDualTerm_def :
    lagrangianDualTerm = fun r η : ℝ ↦ Real.log (1 + η) - η + (1 + η) * (r / (1 + r)) := by rfl

@[simp, grind =] lemma lagrangianDualTerm_apply (r η : ℝ) :
    lagrangianDualTerm r η = Real.log (1 + η) - η + (1 + η) * (r / (1 + r)) := by rfl

/-- Evaluation of `PaperLib.Optimization.lagrangianDualTerm` at `η = r` recovers `Real.log (1 + r)`
whenever `-1 < r`. -/
theorem lagrangianDualTerm_self {r : ℝ} (hr : -1 < r) :
    lagrangianDualTerm r r = Real.log (1 + r) := by
  have hr1 : 1 + r ≠ 0 := by linarith
  rw [lagrangianDualTerm_apply]
  field_simp [hr1]
  ring

/-- **Lagrangian dual transform upper bound**: for `0 ≤ r` and `-1 < η`,
`lagrangianDualTerm r η ≤ Real.log (1 + r)`. -/
theorem lagrangianDualTerm_le_log {r η : ℝ} (hr : 0 ≤ r) (hη : -1 < η) :
    lagrangianDualTerm r η ≤ Real.log (1 + r) := by
  have hr1 : 0 < 1 + r := by linarith
  have hη1 : 0 < 1 + η := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hη1 hr1)
  rw [Real.log_div hη1.ne' hr1.ne'] at hlog
  rw [lagrangianDualTerm_apply]
  have halg : (1 + η) / (1 + r) - 1 - η + (1 + η) * (r / (1 + r)) = 0 := by
    field_simp [hr1.ne']
    ring
  linarith

/-- **Lagrangian dual transform tightness**: for `0 ≤ r` and `-1 < η`, equality
`lagrangianDualTerm r η = Real.log (1 + r)` holds if and only if `η = r`. -/
theorem lagrangianDualTerm_eq_log_iff {r η : ℝ} (hr : 0 ≤ r) (hη : -1 < η) :
    lagrangianDualTerm r η = Real.log (1 + r) ↔ η = r := by
  constructor
  · intro heq
    have hr1 : 0 < 1 + r := by linarith
    have hη1 : 0 < 1 + η := by linarith
    have hpos : 0 < (1 + η) / (1 + r) := div_pos hη1 hr1
    have halg : (1 + η) / (1 + r) - 1 - η + (1 + η) * (r / (1 + r)) = 0 := by
      field_simp [hr1.ne']
      ring
    rw [lagrangianDualTerm_apply] at heq
    have hlog_eq : Real.log ((1 + η) / (1 + r)) = (1 + η) / (1 + r) - 1 := by
      rw [Real.log_div hη1.ne' hr1.ne']
      linarith
    have hdiv_one : (1 + η) / (1 + r) = 1 := by
      by_contra hne
      linarith [Real.log_lt_sub_one_of_pos hpos hne]
    rw [div_eq_one_iff_eq hr1.ne'] at hdiv_one
    linarith
  · rintro rfl
    exact lagrangianDualTerm_self (by linarith)

/-- Weighted finite-sum Lagrangian dual surrogate `∑ i, w i * lagrangianDualTerm (r i) (η i)`
over a `Fintype` index set `ι`. -/
noncomputable def lagrangianDualSum {ι : Type*} [Fintype ι] (w r η : ι → ℝ) : ℝ :=
  ∑ i, w i * lagrangianDualTerm (r i) (η i)

lemma lagrangianDualSum_def {ι : Type*} [Fintype ι] :
    lagrangianDualSum (ι := ι) =
      fun w r η ↦ ∑ i, w i * lagrangianDualTerm (r i) (η i) := by rfl

@[simp, grind =] lemma lagrangianDualSum_apply {ι : Type*} [Fintype ι] (w r η : ι → ℝ) :
    lagrangianDualSum w r η = ∑ i, w i * lagrangianDualTerm (r i) (η i) := by rfl

/-- Weighted sum Lagrangian dual upper bound
`lagrangianDualSum w r η ≤ ∑ i, w i * Real.log (1 + r i)` for nonnegative weights `w i` and
ratios `r i ≥ 0`, `η i > -1`. -/
theorem lagrangianDualSum_le_sum_log {ι : Type*} [Fintype ι] (w r η : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i) (hη : ∀ i, -1 < η i) :
    lagrangianDualSum w r η ≤ ∑ i, w i * Real.log (1 + r i) := by
  rw [lagrangianDualSum_apply]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (lagrangianDualTerm_le_log (hr i) (hη i)) (hw i)

/-- Equality characterization for `PaperLib.Optimization.lagrangianDualSum` under strictly positive
weights `w i > 0`. -/
theorem lagrangianDualSum_eq_sum_log_iff {ι : Type*} [Fintype ι] (w r η : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hr : ∀ i, 0 ≤ r i) (hη : ∀ i, -1 < η i) :
    lagrangianDualSum w r η = ∑ i, w i * Real.log (1 + r i) ↔ η = r := by
  rw [lagrangianDualSum_apply, Finset.sum_eq_sum_iff_of_le (fun i _ ↦
    mul_le_mul_of_nonneg_left (lagrangianDualTerm_le_log (hr i) (hη i)) (hw i).le)]
  constructor
  · intro h
    funext i
    have hi := mul_left_cancel₀ (hw i).ne' (h i (Finset.mem_univ i))
    exact (lagrangianDualTerm_eq_log_iff (hr i) (hη i)).mp hi
  · rintro rfl i _
    rw [lagrangianDualTerm_self (by linarith [hr i])]

end LagrangianDual

/-! ### 2. Complex quadratic transform for fractional ratios -/

section ComplexQuadratic

/-- Scalar complex quadratic transform surrogate
`-(‖γ‖ ^ 2 * (‖z‖ ^ 2 + d)) + 2 * ((star γ * (Real.sqrt w : ℂ) * z).re)` for the ratio
`w * ‖z‖ ^ 2 / (‖z‖ ^ 2 + d)`. -/
noncomputable def complexQuadraticTerm (w d : ℝ) (z γ : ℂ) : ℝ :=
  -(‖γ‖ ^ 2 * (‖z‖ ^ 2 + d)) + 2 * ((star γ * (Real.sqrt w : ℂ) * z).re)

lemma complexQuadraticTerm_def :
    complexQuadraticTerm = fun (w d : ℝ) (z γ : ℂ) ↦
      -(‖γ‖ ^ 2 * (‖z‖ ^ 2 + d)) + 2 * ((star γ * (Real.sqrt w : ℂ) * z).re) := by rfl

@[simp, grind =] lemma complexQuadraticTerm_apply (w d : ℝ) (z γ : ℂ) :
    complexQuadraticTerm w d z γ =
      -(‖γ‖ ^ 2 * (‖z‖ ^ 2 + d)) + 2 * ((star γ * (Real.sqrt w : ℂ) * z).re) := by rfl

/-- Closed-form optimal complex auxiliary variable
`((Real.sqrt w : ℂ) * z) / ((‖z‖ ^ 2 + d : ℝ) : ℂ)` maximizing
`PaperLib.Optimization.complexQuadraticTerm w d z`. -/
noncomputable def optComplexQuadraticAux (w d : ℝ) (z : ℂ) : ℂ :=
  ((Real.sqrt w : ℂ) * z) / ((‖z‖ ^ 2 + d : ℝ) : ℂ)

lemma optComplexQuadraticAux_def :
    optComplexQuadraticAux = fun (w d : ℝ) (z : ℂ) ↦
      ((Real.sqrt w : ℂ) * z) / ((‖z‖ ^ 2 + d : ℝ) : ℂ) := by rfl

@[simp, grind =] lemma optComplexQuadraticAux_apply (w d : ℝ) (z : ℂ) :
    optComplexQuadraticAux w d z = ((Real.sqrt w : ℂ) * z) / ((‖z‖ ^ 2 + d : ℝ) : ℂ) := by rfl

/-- Completing-the-square identity expressing `PaperLib.Optimization.complexQuadraticTerm w d z γ`
as the ratio `w * ‖z‖ ^ 2 / (‖z‖ ^ 2 + d)` minus
`(‖z‖ ^ 2 + d) * ‖γ - optComplexQuadraticAux w d z‖ ^ 2` whenever `0 ≤ w` and `‖z‖ ^ 2 + d ≠ 0`. -/
theorem complexQuadraticTerm_eq_sub_sq {w d : ℝ} (hw : 0 ≤ w) (z γ : ℂ)
    (hd : ‖z‖ ^ 2 + d ≠ 0) :
    complexQuadraticTerm w d z γ =
      w * ‖z‖ ^ 2 / (‖z‖ ^ 2 + d) - (‖z‖ ^ 2 + d) * ‖γ - optComplexQuadraticAux w d z‖ ^ 2 := by
  set D : ℝ := ‖z‖ ^ 2 + d
  set γ₀ : ℂ := optComplexQuadraticAux w d z
  have hnorm_sub : ‖γ - γ₀‖ ^ 2 = ‖γ‖ ^ 2 - 2 * (star γ * γ₀).re + ‖γ₀‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    have hre : (γ * starRingEnd ℂ γ₀).re = (star γ * γ₀).re := by
      rw [← Complex.conj_re]
      congr 1
      simp [mul_comm]
    linarith
  have hre₀ : (star γ * γ₀).re = (star γ * (Real.sqrt w : ℂ) * z).re / D := by
    have hmul : star γ * γ₀ = (star γ * (Real.sqrt w : ℂ) * z) / (D : ℂ) := by
      simp only [γ₀, optComplexQuadraticAux_apply]
      ring
    rw [hmul, Complex.div_ofReal_re]
  have hnorm₀ : ‖γ₀‖ ^ 2 = w * ‖z‖ ^ 2 / D ^ 2 := by
    simp only [γ₀, optComplexQuadraticAux_apply, norm_div, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, div_pow, mul_pow, sq_abs, Real.sq_sqrt hw]
    rfl
  rw [hnorm_sub, hre₀, hnorm₀, complexQuadraticTerm_apply]
  dsimp only [D]
  generalize hx : ‖z‖ ^ 2 + d = x at hd ⊢
  have hx_ne : x ≠ 0 := hx ▸ hd
  field_simp [hx_ne]
  ring

/-- Evaluation of `PaperLib.Optimization.complexQuadraticTerm` at
`PaperLib.Optimization.optComplexQuadraticAux` equals `w * ‖z‖ ^ 2 / (‖z‖ ^ 2 + d)` when `0 ≤ w`
and `‖z‖ ^ 2 + d ≠ 0`. -/
theorem complexQuadraticTerm_opt {w d : ℝ} (hw : 0 ≤ w) (z : ℂ) (hd : ‖z‖ ^ 2 + d ≠ 0) :
    complexQuadraticTerm w d z (optComplexQuadraticAux w d z) = w * ‖z‖ ^ 2 / (‖z‖ ^ 2 + d) := by
  rw [complexQuadraticTerm_eq_sub_sq hw z _ hd, sub_self, norm_zero]
  ring

/-- **Complex quadratic transform upper bound**: for `0 ≤ w` and `0 < ‖z‖ ^ 2 + d`,
`complexQuadraticTerm w d z γ ≤ w * ‖z‖ ^ 2 / (‖z‖ ^ 2 + d)`. -/
theorem complexQuadraticTerm_le {w d : ℝ} (hw : 0 ≤ w) (z γ : ℂ) (hd : 0 < ‖z‖ ^ 2 + d) :
    complexQuadraticTerm w d z γ ≤ w * ‖z‖ ^ 2 / (‖z‖ ^ 2 + d) := by
  rw [complexQuadraticTerm_eq_sub_sq hw z γ hd.ne']
  have hnonneg : 0 ≤ (‖z‖ ^ 2 + d) * ‖γ - optComplexQuadraticAux w d z‖ ^ 2 := by positivity
  linarith

/-- **Complex quadratic transform tightness**: for `0 ≤ w` and `0 < ‖z‖ ^ 2 + d`, equality
`complexQuadraticTerm w d z γ = w * ‖z‖ ^ 2 / (‖z‖ ^ 2 + d)` holds if and only if
`γ = optComplexQuadraticAux w d z`. -/
theorem complexQuadraticTerm_eq_iff {w d : ℝ} (hw : 0 ≤ w) (z γ : ℂ) (hd : 0 < ‖z‖ ^ 2 + d) :
    complexQuadraticTerm w d z γ = w * ‖z‖ ^ 2 / (‖z‖ ^ 2 + d) ↔
      γ = optComplexQuadraticAux w d z := by
  rw [complexQuadraticTerm_eq_sub_sq hw z γ hd.ne', sub_eq_self, mul_eq_zero, sq_eq_zero_iff,
    norm_eq_zero, sub_eq_zero]
  simp [hd.ne']

/-- Finite-sum complex quadratic transform objective
`∑ i, complexQuadraticTerm (w i) (d i) (z i) (γ i)` over a `Fintype` index set `ι`. -/
noncomputable def complexQuadraticSum {ι : Type*} [Fintype ι] (w d : ι → ℝ) (z γ : ι → ℂ) : ℝ :=
  ∑ i, complexQuadraticTerm (w i) (d i) (z i) (γ i)

lemma complexQuadraticSum_def {ι : Type*} [Fintype ι] :
    complexQuadraticSum (ι := ι) =
      fun w d z γ ↦ ∑ i, complexQuadraticTerm (w i) (d i) (z i) (γ i) := by rfl

@[simp, grind =] lemma complexQuadraticSum_apply {ι : Type*} [Fintype ι]
    (w d : ι → ℝ) (z γ : ι → ℂ) :
    complexQuadraticSum w d z γ = ∑ i, complexQuadraticTerm (w i) (d i) (z i) (γ i) := by rfl

/-- Sum-of-ratios complex quadratic transform upper bound
`complexQuadraticSum w d z γ ≤ ∑ i, w i * ‖z i‖ ^ 2 / (‖z i‖ ^ 2 + d i)`. -/
theorem complexQuadraticSum_le {ι : Type*} [Fintype ι] (w d : ι → ℝ) (z γ : ι → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, 0 < ‖z i‖ ^ 2 + d i) :
    complexQuadraticSum w d z γ ≤ ∑ i, w i * ‖z i‖ ^ 2 / (‖z i‖ ^ 2 + d i) := by
  rw [complexQuadraticSum_apply]
  exact Finset.sum_le_sum fun i _ ↦ complexQuadraticTerm_le (hw i) (z i) (γ i) (hd i)

/-- Equality characterization for `PaperLib.Optimization.complexQuadraticSum`. -/
theorem complexQuadraticSum_eq_iff {ι : Type*} [Fintype ι] (w d : ι → ℝ) (z γ : ι → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, 0 < ‖z i‖ ^ 2 + d i) :
    complexQuadraticSum w d z γ = ∑ i, w i * ‖z i‖ ^ 2 / (‖z i‖ ^ 2 + d i) ↔
      γ = fun i ↦ optComplexQuadraticAux (w i) (d i) (z i) := by
  rw [complexQuadraticSum_apply, Finset.sum_eq_sum_iff_of_le (fun i _ ↦
    complexQuadraticTerm_le (hw i) (z i) (γ i) (hd i))]
  constructor
  · intro h
    funext i
    exact (complexQuadraticTerm_eq_iff (hw i) (z i) (γ i) (hd i)).mp (h i (Finset.mem_univ i))
  · rintro rfl i _
    exact complexQuadraticTerm_opt (hw i) (z i) (hd i).ne'

end ComplexQuadratic

/-! ### 3. Unit-circle linear phase alignment and discrete PSK grids -/

section UnitCirclePhase

/-- Linear phase alignment objective `2 * ((star (Complex.exp (Complex.I * (θ : ℂ))) * a).re)`
for a unimodular phasor `exp(i θ)` and complex target `a : ℂ`. -/
noncomputable def unitCircleLinearObj (a : ℂ) (θ : ℝ) : ℝ :=
  2 * ((star (Complex.exp (Complex.I * (θ : ℂ))) * a).re)

lemma unitCircleLinearObj_def :
    unitCircleLinearObj = fun (a : ℂ) (θ : ℝ) ↦
      2 * ((star (Complex.exp (Complex.I * (θ : ℂ))) * a).re) := by rfl

@[simp, grind =] lemma unitCircleLinearObj_apply (a : ℂ) (θ : ℝ) :
    unitCircleLinearObj a θ = 2 * ((star (Complex.exp (Complex.I * (θ : ℂ))) * a).re) := by rfl

/-- Exact polar decomposition identity
`unitCircleLinearObj a θ = 2 * ‖a‖ * Real.cos (θ - Complex.arg a)`. -/
theorem unitCircleLinearObj_eq_two_mul_norm_mul_cos (a : ℂ) (θ : ℝ) :
    unitCircleLinearObj a θ = 2 * ‖a‖ * Real.cos (θ - Complex.arg a) := by
  rw [unitCircleLinearObj_apply]
  have hpolar : (‖a‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg a : ℂ)) = a := by
    simpa [mul_comm] using Complex.norm_mul_exp_arg_mul_I a
  have hconj : star (Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (-(Complex.I * (θ : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp
  calc
    2 * ((star (Complex.exp (Complex.I * (θ : ℂ))) * a).re)
      = 2 * ((Complex.exp (-(Complex.I * (θ : ℂ))) *
          ((‖a‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg a : ℂ)))).re) := by
        rw [hconj, hpolar]
    _ = 2 * (((‖a‖ : ℂ) * Complex.exp (((Complex.arg a - θ : ℝ) : ℂ) * Complex.I)).re) := by
        congr 2
        rw [← mul_left_comm, ← Complex.exp_add]
        congr 2
        push_cast
        ring
    _ = 2 * (‖a‖ * Real.cos (Complex.arg a - θ)) := by
        rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    _ = 2 * ‖a‖ * Real.cos (θ - Complex.arg a) := by
        rw [← Real.cos_neg, neg_sub]
        ring

/-- Upper bound `unitCircleLinearObj a θ ≤ 2 * ‖a‖` for any angle `θ : ℝ`. -/
theorem unitCircleLinearObj_le (a : ℂ) (θ : ℝ) :
    unitCircleLinearObj a θ ≤ 2 * ‖a‖ := by
  rw [unitCircleLinearObj_eq_two_mul_norm_mul_cos]
  have hcos : Real.cos (θ - Complex.arg a) ≤ 1 := Real.cos_le_one _
  nlinarith [norm_nonneg a]

/-- Evaluation at `θ = Complex.arg a` attains the global upper bound `2 * ‖a‖`. -/
theorem unitCircleLinearObj_arg (a : ℂ) :
    unitCircleLinearObj a (Complex.arg a) = 2 * ‖a‖ := by
  rw [unitCircleLinearObj_eq_two_mul_norm_mul_cos, sub_self, Real.cos_zero, mul_one]

/-- For nonzero `a : ℂ`, `unitCircleLinearObj a θ = 2 * ‖a‖` holds if and only if
`Real.cos (θ - Complex.arg a) = 1`. -/
theorem unitCircleLinearObj_eq_two_mul_norm_iff {a : ℂ} (ha : a ≠ 0) (θ : ℝ) :
    unitCircleLinearObj a θ = 2 * ‖a‖ ↔ Real.cos (θ - Complex.arg a) = 1 := by
  rw [unitCircleLinearObj_eq_two_mul_norm_mul_cos]
  have hnorm : 2 * ‖a‖ ≠ 0 := by
    have : 0 < ‖a‖ := norm_pos_iff.mpr ha
    linarith
  constructor
  · intro h
    exact mul_left_cancel₀ hnorm (by simpa using h)
  · intro h
    rw [h, mul_one]

/-- Uniform `b`-bit PSK constellation angle `2 * π * m / 2 ^ b` for `m : Fin (2 ^ b)`. -/
noncomputable def discretePskAngle (b : ℕ) (m : Fin (2 ^ b)) : ℝ :=
  2 * Real.pi * (m : ℝ) / ((2 ^ b : ℕ) : ℝ)

lemma discretePskAngle_def (b : ℕ) :
    discretePskAngle b =
      fun m : Fin (2 ^ b) ↦ 2 * Real.pi * (m : ℝ) / ((2 ^ b : ℕ) : ℝ) := by rfl

@[simp, grind =] lemma discretePskAngle_apply (b : ℕ) (m : Fin (2 ^ b)) :
    discretePskAngle b m = 2 * Real.pi * (m : ℝ) / ((2 ^ b : ℕ) : ℝ) := by rfl

/-- Existence of an optimal discrete `b`-bit PSK phase index maximizing
`PaperLib.Optimization.unitCircleLinearObj a (discretePskAngle b m)`. -/
theorem exists_opt_discretePskAngle (a : ℂ) (b : ℕ) :
    ∃ m₀ : Fin (2 ^ b), ∀ m : Fin (2 ^ b),
      unitCircleLinearObj a (discretePskAngle b m) ≤
        unitCircleLinearObj a (discretePskAngle b m₀) := by
  have hne : (Finset.univ : Finset (Fin (2 ^ b))).Nonempty := Finset.univ_nonempty
  obtain ⟨m₀, _, hm₀⟩ :=
    Finset.exists_max_image Finset.univ (fun m : Fin (2 ^ b) ↦
      unitCircleLinearObj a (discretePskAngle b m)) hne
  exact ⟨m₀, fun m ↦ hm₀ m (Finset.mem_univ m)⟩

end UnitCirclePhase

end PaperLib.Optimization
