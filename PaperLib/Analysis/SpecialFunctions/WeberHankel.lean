module

public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK

/-!
# Complex Weber–Bessel Functions, Hankel Functions, Circuit Monodromy, and Stokes Factorization

Complex-order, complex-argument theory of Weber's `Complex.besselYNonInt` and Hankel's
`Complex.hankelH1NonInt`, `Complex.hankelH2NonInt` (direct quotient definitions for non-integer
orders `sin (π * ν) ≠ 0`, totalized by `0` when `sin (π * ν) = 0`), building on `Complex.besselJ`,
`Complex.besselI`, and `Complex.besselK`: inversions, order reflection, holomorphy, differential
recurrences, Bessel's ODE, Lommel Wronskians and linear independence on `Complex.slitPlane`,
circuit monodromy matrices, universal-cover sheets, Stokes factorization `M_2 = -(S_L * S_U)`,
Macdonald's `J_ν(i z)` / `H_ν^{(1)}(i z)` bridge, and half-integer closed forms and witnesses.

## Main declarations

* `Complex.besselYNonInt`, `Complex.hankelH1NonInt`, `Complex.hankelH2NonInt`,
  `Complex.hankelH1NonInt_eq`, `Complex.hankelH2NonInt_eq`,
  `Complex.besselJ_eq_hankelH1NonInt_add_hankelH2NonInt`,
  `Complex.besselYNonInt_eq_hankelH1NonInt_sub_hankelH2NonInt`,
  `Complex.hankelH1NonInt_neg_order`, `Complex.hankelH2NonInt_neg_order`,
  `Complex.analyticAt_besselYNonInt/hankelH1NonInt/hankelH2NonInt`.
* `Complex.deriv_besselJ_sub_div_mul`, `Complex.deriv_besselJ_add_div_mul`,
  `Complex.hasDerivAt_besselYNonInt/hankelH1NonInt/hankelH2NonInt`,
  `Complex.deriv_besselYNonInt/hankelH1NonInt/hankelH2NonInt_*`,
  `Complex.sq_mul_deriv_deriv_besselYNonInt/hankelH1NonInt/hankelH2NonInt_add`.
* `Complex.wronskian_besselJ_neg`, `Complex.wronskian_besselJ_besselYNonInt`,
  `Complex.wronskian_hankelH1NonInt_hankelH2NonInt`, `Complex.linearIndependent_besselJ_neg`,
  `Complex.linearIndependent_besselJ_besselYNonInt`,
  `Complex.linearIndependent_hankelH1NonInt_hankelH2NonInt`.
* `Complex.hankelCircuitMatrix` (`zero`, `one`, `neg_one`, `two`, `add`, `det`),
  `Complex.besselJSheet`, `Complex.hankelH1Sheet`, `Complex.hankelH2Sheet`,
  `Complex.hankelSheet_vec_eq_mulVec`, `Complex.besselJSheet_eq_besselJ_mul_exp`,
  `Complex.hankelStokesMatrix`, `Complex.hankelStokesUpper`, `Complex.hankelStokesLower`,
  `Complex.hankelStokesMatrix_add_one`, `Complex.hankelCircuitMatrix_two_eq_stokes`.
* `Complex.besselI_eq_cpow_neg_mul_besselJ`, `Complex.besselK_eq_besselJ_mul_I`,
  `Complex.besselK_eq_hankelH1NonInt_mul_I`, `Complex.besselYNonInt_one_half`,
  `Complex.hankelH1NonInt_one_half_ofReal`, `Complex.hankelH2NonInt_one_half_ofReal`,
  `Complex.hankelH1NonInt_one_half_one_ne_zero`, `Complex.hankelStokesMatrix_one_half`,
  `Complex.hankelStokesMatrix_one_fourth_ne_one`.
-/

public section

noncomputable section

open Filter Set
open scoped Nat Topology Real Matrix

namespace Complex

private lemma exp_I_mul_eq (w : ℂ) : exp (I * w) = cos w + I * sin w := by
  rw [mul_comm I w, exp_mul_I, mul_comm (sin w) I]

private lemma exp_neg_I_mul_eq (w : ℂ) : exp (-I * w) = cos w - I * sin w := by
  rw [show -I * w = (-w) * I by ring, exp_mul_I, cos_neg, sin_neg]; ring

private lemma two_mul_I_mul_sin (w : ℂ) : 2 * I * sin w = exp (I * w) - exp (-I * w) := by
  rw [exp_I_mul_eq, exp_neg_I_mul_eq]; ring

private lemma sin_pi_mul_add_one (ν : ℂ) : sin ((π : ℂ) * (ν + 1)) = -sin ((π : ℂ) * ν) := by
  rw [mul_add, mul_one, sin_add_pi]

private lemma cos_pi_mul_add_one (ν : ℂ) : cos ((π : ℂ) * (ν + 1)) = -cos ((π : ℂ) * ν) := by
  rw [mul_add, mul_one, cos_add_pi]

private lemma sin_pi_mul_neg (ν : ℂ) : sin ((π : ℂ) * (-ν)) = -sin ((π : ℂ) * ν) := by
  rw [mul_neg, sin_neg]

/-! ### Section 1: Definitions, Algebraic Inversions, Order Reflection, and Holomorphy -/

/-- Non-integer Weber Bessel formula
`Y_ν(z) = (cos (π * ν) * J_ν(z) - J_{-ν}(z)) / sin (π * ν)` (totalized by `0` when
`sin (π * ν) = 0`). -/
@[pp_nodot] def besselYNonInt (ν z : ℂ) : ℂ :=
  (cos ((π : ℂ) * ν) * besselJ ν z - besselJ (-ν) z) / sin ((π : ℂ) * ν)

/-- Unfolding formula for `Complex.besselYNonInt`. -/
theorem besselYNonInt_def (ν z : ℂ) :
    besselYNonInt ν z =
      (cos ((π : ℂ) * ν) * besselJ ν z - besselJ (-ν) z) / sin ((π : ℂ) * ν) := by rfl

/-- Non-integer Hankel function of the first kind
`H_ν^{(1)}(z) = J_ν(z) + I * besselYNonInt ν z`. -/
@[pp_nodot] def hankelH1NonInt (ν z : ℂ) : ℂ := besselJ ν z + I * besselYNonInt ν z

/-- Unfolding formula for `Complex.hankelH1NonInt`. -/
theorem hankelH1NonInt_def (ν z : ℂ) :
    hankelH1NonInt ν z = besselJ ν z + I * besselYNonInt ν z := by rfl

/-- Non-integer Hankel function of the second kind
`H_ν^{(2)}(z) = J_ν(z) - I * besselYNonInt ν z`. -/
@[pp_nodot] def hankelH2NonInt (ν z : ℂ) : ℂ := besselJ ν z - I * besselYNonInt ν z

/-- Unfolding formula for `Complex.hankelH2NonInt`. -/
theorem hankelH2NonInt_def (ν z : ℂ) :
    hankelH2NonInt ν z = besselJ ν z - I * besselYNonInt ν z := by rfl

/-- Explicit `J_ν, J_{-ν}` representation of `Complex.hankelH1NonInt` for `sin (π * ν) ≠ 0`. -/
theorem hankelH1NonInt_eq {ν : ℂ} (hν : sin ((π : ℂ) * ν) ≠ 0) (z : ℂ) :
    hankelH1NonInt ν z =
      (besselJ (-ν) z - exp (-I * (π : ℂ) * ν) * besselJ ν z) / (I * sin ((π : ℂ) * ν)) := by
  rw [hankelH1NonInt_def, besselYNonInt_def, show -I * (π : ℂ) * ν = -I * ((π : ℂ) * ν) by ring,
    exp_neg_I_mul_eq]; field_simp [hν, I_ne_zero]
  linear_combination (cos ((π : ℂ) * ν) * besselJ ν z - besselJ (-ν) z) * I_sq

/-- Explicit `J_ν, J_{-ν}` representation of `Complex.hankelH2NonInt` for `sin (π * ν) ≠ 0`. -/
theorem hankelH2NonInt_eq {ν : ℂ} (hν : sin ((π : ℂ) * ν) ≠ 0) (z : ℂ) :
    hankelH2NonInt ν z =
      (exp (I * (π : ℂ) * ν) * besselJ ν z - besselJ (-ν) z) / (I * sin ((π : ℂ) * ν)) := by
  rw [hankelH2NonInt_def, besselYNonInt_def, show I * (π : ℂ) * ν = I * ((π : ℂ) * ν) by ring,
    exp_I_mul_eq]
  field_simp [hν, I_ne_zero]
  linear_combination -(cos ((π : ℂ) * ν) * besselJ ν z - besselJ (-ν) z) * I_sq

/-- Inversion expressing `Complex.besselJ` as `(H_ν^{(1)} + H_ν^{(2)}) / 2`. -/
theorem besselJ_eq_hankelH1NonInt_add_hankelH2NonInt (ν z : ℂ) :
    besselJ ν z = (hankelH1NonInt ν z + hankelH2NonInt ν z) / 2 := by
  rw [hankelH1NonInt_def, hankelH2NonInt_def]; ring

/-- Inversion expressing `Complex.besselYNonInt` as `(H_ν^{(1)} - H_ν^{(2)}) / (2 * I)`. -/
theorem besselYNonInt_eq_hankelH1NonInt_sub_hankelH2NonInt (ν z : ℂ) :
    besselYNonInt ν z = (hankelH1NonInt ν z - hankelH2NonInt ν z) / (2 * I) := by
  rw [hankelH1NonInt_def, hankelH2NonInt_def]; field_simp [I_ne_zero]; ring

/-- Order reflection `H_{-ν}^{(1)}(z) = exp (I * π * ν) * H_ν^{(1)}(z)` for `sin (π * ν) ≠ 0`. -/
theorem hankelH1NonInt_neg_order {ν : ℂ} (hν : sin ((π : ℂ) * ν) ≠ 0) (z : ℂ) :
    hankelH1NonInt (-ν) z = exp (I * (π : ℂ) * ν) * hankelH1NonInt ν z := by
  have hν' : sin ((π : ℂ) * (-ν)) ≠ 0 := by rw [sin_pi_mul_neg]; exact neg_ne_zero.mpr hν
  rw [hankelH1NonInt_eq hν', hankelH1NonInt_eq hν, neg_neg, sin_pi_mul_neg,
    show -I * (π : ℂ) * (-ν) = I * (π : ℂ) * ν by ring,
    show -I * (π : ℂ) * ν = -(I * (π : ℂ) * ν) by ring, exp_neg]
  field_simp [hν, I_ne_zero, exp_ne_zero]; ring

/-- Order reflection `H_{-ν}^{(2)}(z) = exp (-I * π * ν) * H_ν^{(2)}(z)` for `sin (π * ν) ≠ 0`. -/
theorem hankelH2NonInt_neg_order {ν : ℂ} (hν : sin ((π : ℂ) * ν) ≠ 0) (z : ℂ) :
    hankelH2NonInt (-ν) z = exp (-I * (π : ℂ) * ν) * hankelH2NonInt ν z := by
  have hν' : sin ((π : ℂ) * (-ν)) ≠ 0 := by rw [sin_pi_mul_neg]; exact neg_ne_zero.mpr hν
  rw [hankelH2NonInt_eq hν', hankelH2NonInt_eq hν, neg_neg, sin_pi_mul_neg,
    show I * (π : ℂ) * (-ν) = -(I * (π : ℂ) * ν) by ring,
    show -I * (π : ℂ) * ν = -(I * (π : ℂ) * ν) by ring, exp_neg]
  field_simp [hν, I_ne_zero, exp_ne_zero]; ring

/-- `Complex.besselYNonInt ν` is complex-analytic at every `z ∈ Complex.slitPlane`. -/
@[fun_prop] theorem analyticAt_besselYNonInt (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ (besselYNonInt ν) z := by
  rw [show besselYNonInt ν = fun w ↦ (cos ((π : ℂ) * ν) * besselJ ν w - besselJ (-ν) w) /
      sin ((π : ℂ) * ν) from funext (besselYNonInt_def ν)]
  exact ((analyticAt_const.mul (analyticAt_besselJ ν hz)).sub
    (analyticAt_besselJ (-ν) hz)).mul analyticAt_const

/-- `Complex.hankelH1NonInt ν` is complex-analytic at every `z ∈ Complex.slitPlane`. -/
@[fun_prop] theorem analyticAt_hankelH1NonInt (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ (hankelH1NonInt ν) z := by
  rw [show hankelH1NonInt ν = fun w ↦ besselJ ν w + I * besselYNonInt ν w
      from funext (hankelH1NonInt_def ν)]
  exact (analyticAt_besselJ ν hz).add (analyticAt_const.mul (analyticAt_besselYNonInt ν hz))

/-- `Complex.hankelH2NonInt ν` is complex-analytic at every `z ∈ Complex.slitPlane`. -/
@[fun_prop] theorem analyticAt_hankelH2NonInt (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ (hankelH2NonInt ν) z := by
  rw [show hankelH2NonInt ν = fun w ↦ besselJ ν w - I * besselYNonInt ν w
      from funext (hankelH2NonInt_def ν)]
  exact (analyticAt_besselJ ν hz).sub (analyticAt_const.mul (analyticAt_besselYNonInt ν hz))

/-! ### Section 2: Derivatives, Contiguous Recurrences, and Complex Bessel ODE -/

private lemma hasDerivAt_besselJ_eq_sub_div_mul (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselJ ν) (besselJ (ν - 1) z - ν / z * besselJ ν z) z := by
  refine (hasDerivAt_besselJ_div ν hz).congr_deriv ?_
  field_simp [slitPlane_ne_zero hz]; linear_combination two_mul_self_mul_besselJ ν z

private lemma bessel_add_div_mul {Z : ℂ → ℂ → ℂ} (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane)
    (hd : deriv (Z (ν + 1)) z = (ν + 1) / z * Z (ν + 1) z - Z (ν + 1 + 1) z)
    (hrec : 2 * (ν + 1) * Z (ν + 1) z = z * Z ((ν + 1) - 1) z + z * Z (ν + 1 + 1) z) :
    deriv (Z (ν + 1)) z + (ν + 1) / z * Z (ν + 1) z = Z ν z := by
  rw [add_sub_cancel_right] at hrec; rw [hd]; field_simp [slitPlane_ne_zero hz]
  linear_combination hrec

/-- Differential raising recurrence `J_ν'(z) - (ν / z) * J_ν(z) = -J_{ν + 1}(z)` on `slitPlane`. -/
theorem deriv_besselJ_sub_div_mul (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselJ ν) z - ν / z * besselJ ν z = -besselJ (ν + 1) z := by
  rw [deriv_besselJ ν hz]; ring

/-- Differential lowering recurrence `J_{ν + 1}'(z) + ((ν + 1) / z) * J_{ν + 1}(z) = J_ν(z)`. -/
theorem deriv_besselJ_add_div_mul (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselJ (ν + 1)) z + (ν + 1) / z * besselJ (ν + 1) z = besselJ ν z :=
  bessel_add_div_mul ν hz (deriv_besselJ (ν + 1) hz) (two_mul_self_mul_besselJ (ν + 1) z)

/-- Contiguous three-term recurrence `2 ν Y_ν(z) = z Y_{ν - 1}(z) + z Y_{ν + 1}(z)`. -/
theorem two_mul_self_mul_besselYNonInt (ν z : ℂ) :
    2 * ν * besselYNonInt ν z = z * besselYNonInt (ν - 1) z + z * besselYNonInt (ν + 1) z := by
  rw [besselYNonInt_def, besselYNonInt_def, besselYNonInt_def, mul_sub, mul_one, sin_sub_pi,
    cos_sub_pi, sin_pi_mul_add_one, cos_pi_mul_add_one, show -(ν - 1) = -ν + 1 by ring,
    show -(ν + 1) = -ν - 1 by ring]; simp only [div_neg]
  linear_combination (cos ((π : ℂ) * ν) / sin ((π : ℂ) * ν)) * two_mul_self_mul_besselJ ν z +
    (1 / sin ((π : ℂ) * ν)) * two_mul_self_mul_besselJ (-ν) z

/-- Contiguous recurrence `2 ν H_ν^{(1)}(z) = z H_{ν - 1}^{(1)}(z) + z H_{ν + 1}^{(1)}(z)`. -/
theorem two_mul_self_mul_hankelH1NonInt (ν z : ℂ) :
    2 * ν * hankelH1NonInt ν z =
      z * hankelH1NonInt (ν - 1) z + z * hankelH1NonInt (ν + 1) z := by
  simp only [hankelH1NonInt_def]
  linear_combination two_mul_self_mul_besselJ ν z + I * two_mul_self_mul_besselYNonInt ν z

/-- Contiguous recurrence `2 ν H_ν^{(2)}(z) = z H_{ν - 1}^{(2)}(z) + z H_{ν + 1}^{(2)}(z)`. -/
theorem two_mul_self_mul_hankelH2NonInt (ν z : ℂ) :
    2 * ν * hankelH2NonInt ν z =
      z * hankelH2NonInt (ν - 1) z + z * hankelH2NonInt (ν + 1) z := by
  simp only [hankelH2NonInt_def]
  linear_combination two_mul_self_mul_besselJ ν z - I * two_mul_self_mul_besselYNonInt ν z

/-- Derivative `Y_ν'(z) = (ν / z) Y_ν(z) - Y_{ν + 1}(z)` on `Complex.slitPlane`. -/
theorem hasDerivAt_besselYNonInt (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselYNonInt ν) (ν / z * besselYNonInt ν z - besselYNonInt (ν + 1) z) z := by
  have hfun : besselYNonInt ν = fun w ↦ (cos ((π : ℂ) * ν) * besselJ ν w - besselJ (-ν) w) /
      sin ((π : ℂ) * ν) := funext (besselYNonInt_def ν)
  rw [hfun]
  refine ((((hasDerivAt_besselJ ν hz).const_mul (cos ((π : ℂ) * ν))).sub
    (hasDerivAt_besselJ_eq_sub_div_mul (-ν) hz)).div_const (sin ((π : ℂ) * ν))).congr_deriv ?_
  rw [← hfun, besselYNonInt_def, besselYNonInt_def, sin_pi_mul_add_one, cos_pi_mul_add_one,
    show -(ν + 1) = -ν - 1 by ring]; simp only [div_neg]; ring

/-- Derivative `H_ν^{(1)}'(z) = (ν / z) H_ν^{(1)}(z) - H_{ν + 1}^{(1)}(z)` on `slitPlane`. -/
theorem hasDerivAt_hankelH1NonInt (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (hankelH1NonInt ν) (ν / z * hankelH1NonInt ν z - hankelH1NonInt (ν + 1) z) z := by
  have hfun : hankelH1NonInt ν = fun w ↦ besselJ ν w + I * besselYNonInt ν w :=
    funext (hankelH1NonInt_def ν)
  rw [hfun]
  refine ((hasDerivAt_besselJ ν hz).add
    ((hasDerivAt_besselYNonInt ν hz).const_mul I)).congr_deriv ?_
  rw [← hfun, hankelH1NonInt_def, hankelH1NonInt_def]; ring

/-- Derivative `H_ν^{(2)}'(z) = (ν / z) H_ν^{(2)}(z) - H_{ν + 1}^{(2)}(z)` on `slitPlane`. -/
theorem hasDerivAt_hankelH2NonInt (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (hankelH2NonInt ν) (ν / z * hankelH2NonInt ν z - hankelH2NonInt (ν + 1) z) z := by
  have hfun : hankelH2NonInt ν = fun w ↦ besselJ ν w - I * besselYNonInt ν w :=
    funext (hankelH2NonInt_def ν)
  rw [hfun]
  refine ((hasDerivAt_besselJ ν hz).sub
    ((hasDerivAt_besselYNonInt ν hz).const_mul I)).congr_deriv ?_
  rw [← hfun, hankelH2NonInt_def, hankelH2NonInt_def]; ring

/-- Derivative formula `deriv (besselYNonInt ν) z = (ν / z) Y_ν(z) - Y_{ν + 1}(z)`. -/
theorem deriv_besselYNonInt (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselYNonInt ν) z = ν / z * besselYNonInt ν z - besselYNonInt (ν + 1) z :=
  (hasDerivAt_besselYNonInt ν hz).deriv

/-- Derivative formula `deriv (hankelH1NonInt ν) z = (ν / z) H_ν^{(1)}(z) - H_{ν + 1}^{(1)}(z)`. -/
theorem deriv_hankelH1NonInt (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (hankelH1NonInt ν) z = ν / z * hankelH1NonInt ν z - hankelH1NonInt (ν + 1) z :=
  (hasDerivAt_hankelH1NonInt ν hz).deriv

/-- Derivative formula `deriv (hankelH2NonInt ν) z = (ν / z) H_ν^{(2)}(z) - H_{ν + 1}^{(2)}(z)`. -/
theorem deriv_hankelH2NonInt (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (hankelH2NonInt ν) z = ν / z * hankelH2NonInt ν z - hankelH2NonInt (ν + 1) z :=
  (hasDerivAt_hankelH2NonInt ν hz).deriv

/-- Differential raising recurrence `Y_ν'(z) - (ν / z) * Y_ν(z) = -Y_{ν + 1}(z)`. -/
theorem deriv_besselYNonInt_sub_div_mul (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselYNonInt ν) z - ν / z * besselYNonInt ν z = -besselYNonInt (ν + 1) z := by
  rw [deriv_besselYNonInt ν hz]; ring

/-- Differential lowering recurrence `Y_{ν + 1}'(z) + ((ν + 1) / z) * Y_{ν + 1}(z) = Y_ν(z)`. -/
theorem deriv_besselYNonInt_add_div_mul (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselYNonInt (ν + 1)) z + (ν + 1) / z * besselYNonInt (ν + 1) z =
      besselYNonInt ν z :=
  bessel_add_div_mul ν hz (deriv_besselYNonInt (ν + 1) hz)
    (two_mul_self_mul_besselYNonInt (ν + 1) z)

/-- Differential raising recurrence `H_ν^{(1)}'(z) - (ν / z) H_ν^{(1)}(z) = -H_{ν + 1}^{(1)}(z)`. -/
theorem deriv_hankelH1NonInt_sub_div_mul (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (hankelH1NonInt ν) z - ν / z * hankelH1NonInt ν z = -hankelH1NonInt (ν + 1) z := by
  rw [deriv_hankelH1NonInt ν hz]; ring

/-- Differential lowering recurrence for `H_ν^{(1)}`. -/
theorem deriv_hankelH1NonInt_add_div_mul (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (hankelH1NonInt (ν + 1)) z + (ν + 1) / z * hankelH1NonInt (ν + 1) z =
      hankelH1NonInt ν z :=
  bessel_add_div_mul ν hz (deriv_hankelH1NonInt (ν + 1) hz)
    (two_mul_self_mul_hankelH1NonInt (ν + 1) z)

/-- Differential raising recurrence `H_ν^{(2)}'(z) - (ν / z) H_ν^{(2)}(z) = -H_{ν + 1}^{(2)}(z)`. -/
theorem deriv_hankelH2NonInt_sub_div_mul (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (hankelH2NonInt ν) z - ν / z * hankelH2NonInt ν z = -hankelH2NonInt (ν + 1) z := by
  rw [deriv_hankelH2NonInt ν hz]; ring

/-- Differential lowering recurrence for `H_ν^{(2)}`. -/
theorem deriv_hankelH2NonInt_add_div_mul (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (hankelH2NonInt (ν + 1)) z + (ν + 1) / z * hankelH2NonInt (ν + 1) z =
      hankelH2NonInt ν z :=
  bessel_add_div_mul ν hz (deriv_hankelH2NonInt (ν + 1) hz)
    (two_mul_self_mul_hankelH2NonInt (ν + 1) z)

private lemma besselODE_linearComb {f g : ℂ → ℂ} {ν : ℂ} (a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane)
    (hf : AnalyticOnNhd ℂ f slitPlane) (hg : AnalyticOnNhd ℂ g slitPlane)
    (hode_f : z ^ 2 * deriv (deriv f) z + z * deriv f z + (z ^ 2 - ν ^ 2) * f z = 0)
    (hode_g : z ^ 2 * deriv (deriv g) z + z * deriv g z + (z ^ 2 - ν ^ 2) * g z = 0) :
    let h := fun w ↦ a * f w + b * g w
    z ^ 2 * deriv (deriv h) z + z * deriv h z + (z ^ 2 - ν ^ 2) * h z = 0 := by
  intro h
  have hd1 (w : ℂ) (hw : w ∈ slitPlane) : deriv h w = a * deriv f w + b * deriv g w :=
    (((hf w hw).differentiableAt.hasDerivAt.const_mul a).add
      ((hg w hw).differentiableAt.hasDerivAt.const_mul b)).deriv
  have hd2 : deriv (deriv h) z = a * deriv (deriv f) z + b * deriv (deriv g) z :=
    ((((hf z hz).deriv.differentiableAt.hasDerivAt.const_mul a).add
      ((hg z hz).deriv.differentiableAt.hasDerivAt.const_mul b)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_slitPlane.mem_nhds hz) fun w hw ↦ hd1 w hw)).deriv
  rw [hd2, hd1 z hz]; dsimp only [h]; linear_combination a * hode_f + b * hode_g

/-- **Complex Bessel differential equation** for `Complex.besselYNonInt ν` on
`Complex.slitPlane`. -/
theorem sq_mul_deriv_deriv_besselYNonInt_add (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (besselYNonInt ν)) z + z * deriv (besselYNonInt ν) z +
      (z ^ 2 - ν ^ 2) * besselYNonInt ν z = 0 := by
  rw [show besselYNonInt ν = fun w ↦ (cos ((π : ℂ) * ν) / sin ((π : ℂ) * ν)) * besselJ ν w +
      (-(1 / sin ((π : ℂ) * ν))) * besselJ (-ν) w from funext fun w ↦ by
        rw [besselYNonInt_def]; ring]
  exact besselODE_linearComb _ _ hz (analyticOnNhd_besselJ ν) (analyticOnNhd_besselJ (-ν))
    (sq_mul_deriv_deriv_besselJ_add ν hz)
    (by simpa [neg_sq] using sq_mul_deriv_deriv_besselJ_add (-ν) hz)

/-- **Complex Bessel differential equation** for `Complex.hankelH1NonInt ν` on
`Complex.slitPlane`. -/
theorem sq_mul_deriv_deriv_hankelH1NonInt_add (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (hankelH1NonInt ν)) z + z * deriv (hankelH1NonInt ν) z +
      (z ^ 2 - ν ^ 2) * hankelH1NonInt ν z = 0 := by
  rw [show hankelH1NonInt ν = fun w ↦ 1 * besselJ ν w + I * besselYNonInt ν w from
    funext fun w ↦ by rw [hankelH1NonInt_def, one_mul]]
  exact besselODE_linearComb 1 I hz (analyticOnNhd_besselJ ν)
    (fun _ hw ↦ analyticAt_besselYNonInt ν hw)
    (sq_mul_deriv_deriv_besselJ_add ν hz) (sq_mul_deriv_deriv_besselYNonInt_add ν hz)

/-- **Complex Bessel differential equation** for `Complex.hankelH2NonInt ν` on
`Complex.slitPlane`. -/
theorem sq_mul_deriv_deriv_hankelH2NonInt_add (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (hankelH2NonInt ν)) z + z * deriv (hankelH2NonInt ν) z +
      (z ^ 2 - ν ^ 2) * hankelH2NonInt ν z = 0 := by
  rw [show hankelH2NonInt ν = fun w ↦ 1 * besselJ ν w + (-I) * besselYNonInt ν w from
    funext fun w ↦ by rw [hankelH2NonInt_def]; ring]
  exact besselODE_linearComb 1 (-I) hz (analyticOnNhd_besselJ ν)
    (fun _ hw ↦ analyticAt_besselYNonInt ν hw) (sq_mul_deriv_deriv_besselJ_add ν hz)
    (sq_mul_deriv_deriv_besselYNonInt_add ν hz)

/-! ### Section 3: Lommel Wronskians and Linear Independence on `Complex.slitPlane` -/

private lemma two_mul_inv_Gamma_add_one_mul_inv_Gamma_neg (ν : ℂ) :
    2 * (Gamma (ν + 1))⁻¹ * (Gamma (-ν))⁻¹ = -2 * sin ((π : ℂ) * ν) / (π : ℂ) := by
  have href := Gamma_mul_Gamma_one_sub (ν + 1)
  rw [show 1 - (ν + 1) = -ν by ring, sin_pi_mul_add_one] at href
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases hsin : sin ((π : ℂ) * ν) = 0
  · rw [hsin, mul_zero, zero_div]
    obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.mp hsin
    have hν : ν = (n : ℂ) := mul_left_cancel₀ hpi (by linear_combination hn); subst hν
    rcases le_or_gt 0 n with hn0 | hn0
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn0; simp [Gamma_neg_nat_eq_zero]
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -((m + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
      rw [hm, show (((-((m + 1 : ℕ) : ℤ) : ℤ) : ℂ) + 1) = -(m : ℂ) by push_cast; ring,
        Gamma_neg_nat_eq_zero, inv_zero, mul_zero, zero_mul]
  · rw [mul_assoc, ← mul_inv, href]; field_simp [hpi, hsin]

/-- **Lommel Wronskian of `J_ν` and `J_{-ν}`** on `Complex.slitPlane` (for all `ν : ℂ`):
`J_ν(z) J_{-ν}'(z) - J_ν'(z) J_{-ν}(z) = -2 sin (π * ν) / (π * z)`. -/
theorem wronskian_besselJ_neg (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ ν z * deriv (besselJ (-ν)) z - deriv (besselJ ν) z * besselJ (-ν) z =
      -2 * sin ((π : ℂ) * ν) / ((π : ℂ) * z) := by
  let W (w : ℂ) : ℂ :=
    w * (besselJ ν w * deriv (besselJ (-ν)) w - deriv (besselJ ν) w * besselJ (-ν) w)
  have hW_deriv (w : ℂ) (hw : w ∈ slitPlane) : HasDerivAt W 0 w := by
    refine ((hasDerivAt_id w).mul
      (((analyticAt_besselJ ν hw).differentiableAt.hasDerivAt.mul
        (analyticAt_besselJ (-ν) hw).deriv.differentiableAt.hasDerivAt).sub
      ((analyticAt_besselJ ν hw).deriv.differentiableAt.hasDerivAt.mul
        (analyticAt_besselJ (-ν) hw).differentiableAt.hasDerivAt))).congr_deriv ?_
    have hode2 : w ^ 2 * deriv (deriv (besselJ (-ν))) w + w * deriv (besselJ (-ν)) w +
        (w ^ 2 - ν ^ 2) * besselJ (-ν) w = 0 := by
      simpa [neg_sq] using sq_mul_deriv_deriv_besselJ_add (-ν) hw
    refine mul_left_cancel₀ (slitPlane_ne_zero hw) ?_
    simp only [Pi.sub_apply, Pi.mul_apply, id_eq, mul_zero]
    linear_combination besselJ ν w * hode2 - besselJ (-ν) w * sq_mul_deriv_deriv_besselJ_add ν hw
  have hW_const (w : ℂ) (hw : w ∈ slitPlane) : W w = W z :=
    isOpen_slitPlane.is_const_of_deriv_eq_zero
      (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
      (fun u hu ↦ (hW_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hW_deriv u hu).deriv) hw hz
  let G (w : ℂ) : ℂ :=
    2 * regularizedHGFun 0 {ν + 1} (-(w / 2) ^ 2) * regularizedHGFun 0 {-ν} (-(w / 2) ^ 2) +
      w ^ 2 / 2 * regularizedHGFun 0 {ν + 2} (-(w / 2) ^ 2) *
        regularizedHGFun 0 {1 - ν} (-(w / 2) ^ 2)
  have hWG (w : ℂ) (hw : w ∈ slitPlane) : W w = G w := by
    have hw0 := slitPlane_ne_zero hw; have hw2 : w / 2 ≠ 0 := div_ne_zero hw0 two_ne_zero
    have hp1 : w * ((w / 2) ^ ν * (w / 2) ^ (-ν - 1)) = 2 := by
      rw [← cpow_add _ _ hw2, show ν + (-ν - 1) = (-1 : ℂ) by ring, cpow_neg_one]; field_simp [hw0]
    have hp2 : w * ((w / 2) ^ (ν + 1) * (w / 2) ^ (-ν)) = w ^ 2 / 2 := by
      rw [← cpow_add _ _ hw2, show ν + 1 + -ν = (1 : ℂ) by ring, cpow_one]; ring
    have hWs : W w = w * (besselJ ν w * besselJ (-ν - 1) w +
        besselJ (ν + 1) w * besselJ (-ν) w) := by
      dsimp only [W]; rw [deriv_besselJ ν hw, (hasDerivAt_besselJ_eq_sub_div_mul (-ν) hw).deriv]
      ring
    rw [hWs, besselJ_def]; dsimp only [G]
    rw [show -ν - 1 + 1 = -ν by ring, show ν + 1 + 1 = ν + 2 by ring, show -ν + 1 = 1 - ν by ring]
    linear_combination
      regularizedHGFun 0 {ν + 1} (-(w / 2) ^ 2) * regularizedHGFun 0 {-ν} (-(w / 2) ^ 2) * hp1 +
      regularizedHGFun 0 {ν + 2} (-(w / 2) ^ 2) * regularizedHGFun 0 {1 - ν} (-(w / 2) ^ 2) * hp2
  have hG_cont : ContinuousAt G 0 := by
    have hq0 := (by fun_prop : Continuous fun w : ℂ ↦ -(w / 2) ^ 2).continuousAt (x := 0)
    have hhg (b : ℂ) : ContinuousAt (fun w : ℂ ↦ regularizedHGFun 0 {b} (-(w / 2) ^ 2)) 0 :=
      ContinuousAt.comp (f := fun w : ℂ ↦ -(w / 2) ^ 2)
        (analyticAt_regularizedHGFun_zero (b := {b}) _).continuousAt hq0
    exact ((continuousAt_const.mul (hhg (ν + 1))).mul (hhg (-ν))).add
      ((((by fun_prop : Continuous fun w : ℂ ↦ w ^ 2 / 2).continuousAt).mul
        (hhg (ν + 2))).mul (hhg (1 - ν)))
  have hWz : W z = G 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun k : ℕ ↦
      (hW_const ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) (ofReal_mem_slitPlane.mpr (by positivity))).symm.trans
        (hWG ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) (ofReal_mem_slitPlane.mpr (by positivity))))
    (hG_cont.tendsto.comp
      ((continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat))
  have hG0 : G 0 = -2 * sin ((π : ℂ) * ν) / (π : ℂ) := by
    dsimp only [G]
    simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      regularizedHGFun_zero, zero_mul, add_zero]
    simpa [regularizedHGFunCoeff] using two_mul_inv_Gamma_add_one_mul_inv_Gamma_neg ν
  rw [hG0] at hWz; dsimp only [W] at hWz
  rw [mul_comm z, ← eq_div_iff (slitPlane_ne_zero hz)] at hWz; rw [hWz, div_div]

/-- **Lommel Wronskian of `J_ν` and `Y_ν`** on `Complex.slitPlane` when `sin (π * ν) ≠ 0`:
`J_ν(z) Y_ν'(z) - J_ν'(z) Y_ν(z) = 2 / (π * z)`. -/
theorem wronskian_besselJ_besselYNonInt {ν : ℂ} (hν : sin ((π : ℂ) * ν) ≠ 0)
    {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ ν z * deriv (besselYNonInt ν) z - deriv (besselJ ν) z * besselYNonInt ν z =
      2 / ((π : ℂ) * z) := by
  have hdY : deriv (besselYNonInt ν) z =
      (cos ((π : ℂ) * ν) * deriv (besselJ ν) z - deriv (besselJ (-ν)) z) / sin ((π : ℂ) * ν) := by
    rw [deriv_besselYNonInt ν hz, deriv_besselJ ν hz,
      (hasDerivAt_besselJ_eq_sub_div_mul (-ν) hz).deriv, besselYNonInt_def, besselYNonInt_def,
      sin_pi_mul_add_one, cos_pi_mul_add_one, show -(ν + 1) = -ν - 1 by ring]
    simp only [div_neg]; ring
  rw [hdY, besselYNonInt_def, show besselJ ν z * ((cos ((π : ℂ) * ν) * deriv (besselJ ν) z -
        deriv (besselJ (-ν)) z) / sin ((π : ℂ) * ν)) - deriv (besselJ ν) z *
        ((cos ((π : ℂ) * ν) * besselJ ν z - besselJ (-ν) z) / sin ((π : ℂ) * ν)) =
      -(besselJ ν z * deriv (besselJ (-ν)) z - deriv (besselJ ν) z * besselJ (-ν) z) /
        sin ((π : ℂ) * ν) by ring, wronskian_besselJ_neg ν hz]
  field_simp [hν, slitPlane_ne_zero hz, ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- **Lommel Wronskian of `H_ν^{(1)}` and `H_ν^{(2)}`** on `Complex.slitPlane` when
`sin (π * ν) ≠ 0`: `W(H_ν^{(1)}, H_ν^{(2)})(z) = -4 * I / (π * z)`. -/
theorem wronskian_hankelH1NonInt_hankelH2NonInt {ν : ℂ} (hν : sin ((π : ℂ) * ν) ≠ 0)
    {z : ℂ} (hz : z ∈ slitPlane) :
    hankelH1NonInt ν z * deriv (hankelH2NonInt ν) z -
        deriv (hankelH1NonInt ν) z * hankelH2NonInt ν z =
      -4 * I / ((π : ℂ) * z) := by
  have hW := wronskian_besselJ_besselYNonInt hν hz
  rw [deriv_besselJ ν hz, deriv_besselYNonInt ν hz] at hW
  rw [deriv_hankelH1NonInt ν hz, deriv_hankelH2NonInt ν hz, hankelH1NonInt_def,
    hankelH2NonInt_def, hankelH1NonInt_def, hankelH2NonInt_def]
  linear_combination -2 * I * hW

private lemma linearIndependent_of_wronskian_ne_zero {f g : ℂ → ℂ}
    (hf : DifferentiableAt ℂ f 1) (hg : DifferentiableAt ℂ g 1)
    (hW : f 1 * deriv g 1 - deriv f 1 * g 1 ≠ 0) :
    LinearIndependent ℂ ![fun z : slitPlane ↦ f z, fun z : slitPlane ↦ g z] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hzero (z : ℂ) (hz : z ∈ slitPlane) : c 0 * f z + c 1 * g z = 0 := by
    simpa [Fin.sum_univ_two] using congrFun hc ⟨z, hz⟩
  have hval := hzero 1 one_mem_slitPlane
  have hderiv : c 0 * deriv f 1 + c 1 * deriv g 1 = 0 :=
    ((hf.hasDerivAt.const_mul (c 0)).add (hg.hasDerivAt.const_mul (c 1))).unique
      ((hasDerivAt_const (1 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_slitPlane.mem_nhds one_mem_slitPlane) fun z hz ↦ hzero z hz))
  have hc0 : c 0 = 0 := mul_right_cancel₀ hW (by linear_combination deriv g 1 * hval - g 1 * hderiv)
  have hc1 : c 1 = 0 := mul_right_cancel₀ hW (by linear_combination f 1 * hderiv - deriv f 1 * hval)
  intro i; fin_cases i <;> assumption

/-- Linear independence of `(J_ν, J_{-ν})` on `Complex.slitPlane` when `sin (π * ν) ≠ 0`. -/
theorem linearIndependent_besselJ_neg {ν : ℂ} (hν : sin ((π : ℂ) * ν) ≠ 0) :
    LinearIndependent ℂ ![fun z : slitPlane ↦ besselJ ν z, fun z : slitPlane ↦ besselJ (-ν) z] :=
  linearIndependent_of_wronskian_ne_zero (analyticAt_besselJ ν one_mem_slitPlane).differentiableAt
    (analyticAt_besselJ (-ν) one_mem_slitPlane).differentiableAt (by
      rw [wronskian_besselJ_neg ν one_mem_slitPlane, mul_one]
      exact div_ne_zero (mul_ne_zero (by norm_num) hν) (ofReal_ne_zero.mpr Real.pi_ne_zero))

/-- Linear independence of `(J_ν, Y_ν)` on `Complex.slitPlane` when `sin (π * ν) ≠ 0`. -/
theorem linearIndependent_besselJ_besselYNonInt {ν : ℂ} (hν : sin ((π : ℂ) * ν) ≠ 0) :
    LinearIndependent ℂ ![fun z : slitPlane ↦ besselJ ν z, fun z : slitPlane ↦ besselYNonInt ν z] :=
  linearIndependent_of_wronskian_ne_zero (analyticAt_besselJ ν one_mem_slitPlane).differentiableAt
    (analyticAt_besselYNonInt ν one_mem_slitPlane).differentiableAt (by
      rw [wronskian_besselJ_besselYNonInt hν one_mem_slitPlane, mul_one]
      exact div_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))

/-- Linear independence of `(H_ν^{(1)}, H_ν^{(2)})` on `Complex.slitPlane` for `sin (π * ν) ≠ 0`. -/
theorem linearIndependent_hankelH1NonInt_hankelH2NonInt {ν : ℂ} (hν : sin ((π : ℂ) * ν) ≠ 0) :
    LinearIndependent ℂ
      ![fun z : slitPlane ↦ hankelH1NonInt ν z, fun z : slitPlane ↦ hankelH2NonInt ν z] :=
  linearIndependent_of_wronskian_ne_zero
    (analyticAt_hankelH1NonInt ν one_mem_slitPlane).differentiableAt
    (analyticAt_hankelH2NonInt ν one_mem_slitPlane).differentiableAt (by
      rw [wronskian_hankelH1NonInt_hankelH2NonInt hν one_mem_slitPlane, mul_one]
      exact div_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
        (ofReal_ne_zero.mpr Real.pi_ne_zero))

/-! ### Section 4: Hankel Circuit Matrices, Continuation Sheets, and Stokes Factorization -/

/-- The `2 × 2` circuit monodromy matrix governing `(H_ν^{(1)}, H_ν^{(2)})` under `m` half-turns. -/
def hankelCircuitMatrix (ν : ℂ) (m : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -sin (((m : ℂ) - 1) * (π : ℂ) * ν) / sin ((π : ℂ) * ν)
    | 0, 1 => -exp (-I * (π : ℂ) * ν) * sin ((m : ℂ) * (π : ℂ) * ν) / sin ((π : ℂ) * ν)
    | 1, 0 => exp (I * (π : ℂ) * ν) * sin ((m : ℂ) * (π : ℂ) * ν) / sin ((π : ℂ) * ν)
    | 1, 1 => sin (((m : ℂ) + 1) * (π : ℂ) * ν) / sin ((π : ℂ) * ν)

/-- Unfolding formula for `Complex.hankelCircuitMatrix`. -/
theorem hankelCircuitMatrix_def (ν : ℂ) (m : ℤ) :
    hankelCircuitMatrix ν m = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -sin (((m : ℂ) - 1) * (π : ℂ) * ν) / sin ((π : ℂ) * ν)
      | 0, 1 => -exp (-I * (π : ℂ) * ν) * sin ((m : ℂ) * (π : ℂ) * ν) / sin ((π : ℂ) * ν)
      | 1, 0 => exp (I * (π : ℂ) * ν) * sin ((m : ℂ) * (π : ℂ) * ν) / sin ((π : ℂ) * ν)
      | 1, 1 => sin (((m : ℂ) + 1) * (π : ℂ) * ν) / sin ((π : ℂ) * ν) := by rfl

@[simp, grind =] theorem hankelCircuitMatrix_apply (ν : ℂ) (m : ℤ) (i j : Fin 2) :
    hankelCircuitMatrix ν m i j = match i, j with
      | 0, 0 => -sin (((m : ℂ) - 1) * (π : ℂ) * ν) / sin ((π : ℂ) * ν)
      | 0, 1 => -exp (-I * (π : ℂ) * ν) * sin ((m : ℂ) * (π : ℂ) * ν) / sin ((π : ℂ) * ν)
      | 1, 0 => exp (I * (π : ℂ) * ν) * sin ((m : ℂ) * (π : ℂ) * ν) / sin ((π : ℂ) * ν)
      | 1, 1 => sin (((m : ℂ) + 1) * (π : ℂ) * ν) / sin ((π : ℂ) * ν) := by rfl

private def m2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

private def hankelBasisP (ν : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  m2 (-exp (-I * (π : ℂ) * ν) / (I * sin ((π : ℂ) * ν))) (1 / (I * sin ((π : ℂ) * ν)))
    (exp (I * (π : ℂ) * ν) / (I * sin ((π : ℂ) * ν))) (-1 / (I * sin ((π : ℂ) * ν)))

private def hankelBasisQ (ν : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  m2 (1 / 2) (1 / 2) (exp (I * (π : ℂ) * ν) / 2) (exp (-I * (π : ℂ) * ν) / 2)

private def hankelDiag (ν : ℂ) (m : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  m2 (exp (I * (m : ℂ) * (π : ℂ) * ν)) 0 0 (exp (-I * (m : ℂ) * (π : ℂ) * ν))

private lemma hankelBasisPQ {ν : ℂ} (hν : sin ((π : ℂ) * ν) ≠ 0) :
    hankelBasisP ν * hankelBasisQ ν = 1 ∧ hankelBasisQ ν * hankelBasisP ν = 1 := by
  have hs : 2 * I * exp (I * (π : ℂ) * ν) * sin ((π : ℂ) * ν) = exp (I * (π : ℂ) * ν) ^ 2 - 1 := by
    have h := two_mul_I_mul_sin ((π : ℂ) * ν)
    rw [show I * ((π : ℂ) * ν) = I * (π : ℂ) * ν by ring,
      show -I * ((π : ℂ) * ν) = -(I * (π : ℂ) * ν) by ring, exp_neg] at h
    field_simp [exp_ne_zero] at h; linear_combination h
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hankelBasisP, hankelBasisQ, m2, Matrix.of_apply,
      Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, ite_true, ite_false, Fin.reduceEq,
      show -I * (π : ℂ) * ν = -(I * (π : ℂ) * ν) by ring, exp_neg] <;>
    field_simp [hν, I_ne_zero, exp_ne_zero])
  all_goals first | linear_combination -hs | ring

private lemma hankelCircuitMatrix_eq_conj {ν : ℂ} (hν : sin ((π : ℂ) * ν) ≠ 0) (m : ℤ) :
    hankelCircuitMatrix ν m = hankelBasisP ν * hankelDiag ν m * hankelBasisQ ν := by
  have hneg : exp (-I * (π : ℂ) * ν) = (exp (I * (π : ℂ) * ν))⁻¹ := by
    rw [← exp_neg]; congr 1; ring
  have hnegm : exp (-I * (m : ℂ) * (π : ℂ) * ν) = (exp (I * (m : ℂ) * (π : ℂ) * ν))⁻¹ := by
    rw [← exp_neg]; congr 1; ring
  have hsin_eq (c : ℂ) : sin c = (exp (I * c) - exp (-I * c)) / (2 * I) := by
    rw [← two_mul_I_mul_sin]; field_simp [I_ne_zero]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hankelBasisP, hankelBasisQ, hankelDiag, m2,
      hankelCircuitMatrix_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, mul_zero,
      add_zero, zero_add, hneg, hnegm]
  · rw [hsin_eq, show I * (((m : ℂ) - 1) * (π : ℂ) * ν) =
        I * (m : ℂ) * (π : ℂ) * ν + -(I * (π : ℂ) * ν) by ring,
      show -I * (((m : ℂ) - 1) * (π : ℂ) * ν) =
        -(I * (m : ℂ) * (π : ℂ) * ν) + I * (π : ℂ) * ν by ring, exp_add, exp_add, exp_neg, exp_neg]
    field_simp [hν, I_ne_zero, exp_ne_zero]; ring
  · rw [hsin_eq, show I * ((m : ℂ) * (π : ℂ) * ν) = I * (m : ℂ) * (π : ℂ) * ν by ring,
      show -I * ((m : ℂ) * (π : ℂ) * ν) = -(I * (m : ℂ) * (π : ℂ) * ν) by ring, exp_neg]
    field_simp [hν, I_ne_zero, exp_ne_zero]; ring
  · rw [hsin_eq, show I * ((m : ℂ) * (π : ℂ) * ν) = I * (m : ℂ) * (π : ℂ) * ν by ring,
      show -I * ((m : ℂ) * (π : ℂ) * ν) = -(I * (m : ℂ) * (π : ℂ) * ν) by ring, exp_neg]
    field_simp [hν, I_ne_zero, exp_ne_zero]; ring
  · rw [hsin_eq, show I * (((m : ℂ) + 1) * (π : ℂ) * ν) =
        I * (m : ℂ) * (π : ℂ) * ν + I * (π : ℂ) * ν by ring,
      show -I * (((m : ℂ) + 1) * (π : ℂ) * ν) =
        -(I * (m : ℂ) * (π : ℂ) * ν) + -(I * (π : ℂ) * ν) by ring, exp_add, exp_add, exp_neg,
      exp_neg]
    field_simp [hν, I_ne_zero, exp_ne_zero]; ring

/-- At `m = 0`, `hankelCircuitMatrix ν 0 = 1` when `sin (π * ν) ≠ 0`. -/
theorem hankelCircuitMatrix_zero {ν : ℂ} (hν : sin ((π : ℂ) * ν) ≠ 0) :
    hankelCircuitMatrix ν 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [hν]

/-- Explicit `m = 1` circuit matrix (positive half-turn `z ↦ e^{i π} z`) when `sin (π * ν) ≠ 0`. -/
theorem hankelCircuitMatrix_one {ν : ℂ} (hν : sin ((π : ℂ) * ν) ≠ 0) :
    hankelCircuitMatrix ν 1 = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0 | 0, 1 => -exp (-I * (π : ℂ) * ν)
      | 1, 0 => exp (I * (π : ℂ) * ν) | 1, 1 => 2 * cos ((π : ℂ) * ν) := by
  ext i j; fin_cases i <;> fin_cases j
  · simp
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, hankelCircuitMatrix_apply, Int.cast_one,
      one_mul, Matrix.of_apply]; field_simp [hν]
  · simp [hν]
  · simp only [Fin.mk_one, Fin.isValue, hankelCircuitMatrix_apply, Int.cast_one, Matrix.of_apply]
    rw [show (1 + 1 : ℂ) * (π : ℂ) * ν = 2 * ((π : ℂ) * ν) by ring, sin_two_mul]; field_simp [hν]

/-- Explicit `m = -1` circuit matrix (negative half-turn `z ↦ e^{-i π} z`) for `sin (π * ν) ≠ 0`. -/
theorem hankelCircuitMatrix_neg_one {ν : ℂ} (hν : sin ((π : ℂ) * ν) ≠ 0) :
    hankelCircuitMatrix ν (-1) = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 2 * cos ((π : ℂ) * ν) | 0, 1 => exp (-I * (π : ℂ) * ν)
      | 1, 0 => -exp (I * (π : ℂ) * ν) | 1, 1 => 0 := by
  ext i j; fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, hankelCircuitMatrix_apply, Int.cast_neg, Int.cast_one,
      Matrix.of_apply]
    rw [show (-1 - 1 : ℂ) * (π : ℂ) * ν = -(2 * ((π : ℂ) * ν)) by ring, sin_neg, neg_neg,
      sin_two_mul]; field_simp [hν]
  · simp [hν]
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, hankelCircuitMatrix_apply, Int.cast_neg,
      Int.cast_one, neg_mul, one_mul, sin_neg, Matrix.of_apply]; field_simp [hν]
  · simp

/-- Group homomorphism law `M_{m + n} = M_m * M_n` for `Complex.hankelCircuitMatrix`. -/
theorem hankelCircuitMatrix_add {ν : ℂ} (hν : sin ((π : ℂ) * ν) ≠ 0) (m n : ℤ) :
    hankelCircuitMatrix ν (m + n) = hankelCircuitMatrix ν m * hankelCircuitMatrix ν n := by
  rw [hankelCircuitMatrix_eq_conj hν (m + n), hankelCircuitMatrix_eq_conj hν m,
    hankelCircuitMatrix_eq_conj hν n]
  have hdiag : hankelDiag ν (m + n) = hankelDiag ν m * hankelDiag ν n := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hankelDiag, m2, Matrix.of_apply, Fin.zero_eta,
        Fin.mk_one, Fin.isValue, mul_zero, zero_mul, add_zero, zero_add, Int.cast_add, ← exp_add]
    · congr 1; ring
    · congr 1; ring
  calc hankelBasisP ν * hankelDiag ν (m + n) * hankelBasisQ ν
      = hankelBasisP ν * (hankelDiag ν m * (1 * hankelDiag ν n)) * hankelBasisQ ν := by
          rw [one_mul, hdiag]
    _ = hankelBasisP ν * hankelDiag ν m * hankelBasisQ ν *
          (hankelBasisP ν * hankelDiag ν n * hankelBasisQ ν) := by
          rw [← (hankelBasisPQ hν).2]; simp only [Matrix.mul_assoc]

/-- Explicit `m = 2` full-monodromy circuit matrix (`z ↦ e^{2 π i} z`) when `sin (π * ν) ≠ 0`. -/
theorem hankelCircuitMatrix_two {ν : ℂ} (hν : sin ((π : ℂ) * ν) ≠ 0) :
    hankelCircuitMatrix ν 2 = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -1 | 0, 1 => -2 * exp (-I * (π : ℂ) * ν) * cos ((π : ℂ) * ν)
      | 1, 0 => 2 * exp (I * (π : ℂ) * ν) * cos ((π : ℂ) * ν)
      | 1, 1 => 4 * cos ((π : ℂ) * ν) ^ 2 - 1 := by
  have hexp : exp (-I * (π : ℂ) * ν) * exp (I * (π : ℂ) * ν) = 1 := by
    rw [← exp_add, show -I * (π : ℂ) * ν + I * (π : ℂ) * ν = 0 by ring, exp_zero]
  rw [show (2 : ℤ) = 1 + 1 by rfl, hankelCircuitMatrix_add hν 1 1, hankelCircuitMatrix_one hν]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
      Fin.isValue]
  all_goals first | linear_combination -hexp | ring

/-- Unit determinant `det (hankelCircuitMatrix ν m) = 1` when `sin (π * ν) ≠ 0`. -/
theorem det_hankelCircuitMatrix {ν : ℂ} (hν : sin ((π : ℂ) * ν) ≠ 0) (m : ℤ) :
    (hankelCircuitMatrix ν m).det = 1 := by
  rw [hankelCircuitMatrix_eq_conj hν m, Matrix.det_mul, Matrix.det_mul]
  have hPQ : (hankelBasisP ν).det * (hankelBasisQ ν).det = 1 := by
    rw [← Matrix.det_mul, (hankelBasisPQ hν).1, Matrix.det_one]
  have hD : (hankelDiag ν m).det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [hankelDiag, m2, Matrix.of_apply, mul_zero, sub_zero, ← exp_add]
    rw [show I * (m : ℂ) * (π : ℂ) * ν + -I * (m : ℂ) * (π : ℂ) * ν = 0 by ring, exp_zero]
  rw [hD, mul_one, hPQ]

/-- Universal-cover sheet `J_ν^{(m)}(z) = exp (I * m * π * ν) * J_ν(z)`. -/
def besselJSheet (ν : ℂ) (m : ℤ) (z : ℂ) : ℂ := exp (I * (m : ℂ) * (π : ℂ) * ν) * besselJ ν z

/-- Unfolding formula for `Complex.besselJSheet`. -/
theorem besselJSheet_def (ν : ℂ) (m : ℤ) (z : ℂ) :
    besselJSheet ν m z = exp (I * (m : ℂ) * (π : ℂ) * ν) * besselJ ν z := by rfl

@[simp, grind =] theorem besselJSheet_zero (ν z : ℂ) : besselJSheet ν 0 z = besselJ ν z := by
  simp [besselJSheet_def]

/-- Sheet composition law `J_ν^{(m + n)}(z) = exp (I * m * π * ν) * J_ν^{(n)}(z)`. -/
theorem besselJSheet_add (ν : ℂ) (m n : ℤ) (z : ℂ) :
    besselJSheet ν (m + n) z = exp (I * (m : ℂ) * (π : ℂ) * ν) * besselJSheet ν n z := by
  rw [besselJSheet_def, besselJSheet_def, ← mul_assoc, ← exp_add]; congr 2; push_cast; ring

/-- Universal-cover sheet of `H_ν^{(1)}` after `m` half-turns around the origin. -/
def hankelH1Sheet (ν : ℂ) (m : ℤ) (z : ℂ) : ℂ :=
  (besselJSheet (-ν) m z - exp (-I * (π : ℂ) * ν) * besselJSheet ν m z) / (I * sin ((π : ℂ) * ν))

/-- Unfolding formula for `Complex.hankelH1Sheet`. -/
theorem hankelH1Sheet_def (ν : ℂ) (m : ℤ) (z : ℂ) : hankelH1Sheet ν m z =
    (besselJSheet (-ν) m z - exp (-I * (π : ℂ) * ν) * besselJSheet ν m z) /
      (I * sin ((π : ℂ) * ν)) := by rfl

/-- Universal-cover sheet of `H_ν^{(2)}` after `m` half-turns around the origin. -/
def hankelH2Sheet (ν : ℂ) (m : ℤ) (z : ℂ) : ℂ :=
  (exp (I * (π : ℂ) * ν) * besselJSheet ν m z - besselJSheet (-ν) m z) / (I * sin ((π : ℂ) * ν))

/-- Unfolding formula for `Complex.hankelH2Sheet`. -/
theorem hankelH2Sheet_def (ν : ℂ) (m : ℤ) (z : ℂ) : hankelH2Sheet ν m z =
    (exp (I * (π : ℂ) * ν) * besselJSheet ν m z - besselJSheet (-ν) m z) /
      (I * sin ((π : ℂ) * ν)) := by rfl

/-- Principal-sheet evaluation `hankelH1Sheet ν 0 z = hankelH1NonInt ν z` when `sin (π * ν) ≠ 0`. -/
theorem hankelH1Sheet_zero {ν : ℂ} (hν : sin ((π : ℂ) * ν) ≠ 0) (z : ℂ) :
    hankelH1Sheet ν 0 z = hankelH1NonInt ν z := by
  rw [hankelH1Sheet_def, hankelH1NonInt_eq hν, besselJSheet_zero, besselJSheet_zero]

/-- Principal-sheet evaluation `hankelH2Sheet ν 0 z = hankelH2NonInt ν z` when `sin (π * ν) ≠ 0`. -/
theorem hankelH2Sheet_zero {ν : ℂ} (hν : sin ((π : ℂ) * ν) ≠ 0) (z : ℂ) :
    hankelH2Sheet ν 0 z = hankelH2NonInt ν z := by
  rw [hankelH2Sheet_def, hankelH2NonInt_eq hν, besselJSheet_zero, besselJSheet_zero]

/-- Matrix form of the analytic-continuation circuit relations for `(H_ν^{(1)}, H_ν^{(2)})`. -/
theorem hankelSheet_vec_eq_mulVec {ν : ℂ} (hν : sin ((π : ℂ) * ν) ≠ 0) (m : ℤ) (z : ℂ) :
    ![hankelH1Sheet ν m z, hankelH2Sheet ν m z] =
      hankelCircuitMatrix ν m *ᵥ ![hankelH1NonInt ν z, hankelH2NonInt ν z] := by
  have hP_J : ![hankelH1NonInt ν z, hankelH2NonInt ν z] =
      hankelBasisP ν *ᵥ ![besselJ ν z, besselJ (-ν) z] := by
    ext i; fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hankelBasisP, m2, Matrix.of_apply,
        hankelH1NonInt_eq hν, hankelH2NonInt_eq hν] <;> ring
  have hD : hankelDiag ν m *ᵥ ![besselJ ν z, besselJ (-ν) z] =
      ![besselJSheet ν m z, besselJSheet (-ν) m z] := by
    ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hankelDiag, m2, besselJSheet_def]
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one, Fin.isValue, hankelDiag,
        m2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add,
        besselJSheet_def]; congr 2; ring
  have hP_sheet : ![hankelH1Sheet ν m z, hankelH2Sheet ν m z] =
      (hankelBasisP ν * hankelDiag ν m) *ᵥ ![besselJ ν z, besselJ (-ν) z] := by
    rw [← Matrix.mulVec_mulVec, hD]
    ext i; fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hankelBasisP, m2, Matrix.of_apply,
        hankelH1Sheet_def, hankelH2Sheet_def] <;> ring
  rw [hankelCircuitMatrix_eq_conj hν m, hP_J, Matrix.mulVec_mulVec,
    Matrix.mul_assoc (hankelBasisP ν * hankelDiag ν m), (hankelBasisPQ hν).2, Matrix.mul_one,
    hP_sheet]

/-- Explicit circuit relation for `hankelH1Sheet` when `sin (π * ν) ≠ 0`. -/
theorem hankelH1Sheet_eq {ν : ℂ} (hν : sin ((π : ℂ) * ν) ≠ 0) (m : ℤ) (z : ℂ) :
    hankelH1Sheet ν m z =
      (-sin (((m : ℂ) - 1) * (π : ℂ) * ν) / sin ((π : ℂ) * ν)) * hankelH1NonInt ν z -
        (exp (-I * (π : ℂ) * ν) * sin ((m : ℂ) * (π : ℂ) * ν) / sin ((π : ℂ) * ν)) *
          hankelH2NonInt ν z := by
  have h := congrFun (hankelSheet_vec_eq_mulVec hν m z) 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, hankelCircuitMatrix_apply] at h; rw [h]; ring

/-- Explicit circuit relation for `hankelH2Sheet` when `sin (π * ν) ≠ 0`. -/
theorem hankelH2Sheet_eq {ν : ℂ} (hν : sin ((π : ℂ) * ν) ≠ 0) (m : ℤ) (z : ℂ) :
    hankelH2Sheet ν m z =
      (exp (I * (π : ℂ) * ν) * sin ((m : ℂ) * (π : ℂ) * ν) / sin ((π : ℂ) * ν)) *
          hankelH1NonInt ν z +
        (sin (((m : ℂ) + 1) * (π : ℂ) * ν) / sin ((π : ℂ) * ν)) * hankelH2NonInt ν z := by
  have h := congrFun (hankelSheet_vec_eq_mulVec hν m z) 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, hankelCircuitMatrix_apply] at h; exact h

/-- Complex-plane rotation bridge: `besselJSheet ν m z = besselJ ν (exp (I * m * π) * z)`
whenever `arg (exp (I * m * π) * (z / 2)) = arg (z / 2) + m * π`. -/
theorem besselJSheet_eq_besselJ_mul_exp (ν : ℂ) (m : ℤ) {z : ℂ}
    (harg : arg (exp (I * (m : ℂ) * (π : ℂ)) * (z / 2)) = arg (z / 2) + (m : ℝ) * π) :
    besselJSheet ν m z = besselJ ν (exp (I * (m : ℂ) * (π : ℂ)) * z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [zero_div, mul_zero, arg_zero, left_eq_add, mul_eq_zero, Int.cast_eq_zero,
      Real.pi_ne_zero, or_false] at harg; subst harg; simp
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hsq : (exp (I * (m : ℂ) * (π : ℂ)) * z / 2) ^ 2 = (z / 2) ^ 2 := by
    rw [mul_div_assoc, mul_pow, ← exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (I * (m : ℂ) * (π : ℂ)) = (m : ℂ) * (2 * (π : ℂ) * I) by
        push_cast; ring, exp_int_mul_two_pi_mul_I, one_mul]
  have hnorm : ‖exp (I * (m : ℂ) * (π : ℂ)) * (z / 2)‖ = ‖z / 2‖ := by
    rw [norm_mul, Complex.norm_exp, show (I * (m : ℂ) * (π : ℂ)).re = 0 by simp, Real.exp_zero,
      one_mul]
  have hlog : log (exp (I * (m : ℂ) * (π : ℂ)) * (z / 2)) =
      log (z / 2) + I * (m : ℂ) * (π : ℂ) := by
    apply Complex.ext
    · rw [log_re, add_re, log_re, hnorm]; simp
    · rw [log_im, add_im, log_im, harg]; simp
  rw [besselJSheet_def, besselJ_def]; dsimp only
  rw [hsq, mul_div_assoc, cpow_def_of_ne_zero (mul_ne_zero (exp_ne_zero _) hz2),
    cpow_def_of_ne_zero hz2, hlog, add_mul, exp_add]; ring

/-- Lower-half-plane reflection (`z.im < 0`): `J_ν(-z) = exp (I * π * ν) * J_ν(z)`. -/
theorem besselJ_neg_of_im_neg (ν : ℂ) {z : ℂ} (hz : z.im < 0) :
    besselJ ν (-z) = exp (I * (π : ℂ) * ν) * besselJ ν z := by
  have hexp1 : exp (I * ((1 : ℤ) : ℂ) * (π : ℂ)) = -1 := by
    rw [Int.cast_one, mul_one, mul_comm, exp_pi_mul_I]
  have h := besselJSheet_eq_besselJ_mul_exp ν 1 (z := z) (by
    rw [hexp1, neg_one_mul, Int.cast_one, one_mul]
    exact arg_neg_eq_arg_add_pi_of_im_neg
      (by simpa [div_ofNat_im] using div_neg_of_neg_of_pos hz two_pos))
  rw [hexp1, neg_one_mul, besselJSheet_def, Int.cast_one, mul_one] at h; exact h.symm

/-- Upper-half-plane reflection (`0 < z.im`): `J_ν(-z) = exp (-I * π * ν) * J_ν(z)`. -/
theorem besselJ_neg_of_im_pos (ν : ℂ) {z : ℂ} (hz : 0 < z.im) :
    besselJ ν (-z) = exp (-I * (π : ℂ) * ν) * besselJ ν z := by
  have hexp1 : exp (I * ((-1 : ℤ) : ℂ) * (π : ℂ)) = -1 := by
    rw [Int.cast_neg, Int.cast_one, show I * -1 * (π : ℂ) = -((π : ℂ) * I) by ring, exp_neg,
      exp_pi_mul_I, inv_neg, inv_one]
  have h := besselJSheet_eq_besselJ_mul_exp ν (-1) (z := z) (by
    rw [hexp1, neg_one_mul, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg]
    exact arg_neg_eq_arg_sub_pi_of_im_pos (by simpa [div_ofNat_im] using half_pos hz))
  rw [hexp1, neg_one_mul, besselJSheet_def, Int.cast_neg, Int.cast_one,
    show I * -1 * (π : ℂ) * ν = -I * (π : ℂ) * ν by ring] at h; exact h.symm

private lemma hankel_neg_vec_of_im_neg {ν : ℂ} (hν : sin ((π : ℂ) * ν) ≠ 0)
    {z : ℂ} (hz : z.im < 0) :
    ![hankelH1NonInt ν (-z), hankelH2NonInt ν (-z)] =
      hankelCircuitMatrix ν 1 *ᵥ ![hankelH1NonInt ν z, hankelH2NonInt ν z] := by
  rw [← hankelSheet_vec_eq_mulVec hν 1 z]
  ext i; fin_cases i <;> simp [hankelH1NonInt_eq hν, hankelH2NonInt_eq hν, hankelH1Sheet_def,
    hankelH2Sheet_def, besselJ_neg_of_im_neg _ hz, besselJSheet_def]

/-- Lower-half-plane circuit formula for `H_ν^{(1)}`. -/
theorem hankelH1NonInt_neg_of_im_neg {ν : ℂ} (hν : sin ((π : ℂ) * ν) ≠ 0) {z : ℂ} (hz : z.im < 0) :
    hankelH1NonInt ν (-z) = -exp (-I * (π : ℂ) * ν) * hankelH2NonInt ν z := by
  have h := hankel_neg_vec_of_im_neg hν hz; rw [hankelCircuitMatrix_one hν] at h
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0

/-- Lower-half-plane circuit formula for `H_ν^{(2)}`. -/
theorem hankelH2NonInt_neg_of_im_neg {ν : ℂ} (hν : sin ((π : ℂ) * ν) ≠ 0) {z : ℂ} (hz : z.im < 0) :
    hankelH2NonInt ν (-z) =
      exp (I * (π : ℂ) * ν) * hankelH1NonInt ν z + 2 * cos ((π : ℂ) * ν) * hankelH2NonInt ν z := by
  have h := hankel_neg_vec_of_im_neg hν hz; rw [hankelCircuitMatrix_one hν] at h
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1

/-- Standard upper-triangular Stokes matrix `[[1, 2 * exp (I * π * ν) * cos (π * ν)], [0, 1]]`. -/
def hankelStokesMatrix (ν : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 2 * exp (I * (π : ℂ) * ν) * cos ((π : ℂ) * ν) | 1, 0 => 0 | 1, 1 => 1

/-- Unfolding formula for `Complex.hankelStokesMatrix`. -/
theorem hankelStokesMatrix_def (ν : ℂ) :
    hankelStokesMatrix ν = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 2 * exp (I * (π : ℂ) * ν) * cos ((π : ℂ) * ν)
      | 1, 0 => 0 | 1, 1 => 1 := by rfl

@[simp, grind =] theorem hankelStokesMatrix_apply (ν : ℂ) (i j : Fin 2) :
    hankelStokesMatrix ν i j = match i, j with
      | 0, 0 => 1 | 0, 1 => 2 * exp (I * (π : ℂ) * ν) * cos ((π : ℂ) * ν)
      | 1, 0 => 0 | 1, 1 => 1 := by rfl

/-- Upper-triangular Stokes factor `[[1, 2 * exp (-I * π * ν) * cos (π * ν)], [0, 1]]`. -/
def hankelStokesUpper (ν : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 2 * exp (-I * (π : ℂ) * ν) * cos ((π : ℂ) * ν) | 1, 0 => 0 | 1, 1 => 1

/-- Unfolding formula for `Complex.hankelStokesUpper`. -/
theorem hankelStokesUpper_def (ν : ℂ) :
    hankelStokesUpper ν = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 2 * exp (-I * (π : ℂ) * ν) * cos ((π : ℂ) * ν)
      | 1, 0 => 0 | 1, 1 => 1 := by rfl

@[simp, grind =] theorem hankelStokesUpper_apply (ν : ℂ) (i j : Fin 2) :
    hankelStokesUpper ν i j = match i, j with
      | 0, 0 => 1 | 0, 1 => 2 * exp (-I * (π : ℂ) * ν) * cos ((π : ℂ) * ν)
      | 1, 0 => 0 | 1, 1 => 1 := by rfl

/-- Lower-triangular Stokes factor `[[1, 0], [-2 * exp (I * π * ν) * cos (π * ν), 1]]`. -/
def hankelStokesLower (ν : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => -2 * exp (I * (π : ℂ) * ν) * cos ((π : ℂ) * ν) | 1, 1 => 1

/-- Unfolding formula for `Complex.hankelStokesLower`. -/
theorem hankelStokesLower_def (ν : ℂ) :
    hankelStokesLower ν = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 0
      | 1, 0 => -2 * exp (I * (π : ℂ) * ν) * cos ((π : ℂ) * ν) | 1, 1 => 1 := by rfl

@[simp, grind =] theorem hankelStokesLower_apply (ν : ℂ) (i j : Fin 2) :
    hankelStokesLower ν i j = match i, j with
      | 0, 0 => 1 | 0, 1 => 0
      | 1, 0 => -2 * exp (I * (π : ℂ) * ν) * cos ((π : ℂ) * ν) | 1, 1 => 1 := by rfl

/-- Unit determinant `det (hankelStokesMatrix ν) = 1`. -/
@[simp, grind =] theorem det_hankelStokesMatrix (ν : ℂ) : (hankelStokesMatrix ν).det = 1 := by
  simp [Matrix.det_fin_two]

/-- Unit determinant `det (hankelStokesUpper ν) = 1`. -/
@[simp, grind =] theorem det_hankelStokesUpper (ν : ℂ) : (hankelStokesUpper ν).det = 1 := by
  simp [Matrix.det_fin_two]

/-- Unit determinant `det (hankelStokesLower ν) = 1`. -/
@[simp, grind =] theorem det_hankelStokesLower (ν : ℂ) : (hankelStokesLower ν).det = 1 := by
  simp [Matrix.det_fin_two]

/-- Order-shift invariance `hankelStokesMatrix (ν + 1) = hankelStokesMatrix ν`. -/
theorem hankelStokesMatrix_add_one (ν : ℂ) :
    hankelStokesMatrix (ν + 1) = hankelStokesMatrix ν := by
  have hexp : exp (I * (π : ℂ) * (ν + 1)) = -exp (I * (π : ℂ) * ν) := by
    rw [show I * (π : ℂ) * (ν + 1) = I * (π : ℂ) * ν + (π : ℂ) * I by ring, exp_add, exp_pi_mul_I]
    ring
  ext i j; fin_cases i <;> fin_cases j <;> simp [hexp, cos_pi_mul_add_one]

/-- **Full-monodromy Stokes factorization**: for `sin (π * ν) ≠ 0`,
`hankelCircuitMatrix ν 2 = -(hankelStokesLower ν * hankelStokesUpper ν)`. -/
theorem hankelCircuitMatrix_two_eq_stokes {ν : ℂ} (hν : sin ((π : ℂ) * ν) ≠ 0) :
    hankelCircuitMatrix ν 2 = -(hankelStokesLower ν * hankelStokesUpper ν) := by
  rw [hankelCircuitMatrix_two hν]
  have hexp : exp (I * (π : ℂ) * ν) * exp (-I * (π : ℂ) * ν) = 1 := by
    rw [← exp_add, show I * (π : ℂ) * ν + -I * (π : ℂ) * ν = 0 by ring, exp_zero]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      hankelStokesLower_apply, hankelStokesUpper_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  all_goals first | linear_combination -4 * cos ((π : ℂ) * ν) ^ 2 * hexp | ring

/-! ### Section 5: Bridge to `Complex.besselK` (Macdonald Formula) -/

/-- Explicit principal power of `I`: `I ^ ν = exp (I * π * ν / 2)`. -/
theorem I_cpow_eq_exp (ν : ℂ) : I ^ ν = exp (I * (π : ℂ) * ν / 2) := by
  rw [cpow_def_of_ne_zero I_ne_zero, log_I]; congr 1; ring

/-- Modified-to-ordinary Bessel rotation identity on `{z : ℂ | 0 < z.re}`:
`I_ν(z) = exp (-I * π * ν / 2) * J_ν(I * z)`. -/
theorem besselI_eq_cpow_neg_mul_besselJ (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    besselI ν z = exp (-I * (π : ℂ) * ν / 2) * besselJ ν (I * z) := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero (fun h0 ↦ by simp [h0] at hz) two_ne_zero
  have hlog : log (I * (z / 2)) = I * (π : ℂ) / 2 + log (z / 2) := by
    have hlt : |arg (z / 2)| < π / 2 :=
      abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simpa [div_ofNat_re] using half_pos hz))
    have hmem : arg I + arg (z / 2) ∈ Set.Ioc (-π) π := by
      rw [arg_I]; rcases abs_lt.mp hlt with ⟨h1, h2⟩
      exact ⟨by linarith [Real.pi_pos], by linarith⟩
    rw [log_mul I_ne_zero hz2 hmem, log_I]; ring
  refine (hasSum_besselI ν z).unique
    (((hasSum_besselJ ν (I * z)).mul_left (exp (-I * (π : ℂ) * ν / 2))).congr_fun fun j ↦ ?_)
  have hcpow : (I * z / 2) ^ (2 * (j : ℂ) + ν) =
      (-1 : ℂ) ^ j * exp (I * (π : ℂ) * ν / 2) * (z / 2) ^ (2 * (j : ℂ) + ν) := by
    rw [mul_div_assoc, cpow_def_of_ne_zero (mul_ne_zero I_ne_zero hz2), cpow_def_of_ne_zero hz2,
      hlog, add_mul, exp_add, show (I * (π : ℂ) / 2) * (2 * (j : ℂ) + ν) =
        (j : ℂ) * ((π : ℂ) * I) + I * (π : ℂ) * ν / 2 by ring, exp_add, exp_nat_mul, exp_pi_mul_I]
  rw [hcpow, mul_div_assoc']
  have hsign : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by rw [← mul_pow]; norm_num
  have hexp : exp (-I * (π : ℂ) * ν / 2) * exp (I * (π : ℂ) * ν / 2) = 1 := by
    rw [← exp_add, show -I * (π : ℂ) * ν / 2 + I * (π : ℂ) * ν / 2 = 0 by ring, exp_zero]
  congr 1
  calc (z / 2) ^ (2 * (j : ℂ) + ν)
      = (exp (-I * (π : ℂ) * ν / 2) * exp (I * (π : ℂ) * ν / 2)) *
          ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) * (z / 2) ^ (2 * (j : ℂ) + ν) := by
        rw [hexp, hsign, one_mul, one_mul]
    _ = _ := by ring

/-- **Macdonald formula in terms of `J_ν(I * z)`**: for `ν : ℝ`, `sin (π * ν) ≠ 0`, `0 < z.re`. -/
theorem besselK_eq_besselJ_mul_I {ν : ℝ} (hν : sin ((π : ℂ) * (ν : ℂ)) ≠ 0)
    {z : ℂ} (hz : 0 < z.re) :
    besselK ν z =
      ((π : ℂ) / 2) *
        (I ^ (ν : ℂ) * besselJ (-(ν : ℂ)) (I * z) - I ^ (-(ν : ℂ)) * besselJ (ν : ℂ) (I * z)) /
        sin ((π : ℂ) * (ν : ℂ)) := by
  have hK := two_mul_sin_pi_mul_besselK ν hz
  have hI_pos := besselI_eq_cpow_neg_mul_besselJ (ν : ℂ) hz
  have hI_neg := besselI_eq_cpow_neg_mul_besselJ (-(ν : ℂ)) hz
  rw [show -I * (π : ℂ) * -(ν : ℂ) / 2 = I * (π : ℂ) * (ν : ℂ) / 2 by ring,
    ← I_cpow_eq_exp (ν : ℂ)] at hI_neg
  rw [show -I * (π : ℂ) * (ν : ℂ) / 2 = I * (π : ℂ) * (-(ν : ℂ)) / 2 by ring,
    ← I_cpow_eq_exp (-(ν : ℂ))] at hI_pos
  rw [hI_neg, hI_pos] at hK; field_simp [hν]; linear_combination hK

/-- **Macdonald–Hankel connection** on `{z : ℂ | 0 < z.re}`:
`K_ν(z) = (π / 2) * I * exp (I * π * ν / 2) * H_ν^{(1)}(I * z)`. -/
theorem besselK_eq_hankelH1NonInt_mul_I {ν : ℝ} (hν : sin ((π : ℂ) * (ν : ℂ)) ≠ 0)
    {z : ℂ} (hz : 0 < z.re) :
    besselK ν z =
      ((π : ℂ) / 2) * I * exp (I * (π : ℂ) * (ν : ℂ) / 2) * hankelH1NonInt (ν : ℂ) (I * z) := by
  rw [besselK_eq_besselJ_mul_I hν hz, hankelH1NonInt_eq hν, I_cpow_eq_exp (ν : ℂ),
    I_cpow_eq_exp (-(ν : ℂ))]
  have hexp : exp (I * (π : ℂ) * (ν : ℂ) / 2) * exp (-I * (π : ℂ) * (ν : ℂ)) =
      exp (I * (π : ℂ) * -(ν : ℂ) / 2) := by rw [← exp_add]; congr 1; ring
  rw [show ((π : ℂ) / 2) * I * exp (I * (π : ℂ) * (ν : ℂ) / 2) *
      ((besselJ (-(ν : ℂ)) (I * z) - exp (-I * (π : ℂ) * (ν : ℂ)) * besselJ (ν : ℂ) (I * z)) /
        (I * sin ((π : ℂ) * (ν : ℂ)))) =
      ((π : ℂ) / 2) * (exp (I * (π : ℂ) * (ν : ℂ) / 2) * besselJ (-(ν : ℂ)) (I * z) -
        (exp (I * (π : ℂ) * (ν : ℂ) / 2) * exp (-I * (π : ℂ) * (ν : ℂ))) *
          besselJ (ν : ℂ) (I * z)) / sin ((π : ℂ) * (ν : ℂ)) by
    field_simp [hν, I_ne_zero], hexp]

/-! ### Section 6: Half-Integer Closed Forms and Non-Vacuity Witnesses -/

/-- Exact half-integer Weber evaluation `Y_{1/2}(z) = -J_{-1/2}(z)` for every `z : ℂ`. -/
theorem besselYNonInt_one_half (z : ℂ) : besselYNonInt (1 / 2) z = -besselJ (-1 / 2) z := by
  rw [besselYNonInt_def, show (π : ℂ) * (1 / 2) = (π : ℂ) / 2 by ring, cos_pi_div_two,
    sin_pi_div_two, zero_mul, zero_sub, div_one, show -(1 / 2 : ℂ) = -1 / 2 by ring]

/-- Explicit real-axis spherical closed form `Y_{1/2}(x) = -√(2 / (π x)) cos x` for `0 < x`. -/
theorem besselYNonInt_one_half_ofReal {x : ℝ} (hx : 0 < x) :
    besselYNonInt (1 / 2) (x : ℂ) = -((Real.sqrt (2 / (π * x)) * Real.cos x : ℝ) : ℂ) := by
  rw [besselYNonInt_one_half, show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Real.ofReal_besselJ_of_pos (-1 / 2) hx, Real.besselJ_neg_one_half hx]

/-- Explicit real-axis closed form `H_{1/2}^{(1)}(x) = -I * √(2 / (π x)) * exp (I * x)`. -/
theorem hankelH1NonInt_one_half_ofReal {x : ℝ} (hx : 0 < x) :
    hankelH1NonInt (1 / 2) (x : ℂ) = -I * (Real.sqrt (2 / (π * x)) : ℂ) * exp (I * (x : ℂ)) := by
  rw [hankelH1NonInt_def, besselYNonInt_one_half_ofReal hx,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Real.ofReal_besselJ_of_pos (1 / 2) hx, Real.besselJ_one_half hx, exp_I_mul_eq]
  push_cast; linear_combination (Real.sqrt (2 / (π * x)) : ℂ) * sin (x : ℂ) * I_sq

/-- Explicit real-axis closed form `H_{1/2}^{(2)}(x) = I * √(2 / (π x)) * exp (-I * x)`. -/
theorem hankelH2NonInt_one_half_ofReal {x : ℝ} (hx : 0 < x) :
    hankelH2NonInt (1 / 2) (x : ℂ) = I * (Real.sqrt (2 / (π * x)) : ℂ) * exp (-I * (x : ℂ)) := by
  rw [hankelH2NonInt_def, besselYNonInt_one_half_ofReal hx,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Real.ofReal_besselJ_of_pos (1 / 2) hx, Real.besselJ_one_half hx, exp_neg_I_mul_eq]
  push_cast; linear_combination (Real.sqrt (2 / (π * x)) : ℂ) * sin (x : ℂ) * I_sq

/-- Non-vacuity witness: `H_{1/2}^{(1)}(1) ≠ 0`. -/
theorem hankelH1NonInt_one_half_one_ne_zero : hankelH1NonInt (1 / 2) 1 ≠ 0 := by
  change hankelH1NonInt (1 / 2) ((1 : ℝ) : ℂ) ≠ 0; rw [hankelH1NonInt_one_half_ofReal zero_lt_one]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
    (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')) (exp_ne_zero _)

/-- Non-vacuity Wronskian witness: `W(J_{1/2}, Y_{1/2})(1) ≠ 0`. -/
theorem wronskian_besselJ_besselYNonInt_one_half_one_ne_zero :
    besselJ (1 / 2) 1 * deriv (besselYNonInt (1 / 2)) 1 -
      deriv (besselJ (1 / 2)) 1 * besselYNonInt (1 / 2) 1 ≠ 0 := by
  have hsin : sin ((π : ℂ) * (1 / 2)) ≠ 0 := by
    rw [show (π : ℂ) * (1 / 2) = (π : ℂ) / 2 by ring, sin_pi_div_two]; exact one_ne_zero
  rw [wronskian_besselJ_besselYNonInt hsin one_mem_slitPlane, mul_one]
  exact div_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)

/-- Positive Stokes witness: at `ν = 1/2`, `hankelStokesMatrix (1 / 2) = 1`. -/
theorem hankelStokesMatrix_one_half : hankelStokesMatrix (1 / 2) = 1 := by
  ext i j; fin_cases i <;> fin_cases j
  · simp
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, hankelStokesMatrix_apply,
      Matrix.one_apply, Fin.reduceEq, ite_false]
    rw [show (π : ℂ) * (1 / 2) = (π : ℂ) / 2 by ring, cos_pi_div_two, mul_zero]
  · simp
  · simp

/-- Negative Stokes witness: at `ν = 1/4`, `hankelStokesMatrix (1 / 4) ≠ 1`. -/
theorem hankelStokesMatrix_one_fourth_ne_one : hankelStokesMatrix (1 / 4) ≠ 1 := by
  intro h; have h01 := congrFun (congrFun h 0) 1
  simp only [hankelStokesMatrix_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
  have hcos : cos ((π : ℂ) * (1 / 4)) ≠ 0 := by
    rw [show (π : ℂ) * (1 / 4) = ((π / 4 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos,
      Real.cos_pi_div_four]
    exact ofReal_ne_zero.mpr (by positivity)
  exact mul_ne_zero (mul_ne_zero two_ne_zero (exp_ne_zero _)) hcos h01

end Complex

end
