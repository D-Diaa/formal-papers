module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import TauCeti.NumberTheory.DirichletCharacter.GaussSum
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Completed.LogDeriv
public import TauCeti.NumberTheory.DirichletCharacter.LValues
public import TauCeti.NumberTheory.DirichletCharacter.PartialSum
public import TauCeti.NumberTheory.DirichletCharacter.Quadratic
public import TauCeti.NumberTheory.LSeries.BoundaryConvergence.Basic
public import TauCeti.NumberTheory.LSeries.Quadratic.Character

import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Cotangent
import TauCeti.NumberTheory.LegendreSymbol.ZModChar

/-!
# Functional-Equation Logarithmic Derivatives and Pólya–Vinogradov Partial Summation

Classical results of Pólya (1918), Davenport (Ch. 9 and Ch. 14), and Montgomery–Vaughan (2007)
relating $L'(0, \chi)/L(0, \chi)$ to $L'(1, \chi)/L(1, \chi)$ via the completed functional equation
and bounding $L'(1, \chi)$ via discrete Abel partial summation and character cancellation.
-/

@[expose] public section
open Complex Filter Finset Topology

namespace NumberTheory.Cyclotomic.PolyaLogDerivat1
/-! ### Part 1: Archimedean Digamma Shift and Functional-Equation Logarithmic Derivative -/
/-- Davenport's archimedean logarithmic-derivative shift $\log(D/\pi) - \gamma - \log 2$. -/
noncomputable def oddDigammaShift (D : ℕ) : ℝ :=
  Real.log ((D : ℝ) / Real.pi) - Real.eulerMascheroniConstant - Real.log 2

/-- Predicate asserting that $\chi$ is a primitive odd quadratic character of conductor $D > 1$. -/
def IsPrimitiveOddQuadratic {D : ℕ} (χ : DirichletCharacter ℂ D) : Prop :=
  1 < D ∧ χ.IsPrimitive ∧ χ.Odd ∧ χ.IsQuadratic

private theorem ne_one_of_odd {D : ℕ} {χ : DirichletCharacter ℂ D} (hodd : χ.Odd) : χ ≠ 1 :=
  fun h1 ↦ by
    rw [DirichletCharacter.Odd, h1, MulChar.one_apply isUnit_one.neg] at hodd
    norm_num at hodd

private theorem oddDigammaShift_eq_log_sub {D : ℕ} (hD : 0 < D) : oddDigammaShift D =
    Real.log (D : ℝ) - (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) := by
  rw [oddDigammaShift, Real.log_div (Nat.cast_pos.mpr hD).ne' Real.pi_pos.ne',
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_pos.ne']
  ring

/-- For $D > 1$, $|\log(D/\pi) - \gamma - \log 2| \le \log D + |\gamma + \log(2\pi)|$. -/
theorem abs_oddDigammaShift_le {D : ℕ} (hD : 1 < D) : |oddDigammaShift D| ≤
    Real.log (D : ℝ) + |Real.eulerMascheroniConstant + Real.log (2 * Real.pi)| := by
  rw [oddDigammaShift_eq_log_sub (by omega : 0 < D)]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hD.le))]

private theorem pos_re_ne_neg_two_mul_nat {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    w ≠ -(2 * (n : ℂ)) := fun hn ↦ by
  have hre := congrArg Complex.re hn
  simp only [neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Archimedean logarithmic derivative at $s = 0$ for an odd Dirichlet character. -/
theorem logDeriv_gammaFactor_odd_zero {D : ℕ} {χ : DirichletCharacter ℂ D} (hodd : χ.Odd) :
    logDeriv χ.gammaFactor 0 =
      ((-(Real.eulerMascheroniConstant) - 2 * Real.log 2 - Real.log Real.pi : ℝ) : ℂ) / 2 := by
  rw [hodd.logDeriv_gammaFactor, zero_add,
    Complex.logDeriv_Gammaℝ (pos_re_ne_neg_two_mul_nat (by norm_num : (0 : ℝ) < (1 : ℂ).re)),
    Complex.digamma_one_half, show Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]]
  push_cast
  ring

/-- Archimedean logarithmic derivative at $s = 1$ for an odd Dirichlet character. -/
theorem logDeriv_gammaFactor_odd_one {D : ℕ} {χ : DirichletCharacter ℂ D} (hodd : χ.Odd) :
    logDeriv χ.gammaFactor 1 =
      ((-(Real.eulerMascheroniConstant) - Real.log Real.pi : ℝ) : ℂ) / 2 := by
  rw [hodd.logDeriv_gammaFactor, show (1 : ℂ) + 1 = 2 by norm_num,
    Complex.logDeriv_Gammaℝ (pos_re_ne_neg_two_mul_nat (by norm_num : (0 : ℝ) < (2 : ℂ).re)),
    show (2 : ℂ) / 2 = 1 by norm_num, Complex.digamma_one]
  push_cast
  ring

/-- Archimedean logarithmic-derivative sum at $s = 0$ and $s = 1$ for an odd character. -/
theorem logDeriv_gammaFactor_odd_zero_add_one {D : ℕ} {χ : DirichletCharacter ℂ D} (hodd : χ.Odd) :
    logDeriv χ.gammaFactor 0 + logDeriv χ.gammaFactor 1 =
      ((Real.log (1 / Real.pi) - Real.eulerMascheroniConstant - Real.log 2 : ℝ) : ℂ) := by
  rw [logDeriv_gammaFactor_odd_zero hodd, logDeriv_gammaFactor_odd_one hodd,
    Real.log_div one_ne_zero Real.pi_pos.ne', Real.log_one]
  push_cast
  ring

private theorem gammaℝ_ne_zero_of_re_pos {w : ℂ} (hw : 0 < w.re) : Complex.Gammaℝ w ≠ 0 := by
  rw [← (DirichletCharacter.even_one : (1 : DirichletCharacter ℂ 1).Even).gammaFactor_def w]
  exact DirichletCharacter.gammaFactor_ne_zero_of_re_pos (1 : DirichletCharacter ℂ 1) hw

private theorem completed_zero_and_one_of_odd {D : ℕ} [NeZero D] (hD : 1 < D)
    {χ : DirichletCharacter ℂ D} (hodd : χ.Odd) :
    χ.completedLFunction 0 = χ.LFunction 0 ∧
      χ.completedLFunction 1 = ((Real.pi : ℂ))⁻¹ * χ.LFunction 1 := by
  have hD1 : D ≠ 1 := by omega
  have h0 := χ.LFunction_eq_completed_div_gammaFactor 0 (Or.inr hD1)
  rw [hodd.gammaFactor_def, zero_add, Complex.Gammaℝ_one, div_one] at h0
  have h1 := χ.LFunction_eq_completed_div_gammaFactor 1 (Or.inr hD1)
  have hΓ2 : Complex.Gammaℝ 2 = ((Real.pi : ℂ))⁻¹ := by
    rw [Complex.Gammaℝ_def, show (2 : ℂ) / 2 = 1 by norm_num,
      show -(2 : ℂ) / 2 = (-1 : ℂ) by norm_num, Complex.Gamma_one, mul_one, Complex.cpow_neg_one]
  rw [hodd.gammaFactor_def, show (1 : ℂ) + 1 = 2 by norm_num, hΓ2] at h1
  exact ⟨h0.symm, by rw [h1, mul_div_cancel₀ _ (inv_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))]⟩

private theorem differentiableAt_gammaFactor_odd {D : ℕ} {χ : DirichletCharacter ℂ D}
    (hodd : χ.Odd) {s : ℂ} (hs : -1 < s.re) : DifferentiableAt ℂ χ.gammaFactor s := by
  have hev : (1 : DirichletCharacter ℂ 1).Even := DirichletCharacter.even_one
  have hs1 : 0 < (s + 1).re := by linarith [Complex.add_re s 1, Complex.one_re]
  have hdiff : DifferentiableAt ℂ Complex.Gammaℝ (s + 1) := by
    rw [show Complex.Gammaℝ = (1 : DirichletCharacter ℂ 1).gammaFactor from
      (funext hev.gammaFactor_def).symm]
    exact (DirichletCharacter.analyticAt_gammaFactor_of_re_pos _ hs1).differentiableAt
  rw [show χ.gammaFactor = fun z : ℂ ↦ Complex.Gammaℝ (z + 1) from funext hodd.gammaFactor_def]
  exact hdiff.comp s (differentiableAt_id.add_const 1)

/-- Completed logarithmic-derivative splitting on $\mathrm{Re}(s) > -1$ for odd $\chi$. -/
theorem logDeriv_completedLFunction_of_odd {D : ℕ} [NeZero D] (hD : 1 < D)
    {χ : DirichletCharacter ℂ D} (hodd : χ.Odd) (s : ℂ) (hs : -1 < s.re) (hL : χ.LFunction s ≠ 0) :
    logDeriv χ.completedLFunction s = logDeriv χ.gammaFactor s + logDeriv χ.LFunction s := by
  have hD1 : D ≠ 1 := by omega
  have heq : χ.completedLFunction =ᶠ[𝓝 s] χ.gammaFactor * χ.LFunction := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    have hz1 : 0 < (z + 1).re := by linarith [show -1 < z.re from hz, Complex.add_re z 1, one_re]
    rw [Pi.mul_apply, χ.LFunction_eq_completed_div_gammaFactor z (Or.inr hD1),
      mul_div_cancel₀ _ ((hodd.gammaFactor_def z) ▸ gammaℝ_ne_zero_of_re_pos hz1)]
  have hs1 : 0 < (s + 1).re := by linarith [Complex.add_re s 1, Complex.one_re]
  rw [(logDeriv_congr_nhds heq).eq_of_nhds]
  exact logDeriv_mul s ((hodd.gammaFactor_def s) ▸ gammaℝ_ne_zero_of_re_pos hs1) hL
    (differentiableAt_gammaFactor_odd hodd hs)
    (DirichletCharacter.differentiable_LFunction (ne_one_of_odd hodd) s)

/-- Logarithmic differentiation of the completed functional equation for quadratic $\chi$. -/
theorem neg_logDeriv_completedLFunction_one_sub {D : ℕ} [NeZero D] (hD : 1 < D)
    {χ : DirichletCharacter ℂ D} (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic) (s : ℂ)
    (hΛ : χ.completedLFunction s ≠ 0) : -logDeriv χ.completedLFunction (1 - s) =
      ((Real.log (D : ℝ) : ℝ) : ℂ) + logDeriv χ.completedLFunction s := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hχ1 : χ ≠ 1 := fun h1 ↦ by
    rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at hprim
    omega
  let g : ℂ → ℂ := fun z ↦ Complex.exp ((id z - 1 / 2) * Complex.log (D : ℂ)) * χ.rootNumber
  have hfe : (fun z : ℂ ↦ χ.completedLFunction (1 - z)) = g * χ.completedLFunction := by
    ext z
    rw [Pi.mul_apply, hprim.completedLFunction_one_sub z, hquad.inv]
    simp only [g, id_eq, cpow_def_of_ne_zero hD_ne, mul_comm (Complex.log (D : ℂ))]
  have hlhs : logDeriv (fun z : ℂ ↦ χ.completedLFunction (1 - z)) s =
      -logDeriv χ.completedLFunction (1 - s) := by
    have hcomp := ((DirichletCharacter.differentiable_completedLFunction hχ1 (1 - s)).hasDerivAt
      |>.comp s ((hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s))).deriv
    rw [Function.comp_def, zero_sub, mul_neg, mul_one] at hcomp
    rw [logDeriv_apply, logDeriv_apply, hcomp, neg_div]
  have hg_ne : g s ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (DirichletCharacter.rootNumber_ne_zero hprim)
  have hgd := (((hasDerivAt_id s).sub_const (1 / 2 : ℂ)).mul_const
    (Complex.log (D : ℂ))).cexp.mul_const χ.rootNumber
  have hlogg : logDeriv g s = ((Real.log (D : ℝ) : ℝ) : ℂ) := by
    have hd_val : deriv g s = g s * Complex.log (D : ℂ) := by
      rw [hgd.deriv]
      simp only [g]
      ring
    rw [logDeriv_apply, hd_val, mul_div_cancel_left₀ _ hg_ne, ← Complex.ofReal_natCast,
      Complex.ofReal_log hD_pos.le]
  rw [← hlhs, hfe, logDeriv_mul s hg_ne hΛ hgd.differentiableAt
    (DirichletCharacter.differentiable_completedLFunction hχ1 s), hlogg]

/-- Davenport's exact functional-equation logarithmic derivative identity at $s = 0$ and $s = 1$. -/
theorem neg_logDeriv_zero_sub_one_eq_oddDigammaShift {D : ℕ} [NeZero D] (hD : 1 < D)
    {χ : DirichletCharacter ℂ D} (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hquad : χ.IsQuadratic)
    (hL0 : χ.LFunction 0 ≠ 0) (hL1 : χ.LFunction 1 ≠ 0) :
    -logDeriv χ.LFunction 0 - logDeriv χ.LFunction 1 = (oddDigammaShift D : ℂ) := by
  have hΛ1 : χ.completedLFunction 1 ≠ 0 := fun h0 ↦ by
    have hrel := χ.LFunction_eq_completed_div_gammaFactor 1 (Or.inr (by omega))
    rw [h0, zero_div] at hrel
    exact hL1 hrel
  have hfe := neg_logDeriv_completedLFunction_one_sub hD hprim hquad 1 hΛ1
  rw [sub_self, logDeriv_completedLFunction_of_odd hD hodd 0 (by norm_num) hL0,
    logDeriv_completedLFunction_of_odd hD hodd 1 (by norm_num) hL1] at hfe
  have harch := logDeriv_gammaFactor_odd_zero_add_one hodd
  rw [oddDigammaShift, div_eq_mul_one_div, Real.log_mul (Nat.cast_pos.mpr (by omega)).ne'
    (one_div_pos.mpr Real.pi_pos).ne']
  simp only [Complex.ofReal_add, Complex.ofReal_sub] at harch ⊢
  linear_combination hfe + harch

/-- Sum form $L'(0,\chi)/L(0,\chi) + L'(1,\chi)/L(1,\chi) = \gamma + \log(2\pi) - \log D$. -/
theorem logDeriv_zero_add_one_eq_eulerMascheroni_sub_log {D : ℕ} [NeZero D] (hD : 1 < D)
    {χ : DirichletCharacter ℂ D} (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hquad : χ.IsQuadratic)
    (hL0 : χ.LFunction 0 ≠ 0) (hL1 : χ.LFunction 1 ≠ 0) :
    logDeriv χ.LFunction 0 + logDeriv χ.LFunction 1 =
      ((Real.eulerMascheroniConstant + Real.log (2 * Real.pi) - Real.log (D : ℝ) : ℝ) : ℂ) := by
  have hid := neg_logDeriv_zero_sub_one_eq_oddDigammaShift hD hprim hodd hquad hL0 hL1
  rw [oddDigammaShift_eq_log_sub (by omega : 0 < D)] at hid
  simp only [Complex.ofReal_add, Complex.ofReal_sub] at hid ⊢
  linear_combination -hid

/-- Two-sided bounds between $|L'(0,\chi)/L(0,\chi)|$ and $|L'(1,\chi)/L(1,\chi)|$. -/
theorem norm_logDeriv_zero_bounds_of_functionalEq {D : ℕ} [NeZero D] (hD : 1 < D)
    {χ : DirichletCharacter ℂ D} (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hquad : χ.IsQuadratic)
    (hL0 : χ.LFunction 0 ≠ 0) (hL1 : χ.LFunction 1 ≠ 0) :
    ‖logDeriv χ.LFunction 1‖ -
        (Real.log (D : ℝ) + |Real.eulerMascheroniConstant + Real.log (2 * Real.pi)|) ≤
      ‖logDeriv χ.LFunction 0‖ ∧ ‖logDeriv χ.LFunction 0‖ ≤ ‖logDeriv χ.LFunction 1‖ +
      Real.log (D : ℝ) + |Real.eulerMascheroniConstant + Real.log (2 * Real.pi)| := by
  have hid := neg_logDeriv_zero_sub_one_eq_oddDigammaShift hD hprim hodd hquad hL0 hL1
  have hshift := abs_oddDigammaShift_le hD
  have hnorm_sum : ‖logDeriv χ.LFunction 0 + logDeriv χ.LFunction 1‖ = |oddDigammaShift D| := by
    rw [show logDeriv χ.LFunction 0 + logDeriv χ.LFunction 1 = -(oddDigammaShift D : ℂ) by
      linear_combination -hid, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have ht1 : ‖logDeriv χ.LFunction 1‖ ≤
      ‖logDeriv χ.LFunction 0 + logDeriv χ.LFunction 1‖ + ‖logDeriv χ.LFunction 0‖ := by
    simpa [add_sub_cancel_left] using
      norm_sub_le (logDeriv χ.LFunction 0 + logDeriv χ.LFunction 1) (logDeriv χ.LFunction 0)
  have ht0 : ‖logDeriv χ.LFunction 0‖ ≤
      ‖logDeriv χ.LFunction 0 + logDeriv χ.LFunction 1‖ + ‖logDeriv χ.LFunction 1‖ := by
    simpa [add_sub_cancel_right] using
      norm_sub_le (logDeriv χ.LFunction 0 + logDeriv χ.LFunction 1) (logDeriv χ.LFunction 1)
  exact ⟨by linarith, by linarith⟩

/-- For every primitive odd character $\chi$ of conductor $D > 1$, $L(0, \chi) = -B_{1, \chi}$. -/
theorem LFunction_zero_eq_neg_generalizedBernoulli_one {D : ℕ} [NeZero D] (hD : 1 < D)
    {χ : DirichletCharacter ℂ D} (hprim : χ.IsPrimitive) (hodd : χ.Odd) :
    χ.LFunction 0 = -χ.generalizedBernoulli 1 := by
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hinv_odd : DirichletCharacter.Odd (χ⁻¹ : DirichletCharacter ℂ D) := by
    rw [DirichletCharacter.Odd, MulChar.inv_apply_eq_inv', hodd, inv_neg, inv_one]
  have hcot := DirichletCharacter.two_mul_LFunction_one_eq_sum_mul_cot χ⁻¹ hinv_odd
  have hsum := hprim.sum_inv_mul_pi_mul_cot (dvd_refl D) (ne_one_of_odd hodd)
  simp only [ZMod.natCast_zmod_val] at hsum
  simp_rw [div_mul_eq_mul_div] at hcot
  rw [← Finset.sum_div, hsum] at hcot
  have hL1_inv : (χ⁻¹ : DirichletCharacter ℂ D).LFunction 1 = (Real.pi : ℂ) * Complex.I /
      (D : ℂ) * gaussSum χ⁻¹ ZMod.stdAddChar * χ.generalizedBernoulli 1 := by
    field_simp [hD_ne] at hcot ⊢
    exact hcot
  have hfe := hprim.completedLFunction_one_sub 1
  rw [sub_self] at hfe
  have hroot : (D : ℂ) ^ ((1 : ℂ) - 1 / 2) * χ.rootNumber =
      gaussSum χ ZMod.stdAddChar / Complex.I := by
    have hpow_pos : (D : ℂ) ^ (1 / 2 : ℂ) ≠ 0 :=
      (cpow_def_of_ne_zero hD_ne (1 / 2 : ℂ)) ▸ Complex.exp_ne_zero _
    rw [show (1 : ℂ) - 1 / 2 = (1 / 2 : ℂ) by norm_num, DirichletCharacter.rootNumber]
    simp only [hodd.not_even, ↓reduceIte, pow_one]
    field_simp [hpow_pos, Complex.I_ne_zero]
  have hgprod := DirichletCharacter.gaussSum_mul_gaussSum_inv_eq_neg_one_mul_card_of_isPrimitive
    hprim (ZMod.isPrimitive_stdAddChar D)
  rw [ZMod.card, hodd] at hgprod
  rw [(completed_zero_and_one_of_odd hD hodd).1.symm, hfe, hroot,
    (completed_zero_and_one_of_odd hD hinv_odd).2, hL1_inv, show
      gaussSum χ ZMod.stdAddChar / Complex.I * (((Real.pi : ℂ))⁻¹ * ((Real.pi : ℂ) * Complex.I /
        (D : ℂ) * gaussSum χ⁻¹ ZMod.stdAddChar * χ.generalizedBernoulli 1)) =
      (gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar) * (((Real.pi : ℂ))⁻¹ *
        (Real.pi : ℂ) * (Complex.I / Complex.I) / (D : ℂ)) * χ.generalizedBernoulli 1 by ring,
    hgprod]
  field_simp [hpi_ne, Complex.I_ne_zero, hD_ne]

/-- Nonvanishing of $L(0, \chi)$ for every primitive odd character $\chi$ of conductor $D > 1$. -/
theorem LFunction_zero_ne_zero_of_odd {D : ℕ} [NeZero D] (hD : 1 < D)
    {χ : DirichletCharacter ℂ D} (hprim : χ.IsPrimitive) (hodd : χ.Odd) : χ.LFunction 0 ≠ 0 := by
  rw [LFunction_zero_eq_neg_generalizedBernoulli_one hD hprim hodd, neg_ne_zero]
  exact DirichletCharacter.generalizedBernoulli_one_ne_zero χ hprim hodd

/-- Unconditional Davenport logarithmic-derivative identity for primitive odd quadratic $\chi$. -/
theorem neg_logDeriv_zero_sub_one_of_oddQuad {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}
    (hχ : IsPrimitiveOddQuadratic χ) :
    -logDeriv χ.LFunction 0 - logDeriv χ.LFunction 1 = (oddDigammaShift D : ℂ) := by
  rcases hχ with ⟨hD, hprim, hodd, hquad⟩
  exact neg_logDeriv_zero_sub_one_eq_oddDigammaShift hD hprim hodd hquad
    (LFunction_zero_ne_zero_of_odd hD hprim hodd)
    (DirichletCharacter.LFunction_apply_one_ne_zero (ne_one_of_odd hodd))

/-- Value relation $L(1, \chi) = \frac{\pi}{\sqrt{D}}|L(0, \chi)|$ for odd quadratic $\chi$. -/
theorem LFunction_one_eq_pi_div_sqrt_mul_norm {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}
    (hχ : IsPrimitiveOddQuadratic χ) :
    χ.LFunction 1 = ((Real.pi / Real.sqrt (D : ℝ) * ‖χ.LFunction 0‖ : ℝ) : ℂ) := by
  rcases hχ with ⟨hD, hprim, hodd, hquad⟩
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hre_pos, him_zero⟩ :=
    Complex.pos_iff.mp (DirichletCharacter.LFunction_apply_one_pos hquad (ne_one_of_odd hodd))
  have hext : χ.LFunction 1 = (((χ.LFunction 1).re : ℝ) : ℂ) := Complex.ext rfl him_zero.symm
  have hnorm_re : ‖χ.LFunction 1‖ = (χ.LFunction 1).re := by
    conv_lhs => rw [hext]
    rw [Complex.norm_real, Real.norm_of_nonneg hre_pos.le]
  have hfe := congrArg norm (hprim.completedLFunction_one_sub 1)
  obtain ⟨hc0, hc1⟩ := completed_zero_and_one_of_odd hD hodd
  rw [sub_self, hquad.inv, norm_mul, norm_mul, DirichletCharacter.norm_rootNumber hprim, mul_one,
    hc0, hc1, norm_mul, show ‖(D : ℂ) ^ ((1 : ℂ) - 1 / 2)‖ = Real.sqrt (D : ℝ) by
      rw [show (1 : ℂ) - 1 / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hD_pos, Complex.ofReal_re, Real.sqrt_eq_rpow],
    norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hfe
  have hsolve : ‖χ.LFunction 1‖ = Real.pi / Real.sqrt (D : ℝ) * ‖χ.LFunction 0‖ := by
    field_simp [(Real.sqrt_pos.mpr hD_pos).ne', Real.pi_ne_zero] at hfe ⊢
    linarith
  rw [hext, ← hnorm_re, hsolve]

/-! ### Part 2: Finite Character Sums, Orthogonality, Periodicity, and Pólya–Vinogradov -/

/-- Finite partial character sum $S_\chi(N) = \sum_{n=1}^N \chi(n)$. -/
def partialCharSum {D : ℕ} (χ : DirichletCharacter ℂ D) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, χ n

/-- At $N = 0$, the partial character sum vanishes. -/
@[scoped simp] theorem partialCharSum_zero {D : ℕ} (χ : DirichletCharacter ℂ D) :
    partialCharSum χ 0 = 0 := by simp [partialCharSum]

/-- At $N = 1$, the partial character sum equals $\chi(1)$. -/
@[scoped simp] theorem partialCharSum_one {D : ℕ} (χ : DirichletCharacter ℂ D) :
    partialCharSum χ 1 = χ 1 := by simp [partialCharSum]

/-- One-step recurrence $S_\chi(N + 1) = S_\chi(N) + \chi(N + 1)$. -/
theorem partialCharSum_succ {D : ℕ} (χ : DirichletCharacter ℂ D) (N : ℕ) :
    partialCharSum χ (N + 1) = partialCharSum χ N + χ (N + 1) := by
  rw [partialCharSum, partialCharSum, Finset.sum_Icc_succ_top (Nat.le_add_left 1 N),
    Nat.cast_add, Nat.cast_one]

private theorem three_le_of_ne_one {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D} (hχ : χ ≠ 1) :
    3 ≤ D := by
  by_contra hlt
  have hle2 : D ≤ 2 := by omega
  have hpos : 0 < D := NeZero.pos D
  interval_cases D
  · exact hχ (Subsingleton.elim χ 1)
  · refine hχ (MulChar.ext fun u ↦ ?_)
    rcases u with ⟨x, inv, hm, hv⟩
    have hlt2 : x.val < 2 := ZMod.val_lt x
    interval_cases hxv : x.val
    · rw [(ZMod.val_eq_zero x).mp hxv, zero_mul] at hm
      exact absurd hm zero_ne_one
    · have hx1 : x = 1 := (ZMod.natCast_zmod_val x).symm.trans (by rw [hxv, Nat.cast_one])
      have hu1 : (⟨x, inv, hm, hv⟩ : (ZMod 2)ˣ) = 1 := Units.ext hx1
      rw [hu1, Units.val_one, map_one, map_one]

/-- Complete-period orthogonality $S_\chi(D) = 0$ for every nonprincipal character $\chi \neq 1$. -/
theorem partialCharSum_conductor_eq_zero {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}
    (hχ : χ ≠ 1) : partialCharSum χ D = 0 := by
  have h3 := three_le_of_ne_one hχ
  have hD1 : D ≠ 1 := by omega
  rw [partialCharSum, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sub _ (by omega : 1 ≤ D + 1), Finset.sum_range_succ,
    DirichletCharacter.sum_range_level_eq_zero χ hχ, ZMod.natCast_self, χ.map_zero' hD1,
    add_zero, Finset.sum_range_one, Nat.cast_zero, χ.map_zero' hD1, sub_self]

/-- Periodicity $S_\chi(N + k D) = S_\chi(N)$ for every nonprincipal character $\chi \neq 1$. -/
theorem partialCharSum_add_mul_conductor {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}
    (hχ : χ ≠ 1) (N k : ℕ) : partialCharSum χ (N + k * D) = partialCharSum χ N := by
  have h3 := three_le_of_ne_one hχ
  have hD1 : D ≠ 1 := by omega
  have hmod_sum (m : ℕ) : partialCharSum χ m = ∑ j ∈ Finset.range ((m + 1) % D), χ j := by
    rw [partialCharSum, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sub _ (by omega : 1 ≤ m + 1), Finset.sum_range_one, Nat.cast_zero,
      χ.map_zero' hD1, sub_zero, DirichletCharacter.sum_range_eq_sum_range_mod χ hχ]
  rw [hmod_sum, hmod_sum, show N + k * D + 1 = (N + 1) + k * D by ring,
    Nat.add_mul_mod_self_right]

private theorem log_succ_sub_log_bounds {k : ℕ} (hk : 1 ≤ k) :
    (((k + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ∧
      Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ (k : ℝ)⁻¹ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hlo := Real.add_one_le_exp (Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)))
  have hhi := Real.add_one_le_exp (Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)))
  rw [Real.exp_log (div_pos hk_pos hk1_pos), Real.log_div hk_pos.ne' hk1_pos.ne'] at hlo
  rw [Real.exp_log (div_pos hk1_pos hk_pos), Real.log_div hk1_pos.ne' hk_pos.ne'] at hhi
  have h1 : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = (((k + 1 : ℕ) : ℝ))⁻¹ := by
    push_cast
    field_simp
    ring
  have h2 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = (k : ℝ)⁻¹ := by
    push_cast
    field_simp
    ring
  exact ⟨by linarith, by linarith⟩

private theorem norm_exp_two_mul_I_sub_one (θ : ℝ) :
    ‖Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin θ| := by
  have h2θ : (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hsplit : Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1 =
      Complex.exp ((θ : ℂ) * Complex.I) *
        (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, h2θ,
      show (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]
  have hsin : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I) =
      2 * Complex.I * Complex.sin (θ : ℂ) := by
    rw [Complex.sin, neg_mul]
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  rw [hsplit, hsin, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, ← Complex.ofReal_sin, Complex.norm_real,
    Real.norm_eq_abs]

private theorem sum_Icc_inv_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ a ∈ Finset.Icc 1 M, (a : ℝ)⁻¹ ≤ 1 + Real.log (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simp [Real.log_one]
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    linarith [(log_succ_sub_log_bounds hk).1]

private theorem sum_Icc_inv_sin_le {D : ℕ} (hD : 2 ≤ D) :
    ∑ a ∈ Finset.Icc 1 (D - 1), (Real.sin (Real.pi * (a : ℝ) / (D : ℝ)))⁻¹ ≤
      (D : ℝ) * (1 + Real.log (D : ℝ)) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsplit : Finset.Icc 1 (D - 1) = Finset.Icc 1 (D / 2) ∪ Finset.Icc (D / 2 + 1) (D - 1) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (D / 2)) (Finset.Icc (D / 2 + 1) (D - 1)) :=
    Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ by
      simp only [Finset.mem_Icc] at ha₁ ha₂
      omega
  have hbij : ∑ a ∈ Finset.Icc (D / 2 + 1) (D - 1), (Real.sin (Real.pi * (a : ℝ) / (D : ℝ)))⁻¹ =
      ∑ b ∈ Finset.Icc 1 (D - 1 - D / 2), (Real.sin (Real.pi * (b : ℝ) / (D : ℝ)))⁻¹ := by
    refine Finset.sum_nbij (fun a ↦ D - a)
      (fun a ha ↦ by simp only [Finset.mem_Icc] at ha ⊢
                     omega)
      (fun a₁ ha₁ a₂ ha₂ heq ↦ by simp only [Finset.mem_coe, Finset.mem_Icc] at ha₁ ha₂
                                  dsimp only at heq
                                  omega)
      (fun b hb ↦ ?_) (fun a ha ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_Icc] at hb
      refine ⟨D - b, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only
      omega
    · simp only [Finset.mem_Icc] at ha
      rw [show Real.pi * ((D - a : ℕ) : ℝ) / (D : ℝ) = Real.pi - Real.pi * (a : ℝ) / (D : ℝ) by
        rw [Nat.cast_sub (by omega : a ≤ D)]
        field_simp [hD_pos.ne'], Real.sin_pi_sub]
  have hupper : ∑ a ∈ Finset.Icc (D / 2 + 1) (D - 1), (Real.sin (Real.pi * (a : ℝ) / (D : ℝ)))⁻¹ ≤
      ∑ b ∈ Finset.Icc 1 (D / 2), (Real.sin (Real.pi * (b : ℝ) / (D : ℝ)))⁻¹ := by
    rw [hbij]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (fun b hb ↦ by simp only [Finset.mem_Icc] at hb ⊢
                     omega) (fun b hb _ ↦ ?_)
    simp only [Finset.mem_Icc] at hb
    have hb0 : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbd : (b : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : b ≤ D)
    exact inv_nonneg.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      ((div_le_iff₀ hD_pos).mpr (by nlinarith [Real.pi_pos])))
  have hjordan : ∑ a ∈ Finset.Icc 1 (D / 2), (Real.sin (Real.pi * (a : ℝ) / (D : ℝ)))⁻¹ ≤
      ∑ a ∈ Finset.Icc 1 (D / 2), (D : ℝ) / (2 * (a : ℝ)) := by
    refine Finset.sum_le_sum fun a ha ↦ ?_
    simp only [Finset.mem_Icc] at ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2a : (2 : ℝ) * (a : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 2 * a ≤ D)
    have h := Real.mul_le_sin (by positivity)
      ((div_le_div_iff₀ hD_pos two_pos).mpr (by nlinarith [Real.pi_pos]) :
        Real.pi * (a : ℝ) / (D : ℝ) ≤ Real.pi / 2)
    have hlin : 2 / Real.pi * (Real.pi * (a : ℝ) / (D : ℝ)) = 2 * (a : ℝ) / (D : ℝ) := by
      field_simp [Real.pi_ne_zero]
    have hsin_ge : 2 * (a : ℝ) / (D : ℝ) ≤ Real.sin (Real.pi * (a : ℝ) / (D : ℝ)) := by linarith
    simpa [inv_div] using inv_anti₀ (by positivity) hsin_ge
  have hM1 : 1 ≤ D / 2 := by omega
  have hlog_le : Real.log ((D / 2 : ℕ) : ℝ) ≤ Real.log (D : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hM1) (by exact_mod_cast Nat.div_le_self D 2)
  have hsum_split : ∑ a ∈ Finset.Icc 1 (D - 1), (Real.sin (Real.pi * (a : ℝ) / (D : ℝ)))⁻¹ =
      (∑ a ∈ Finset.Icc 1 (D / 2), (Real.sin (Real.pi * (a : ℝ) / (D : ℝ)))⁻¹) +
        ∑ a ∈ Finset.Icc (D / 2 + 1) (D - 1), (Real.sin (Real.pi * (a : ℝ) / (D : ℝ)))⁻¹ := by
    rw [hsplit, Finset.sum_union hdisj]
  have hfactor : 2 * ∑ a ∈ Finset.Icc 1 (D / 2), (D : ℝ) / (2 * (a : ℝ)) =
      (D : ℝ) * ∑ a ∈ Finset.Icc 1 (D / 2), (a : ℝ)⁻¹ := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  linarith [mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log hM1) hD_pos.le,
    mul_le_mul_of_nonneg_left (add_le_add_left hlog_le 1) hD_pos.le]

private theorem sum_zmod_eq_sum_range {D : ℕ} [NeZero D] (g : ZMod D → ℂ) :
    ∑ x : ZMod D, g x = ∑ a ∈ Finset.range D, g a :=
  Finset.sum_nbij ZMod.val (fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x))
    (fun _ _ _ _ hval ↦ ZMod.val_injective D hval)
    (fun a ha ↦ ⟨(a : ZMod D), Finset.mem_coe.mpr (Finset.mem_univ _),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_coe.mp ha))⟩)
    (fun x _ ↦ by rw [ZMod.natCast_zmod_val])

/-- Pólya–Vinogradov inequality $|S_\chi(N)| \le \sqrt{D}\,(1 + \log D)$ for primitive $\chi$. -/
theorem norm_partialCharSum_le_polyaVinogradov {D : ℕ} [NeZero D] (hD : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} (hprim : χ.IsPrimitive) (N : ℕ) :
    ‖partialCharSum χ N‖ ≤ Real.sqrt (D : ℝ) * (1 + Real.log (D : ℝ)) := by
  have hD1 : D ≠ 1 := by omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  let e : AddChar (ZMod D) ℂ := ZMod.stdAddChar
  have hg_norm : ‖gaussSum χ⁻¹ e‖ = Real.sqrt (D : ℝ) :=
    hprim.inv.norm_gaussSum (ZMod.isPrimitive_stdAddChar D)
  have hpt (n : ℕ) : χ n * gaussSum χ⁻¹ e = ∑ x : ZMod D, χ⁻¹ x * e ((n : ZMod D) * x) := by
    have hgs := gaussSum_mulShift_of_isPrimitive e hprim.inv (n : ZMod D)
    rw [inv_inv] at hgs
    simpa [e, gaussSum, AddChar.mulShift_apply] using hgs.symm
  have hident : partialCharSum χ N * gaussSum χ⁻¹ e =
      ∑ a ∈ Finset.Icc 1 (D - 1),
        χ⁻¹ a * ∑ n ∈ Finset.Icc 1 N, e ((n : ZMod D) * (a : ZMod D)) := by
    rw [partialCharSum, Finset.sum_mul]
    simp_rw [hpt]
    rw [Finset.sum_comm, show (∑ x : ZMod D, ∑ n ∈ Finset.Icc 1 N, χ⁻¹ x * e ((n : ZMod D) * x)) =
        ∑ x : ZMod D, χ⁻¹ x * ∑ n ∈ Finset.Icc 1 N, e ((n : ZMod D) * x) from
      Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm, sum_zmod_eq_sum_range]
    have hrange : Finset.range D = insert 0 (Finset.Icc 1 (D - 1)) := by
      ext a
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp [DirichletCharacter.map_zero' χ⁻¹ hD1]
  have hnorm_e (x : ZMod D) : ‖e x‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by
    rw [← e.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one])
    (by omega : D ≠ 0)
  have hgeom (a : ℕ) (ha : a ∈ Finset.Icc 1 (D - 1)) :
      ‖∑ n ∈ Finset.Icc 1 N, e ((n : ZMod D) * (a : ZMod D))‖ ≤
        (Real.sin (Real.pi * (a : ℝ) / (D : ℝ)))⁻¹ := by
    simp only [Finset.mem_Icc] at ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha.1
    have ha_lt : (a : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : a < D)
    have hsin_pos : 0 < Real.sin (Real.pi * (a : ℝ) / (D : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity)
        ((div_lt_iff₀ hD_pos).mpr (by nlinarith [Real.pi_pos]))
    have hdenom : ‖e (a : ZMod D) - 1‖ = 2 * Real.sin (Real.pi * (a : ℝ) / (D : ℝ)) := by
      have hexp_a : e (a : ZMod D) =
          Complex.exp (((2 * (Real.pi * (a : ℝ) / (D : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        dsimp [e]
        rw [← Int.cast_natCast a, ZMod.stdAddChar_coe]
        congr 1
        push_cast
        ring
      rw [hexp_a, norm_exp_two_mul_I_sub_one, abs_of_pos hsin_pos]
    have hea_ne : e (a : ZMod D) ≠ 1 := fun h1 ↦ by
      rw [h1, sub_self, norm_zero] at hdenom
      linarith
    have hreindex : ∑ n ∈ Finset.Icc 1 N, e ((n : ZMod D) * (a : ZMod D)) =
        e (a : ZMod D) * ∑ k ∈ Finset.range N, (e (a : ZMod D)) ^ k := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, e.map_add_eq_mul, ← nsmul_eq_mul,
        e.map_nsmul_eq_pow]
    rw [hreindex, norm_mul, hnorm_e, one_mul, geom_sum_eq hea_ne, norm_div, hdenom]
    have hnum : ‖e (a : ZMod D) ^ N - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, hnorm_e, one_pow, norm_one]
      norm_num
    have hdiv := div_le_div_of_nonneg_right hnum
      (by positivity : 0 ≤ 2 * Real.sin (Real.pi * (a : ℝ) / (D : ℝ)))
    have hsimp : 2 / (2 * Real.sin (Real.pi * (a : ℝ) / (D : ℝ))) =
        (Real.sin (Real.pi * (a : ℝ) / (D : ℝ)))⁻¹ := by field_simp [hsin_pos.ne']
    linarith
  have hprod_le : ‖partialCharSum χ N‖ * Real.sqrt (D : ℝ) ≤ (D : ℝ) * (1 + Real.log (D : ℝ)) := by
    rw [← hg_norm, ← norm_mul, hident]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a ha ↦ ?_).trans (sum_Icc_inv_sin_le hD))
    rw [norm_mul]
    exact (mul_le_mul (DirichletCharacter.norm_le_one χ⁻¹ _) (hgeom a ha)
      (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  rw [show (D : ℝ) * (1 + Real.log (D : ℝ)) =
    Real.sqrt (D : ℝ) * (1 + Real.log (D : ℝ)) * Real.sqrt (D : ℝ) by
      rw [mul_right_comm, Real.mul_self_sqrt hD_pos.le]] at hprod_le
  exact le_of_mul_le_mul_right hprod_le (Real.sqrt_pos.mpr hD_pos)

/-! ### Part 3: Discrete Abel Partial Summation and Bounds on $L'(1, \chi)$ -/

/-- Finite logarithmically weighted character series $\sum_{n=1}^M \chi(n)\,\frac{\log n}{n}$. -/
noncomputable def finiteLogDirichletSum {D : ℕ} (χ : DirichletCharacter ℂ D) (M : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 M, χ n * ((Real.log (n : ℝ) / (n : ℝ) : ℝ) : ℂ)

/-- At $M = 0$, the finite logarithmic Dirichlet sum vanishes. -/
@[scoped simp] theorem finiteLogDirichletSum_zero {D : ℕ} (χ : DirichletCharacter ℂ D) :
    finiteLogDirichletSum χ 0 = 0 := by simp [finiteLogDirichletSum]

/-- At $M = 1$, the finite logarithmic Dirichlet sum vanishes since $\log 1 = 0$. -/
@[scoped simp] theorem finiteLogDirichletSum_one {D : ℕ} (χ : DirichletCharacter ℂ D) :
    finiteLogDirichletSum χ 1 = 0 := by simp [finiteLogDirichletSum]

/-- Finite harmonic-logarithm partial sum $\sum_{n=1}^D \frac{\log n}{n}$. -/
noncomputable def harmonicLogSum (D : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 D, Real.log (n : ℝ) / (n : ℝ)

/-- At $D = 0$, the harmonic-logarithm partial sum vanishes. -/
@[scoped simp] theorem harmonicLogSum_zero : harmonicLogSum 0 = 0 := by simp [harmonicLogSum]

/-- At $D = 1$, the harmonic-logarithm partial sum vanishes. -/
@[scoped simp] theorem harmonicLogSum_one : harmonicLogSum 1 = 0 := by simp [harmonicLogSum]

/-- Discrete Abel partial summation for $\sum_{n=1}^M \chi(n)\,\frac{\log n}{n}$ ($M \ge 1$). -/
theorem finiteLogDirichletSum_eq_abel {D : ℕ} (χ : DirichletCharacter ℂ D) {M : ℕ} (hM : 1 ≤ M) :
    finiteLogDirichletSum χ M = (∑ n ∈ Finset.Icc 1 (M - 1), partialCharSum χ n *
        ((Real.log (n : ℝ) / (n : ℝ) -
          Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) +
      partialCharSum χ M * ((Real.log (M : ℝ) / (M : ℝ) : ℝ) : ℂ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    let w (n : ℕ) : ℂ := ((Real.log (n : ℝ) / (n : ℝ) -
      Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)
    have hstep : finiteLogDirichletSum χ (k + 1) = finiteLogDirichletSum χ k +
        χ (k + 1) * ((Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
      rw [finiteLogDirichletSum, finiteLogDirichletSum,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), Nat.cast_add, Nat.cast_one]
    have hchar : χ (k + 1) = partialCharSum χ (k + 1) - partialCharSum χ k := by
      linear_combination -(partialCharSum_succ χ k)
    have hrhs_sum : ∑ n ∈ Finset.Icc 1 (k + 1 - 1), partialCharSum χ n * w n =
        (∑ n ∈ Finset.Icc 1 (k - 1), partialCharSum χ n * w n) + partialCharSum χ k * w k := by
      rw [show k + 1 - 1 = (k - 1) + 1 by omega,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ (k - 1) + 1), Nat.sub_add_cancel hk]
    change finiteLogDirichletSum χ (k + 1) =
      (∑ n ∈ Finset.Icc 1 (k + 1 - 1), partialCharSum χ n * w n) + _
    rw [hstep, ih, hchar, hrhs_sum]
    dsimp only [w]
    push_cast
    ring

private theorem finiteLogDirichletSum_sub_eq_abel {D : ℕ} (χ : DirichletCharacter ℂ D) {K M : ℕ}
    (hK : 1 ≤ K) (hKM : K ≤ M) :
    finiteLogDirichletSum χ M - finiteLogDirichletSum χ K =
      (∑ n ∈ Finset.Icc K (M - 1), partialCharSum χ n * ((Real.log (n : ℝ) / (n : ℝ) -
        Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) +
      partialCharSum χ M * ((Real.log (M : ℝ) / (M : ℝ) : ℝ) : ℂ) -
      partialCharSum χ K * ((Real.log (K : ℝ) / (K : ℝ) : ℝ) : ℂ) := by
  rw [finiteLogDirichletSum_eq_abel χ (hK.trans hKM), finiteLogDirichletSum_eq_abel χ hK]
  have hunion : Finset.Icc 1 (M - 1) = Finset.Icc 1 (K - 1) ∪ Finset.Icc K (M - 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (K - 1)) (Finset.Icc K (M - 1)) :=
    Finset.disjoint_left.mpr fun n hn₁ hn₂ ↦ by
      simp only [Finset.mem_Icc] at hn₁ hn₂
      omega
  rw [hunion, Finset.sum_union hdisj]
  ring

private theorem exp_one_lt_three : Real.exp 1 < 3 := by
  have hpow : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1 : ℝ) := by
    refine (pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp (-1 / 6 : ℝ)] : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6 : ℝ))
      6).trans ?_
    rw [← Real.exp_nat_mul]
    norm_num
  have hm := (lt_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 3) (Real.exp_pos 1)).mp
    ((Real.exp_neg 1) ▸ lt_of_lt_of_le (by norm_num) hpow)
  norm_num at hm
  exact hm

/-- On $[e, \infty)$, $t \mapsto \frac{\log t}{t}$ is decreasing. -/
theorem log_div_self_antitone_of_exp_one_le (x y : ℝ) (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    Real.log y / y ≤ Real.log x / x := by
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hy_pos : 0 < y := hx_pos.trans_le hxy
  have hlogx : 1 ≤ Real.log x := (Real.log_exp 1) ▸ Real.log_le_log (Real.exp_pos 1) hx
  let u : ℝ := y / x
  have hu1 : 1 ≤ u := (one_le_div hx_pos).mpr hxy
  have hu_pos : 0 < u := by linarith
  have hlogu : Real.log u ≤ u - 1 := by
    have h := Real.add_one_le_exp (Real.log u)
    rw [Real.exp_log hu_pos] at h
    linarith
  have hmul : Real.log u ≤ (u - 1) * Real.log x :=
    hlogu.trans (by simpa using mul_le_mul_of_nonneg_left hlogx (sub_nonneg.mpr hu1))
  rw [div_le_div_iff₀ hy_pos hx_pos, (mul_div_cancel₀ y hx_pos.ne').symm,
    Real.log_mul hx_pos.ne' hu_pos.ne']
  nlinarith

/-- On $[3, \infty)$, $t \mapsto \frac{\log t}{t}$ is decreasing. -/
theorem log_div_self_antitone_of_three_le (x y : ℝ) (hx : 3 ≤ x) (hxy : x ≤ y) :
    Real.log y / y ≤ Real.log x / x :=
  log_div_self_antitone_of_exp_one_le x y (exp_one_lt_three.le.trans hx) hxy

/-- Harmonic-logarithm bound $\sum_{n=1}^D \frac{\log n}{n} \le \frac{1}{2}(\log D)^2 + \log D$. -/
theorem harmonicLogSum_le {D : ℕ} (hD : 1 ≤ D) :
    harmonicLogSum D ≤ (1 / 2 : ℝ) * (Real.log (D : ℝ)) ^ 2 + Real.log (D : ℝ) := by
  induction D, hD using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [harmonicLogSum] at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    obtain ⟨hδ_ge, hδ_hi⟩ := log_succ_sub_log_bounds hk
    let δ : ℝ := Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)
    have hδ_le1 : δ ≤ 1 := hδ_hi.trans (inv_le_one_of_one_le₀ (by exact_mod_cast hk))
    have hlogk1_nn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 1))
    have hmid_ge : Real.log ((k + 1 : ℕ) : ℝ) ≤
        (Real.log ((k + 1 : ℕ) : ℝ) + Real.log (k : ℝ)) / 2 + 1 := by
      have hlin : (Real.log ((k + 1 : ℕ) : ℝ) + Real.log (k : ℝ)) / 2 + 1 -
          Real.log ((k + 1 : ℕ) : ℝ) = 1 - δ / 2 := by
        dsimp [δ]
        ring
      linarith
    have hprod : Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
        ((Real.log ((k + 1 : ℕ) : ℝ) + Real.log (k : ℝ)) / 2 + 1) * δ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hmid_ge hδ_ge (inv_nonneg.mpr hk1_pos.le) (hlogk1_nn.trans hmid_ge)
    have hid_sq : ((Real.log ((k + 1 : ℕ) : ℝ) + Real.log (k : ℝ)) / 2 + 1) * δ =
        ((1 / 2 : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ)) ^ 2 + Real.log ((k + 1 : ℕ) : ℝ)) -
          ((1 / 2 : ℝ) * (Real.log (k : ℝ)) ^ 2 + Real.log (k : ℝ)) := by
      dsimp [δ]
      ring
    linarith

/-- Finite-$M$ Abel tail bound on $[K + 1, M]$ for $3 \le K \le M$ under $|S_\chi(n)| \le B$. -/
theorem norm_finiteLogDirichletSum_sub_le {D : ℕ} (χ : DirichletCharacter ℂ D) {K M : ℕ}
    (hK : 3 ≤ K) (hKM : K ≤ M) (B : ℝ) (hB : ∀ n : ℕ, ‖partialCharSum χ n‖ ≤ B) :
    ‖finiteLogDirichletSum χ M - finiteLogDirichletSum χ K‖ ≤
      B * (Real.log (K : ℝ) / (K : ℝ)) + ‖partialCharSum χ K‖ * (Real.log (K : ℝ) / (K : ℝ)) := by
  have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (hK.trans hKM)
  have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) / (M : ℝ) :=
    div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  have hlogK_nn : 0 ≤ Real.log (K : ℝ) / (K : ℝ) :=
    div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  rw [finiteLogDirichletSum_sub_eq_abel χ (by omega : 1 ≤ K) hKM]
  have htel : ∑ n ∈ Finset.Icc K (M - 1), (Real.log (n : ℝ) / (n : ℝ) -
        Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) =
      Real.log (K : ℝ) / (K : ℝ) - Real.log (M : ℝ) / (M : ℝ) := by
    rw [(Nat.add_sub_of_le hKM).symm]
    induction (M - K) with
    | zero => rw [add_zero, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
    | succ d ih =>
      rw [show K + (d + 1) - 1 = (K + d - 1) + 1 by omega,
        Finset.sum_Icc_succ_top (by omega : K ≤ (K + d - 1) + 1), ih,
        show K + d - 1 + 1 = K + d by omega, show K + (d + 1) = K + d + 1 by omega]
      ring
  let S : ℂ := ∑ n ∈ Finset.Icc K (M - 1), partialCharSum χ n *
    ((Real.log (n : ℝ) / (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)
  let TM : ℂ := partialCharSum χ M * ((Real.log (M : ℝ) / (M : ℝ) : ℝ) : ℂ)
  let TK : ℂ := partialCharSum χ K * ((Real.log (K : ℝ) / (K : ℝ) : ℝ) : ℂ)
  have hS : ‖S‖ ≤ B * (Real.log (K : ℝ) / (K : ℝ) - Real.log (M : ℝ) / (M : ℝ)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn ↦ ?_).trans
      (by rw [← Finset.mul_sum, htel]))
    simp only [Finset.mem_Icc] at hn
    have hnn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) :=
      sub_nonneg.mpr (log_div_self_antitone_of_three_le _ _
        (by exact_mod_cast (hK.trans hn.1)) (by exact_mod_cast Nat.le_succ n))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (hB n) hnn
  have hbdM : ‖TM‖ ≤ B * (Real.log (M : ℝ) / (M : ℝ)) := by
    dsimp [TM]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogM_nn]
    exact mul_le_mul_of_nonneg_right (hB M) hlogM_nn
  have hbdK : ‖TK‖ = ‖partialCharSum χ K‖ * (Real.log (K : ℝ) / (K : ℝ)) := by
    dsimp [TK]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogK_nn]
  change ‖S + TM - TK‖ ≤ _
  linarith [norm_sub_le (S + TM) TK, norm_add_le S TM]

/-- Conductor splitting bound $|T_\chi(M)| \le H_{\log}(D) + M_\chi\frac{\log D}{D}$ ($M \ge D$). -/
theorem norm_finiteLogDirichletSum_le_of_conductor_split {D : ℕ} [NeZero D]
    {χ : DirichletCharacter ℂ D} (hχ : χ ≠ 1) (Mχ : ℝ)
    (hMχ : ∀ n : ℕ, ‖partialCharSum χ n‖ ≤ Mχ) {M : ℕ} (hDM : D ≤ M) :
    ‖finiteLogDirichletSum χ M‖ ≤ harmonicLogSum D + Mχ * (Real.log (D : ℝ) / (D : ℝ)) := by
  have hhead : ‖finiteLogDirichletSum χ D‖ ≤ harmonicLogSum D := by
    rw [finiteLogDirichletSum, harmonicLogSum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
    simp only [Finset.mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have hnn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) := div_nonneg (Real.log_nonneg hn1) (by linarith)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
    exact mul_le_of_le_one_left hnn (χ.norm_le_one _)
  have htail := norm_finiteLogDirichletSum_sub_le χ (three_le_of_ne_one hχ) hDM Mχ hMχ
  rw [partialCharSum_conductor_eq_zero hχ, norm_zero, zero_mul, add_zero] at htail
  have htri : ‖finiteLogDirichletSum χ M‖ ≤ ‖finiteLogDirichletSum χ D‖ +
      ‖finiteLogDirichletSum χ M - finiteLogDirichletSum χ D‖ := by
    simpa [add_sub_cancel] using norm_add_le (finiteLogDirichletSum χ D)
      (finiteLogDirichletSum χ M - finiteLogDirichletSum χ D)
  linarith

/-- Ordered boundary convergence $-\sum_{n=1}^M \chi(n)\,\frac{\log n}{n} \to L'(1, \chi)$. -/
theorem tendsto_neg_finiteLogSum_deriv_one {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}
    (hχ : χ ≠ 1) :
    Tendsto (fun M : ℕ ↦ -finiteLogDirichletSum χ M) atTop (𝓝 (deriv χ.LFunction 1)) := by
  have hB : ∀ n : ℕ, ‖partialCharSum χ n‖ ≤ (D : ℝ) :=
    DirichletCharacter.norm_sum_Icc_le_level χ hχ
  have hlog_lim : Tendsto (fun K : ℕ ↦ Real.log (K : ℝ) / (K : ℝ)) atTop (𝓝 0) := by
    have hreal : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact hreal.comp tendsto_natCast_atTop_atTop
  have hcauchy : CauchySeq (fun M : ℕ ↦ finiteLogDirichletSum χ M) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
    have h4D_pos : (0 : ℝ) < 4 * (D : ℝ) := by positivity
    obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hlog_lim) (ε / (4 * (D : ℝ))) (div_pos hε h4D_pos)
    refine ⟨max 3 K₀, fun m hm n hn ↦ ?_⟩
    let K := max 3 K₀
    have hlogK_nn : 0 ≤ Real.log (K : ℝ) / (K : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))) (Nat.cast_nonneg K)
    have hlogK_lt : Real.log (K : ℝ) / (K : ℝ) < ε / (4 * (D : ℝ)) := by
      have hd := hK₀ K (le_max_right 3 K₀)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hlogK_nn] at hd
    have hbd (p : ℕ) (hp : K ≤ p) : ‖finiteLogDirichletSum χ p - finiteLogDirichletSum χ K‖ ≤
        2 * (D : ℝ) * (Real.log (K : ℝ) / (K : ℝ)) := by
      have ht := norm_finiteLogDirichletSum_sub_le χ (le_max_left 3 K₀) hp (D : ℝ) hB
      nlinarith [hB K]
    have hm_b := hbd m hm
    have hn_b := hbd n hn
    have hmul := mul_lt_mul_of_pos_left hlogK_lt h4D_pos
    have hsimp : 4 * (D : ℝ) * (ε / (4 * (D : ℝ))) = ε := mul_div_cancel₀ ε h4D_pos.ne'
    rw [dist_eq_norm, show finiteLogDirichletSum χ m - finiteLogDirichletSum χ n =
      (finiteLogDirichletSum χ m - finiteLogDirichletSum χ K) -
        (finiteLogDirichletSum χ n - finiteLogDirichletSum χ K) by ring]
    linarith [norm_sub_le (finiteLogDirichletSum χ m - finiteLogDirichletSum χ K)
      (finiteLogDirichletSum χ n - finiteLogDirichletSum χ K)]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hsum_eq (M : ℕ) :
      ∑ n ∈ Finset.Icc 1 M, LSeries.logMul (χ ·) n / (n : ℂ) = finiteLogDirichletSum χ M := by
    rw [finiteLogDirichletSum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [LSeries.logMul]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
    push_cast
    ring
  let F : ℂ → ℂ := fun z ↦ -deriv χ.LFunction z
  have hcont_F : Continuous F :=
    ((DirichletCharacter.differentiable_LFunction hχ).contDiff.continuous_deriv le_top).neg
  have hF_lim : Tendsto (fun σ : ℝ ↦ F σ) (𝓝[>] 1) (𝓝 (F 1)) := by
    simpa [Function.comp_def] using
      ((hcont_F.comp Complex.continuous_ofReal).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have hseries (σ : ℝ) (hσ : 1 < σ) : LSeriesHasSum (LSeries.logMul (χ ·)) σ (F σ) := by
    have habs : LSeries.abscissaOfAbsConv (χ ·) < ((σ : ℂ).re) := by
      rw [DirichletCharacter.abscissaOfAbsConv_eq_one (NeZero.ne D) χ, Complex.ofReal_re]
      exact_mod_cast hσ
    have hval : F σ = LSeries (LSeries.logMul (χ ·)) σ := by
      dsimp [F]
      rw [χ.deriv_LFunction_eq_deriv_LSeries (by simpa using hσ), LSeries_deriv habs, neg_neg]
    exact hval ▸ (LSeriesSummable_logMul_of_lt_re habs).LSeriesHasSum
  have heq : F 1 = L := TauCeti.LSeries.eq_of_tendsto_sum_Icc_div
    (hL.congr fun M ↦ (hsum_eq M).symm) hF_lim hseries
  have hneg := hL.neg
  rw [← heq] at hneg
  simpa [F] using hneg

/-- Bound on $|L'(1,\chi)|$ under $|S_\chi(n)| \le M_\chi$ for nonprincipal $\chi \ne 1$. -/
theorem norm_deriv_LFunction_one_le_of_charSumBound {D : ℕ} [NeZero D]
    {χ : DirichletCharacter ℂ D} (hχ : χ ≠ 1) (Mχ : ℝ)
    (hMχ : ∀ n : ℕ, ‖partialCharSum χ n‖ ≤ Mχ) : ‖deriv χ.LFunction 1‖ ≤
      (1 / 2 : ℝ) * (Real.log (D : ℝ)) ^ 2 + (1 + Mχ / (D : ℝ)) * Real.log (D : ℝ) := by
  have h3 := three_le_of_ne_one hχ
  refine le_of_tendsto (tendsto_neg_finiteLogSum_deriv_one hχ).norm ?_
  filter_upwards [Filter.eventually_ge_atTop D] with M hDM
  rw [norm_neg]
  linarith [norm_finiteLogDirichletSum_le_of_conductor_split hχ Mχ hMχ hDM,
    harmonicLogSum_le (by omega : 1 ≤ D), show (1 / 2 : ℝ) * (Real.log (D : ℝ)) ^ 2 +
      Real.log (D : ℝ) + Mχ * (Real.log (D : ℝ) / (D : ℝ)) =
      (1 / 2 : ℝ) * (Real.log (D : ℝ)) ^ 2 + (1 + Mχ / (D : ℝ)) * Real.log (D : ℝ) by ring]

/-- Bound on $|L'(1, \chi)/L(1, \chi)|$ under $|S_\chi(n)| \le M_\chi$ and $L(1, \chi) \ne 0$. -/
theorem norm_logDeriv_LFunction_one_le_of_charSumBound {D : ℕ} [NeZero D]
    {χ : DirichletCharacter ℂ D} (hχ : χ ≠ 1) (Mχ : ℝ)
    (hMχ : ∀ n : ℕ, ‖partialCharSum χ n‖ ≤ Mχ) (hL1 : χ.LFunction 1 ≠ 0) :
    ‖logDeriv χ.LFunction 1‖ ≤
      ((1 / 2 : ℝ) * (Real.log (D : ℝ)) ^ 2 + (1 + Mχ / (D : ℝ)) * Real.log (D : ℝ)) /
        ‖χ.LFunction 1‖ := by
  rw [logDeriv_apply, norm_div]
  exact div_le_div_of_nonneg_right (norm_deriv_LFunction_one_le_of_charSumBound hχ Mχ hMχ)
    (le_of_lt (norm_pos_iff.mpr hL1))

private theorem sqrt_mul_one_add_log_div_le_two {D : ℕ} (hD : 2 ≤ D) :
    Real.sqrt (D : ℝ) * (1 + Real.log (D : ℝ)) / (D : ℝ) ≤ 2 := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hlog_sq : Real.log (D : ℝ) = 2 * Real.log (Real.sqrt (D : ℝ)) := by
    rw [← Real.mul_self_sqrt hD_pos.le, Real.log_mul hs_pos.ne' hs_pos.ne',
      Real.mul_self_sqrt hD_pos.le]
    ring
  have hle := Real.add_one_le_exp (Real.log (Real.sqrt (D : ℝ)))
  rw [Real.exp_log hs_pos] at hle
  have hsq : Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ) = (D : ℝ) := Real.mul_self_sqrt hD_pos.le
  rw [div_le_iff₀ hD_pos]
  nlinarith

/-- Under $|S_\chi(n)| \le \sqrt{D}\log D$, $|L'(1, \chi)| \le \frac{1}{2}(\log D)^2 + 3\log D$. -/
theorem norm_deriv_LFunction_one_le_of_sqrt_mul_log {D : ℕ} [NeZero D] (hD : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} (hχ : χ ≠ 1)
    (hMχ : ∀ n : ℕ, ‖partialCharSum χ n‖ ≤ Real.sqrt (D : ℝ) * Real.log (D : ℝ)) :
    ‖deriv χ.LFunction 1‖ ≤ (1 / 2 : ℝ) * (Real.log (D : ℝ)) ^ 2 + 3 * Real.log (D : ℝ) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D))
  have hbase := norm_deriv_LFunction_one_le_of_charSumBound hχ
    (Real.sqrt (D : ℝ) * Real.log (D : ℝ)) hMχ
  have hratio : Real.sqrt (D : ℝ) * Real.log (D : ℝ) / (D : ℝ) ≤ 2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith : Real.log (D : ℝ) ≤ 1 + Real.log (D : ℝ)) (Real.sqrt_nonneg _))
      hD_pos.le).trans (sqrt_mul_one_add_log_div_le_two hD)
  linarith [mul_le_mul_of_nonneg_right (add_le_add_left hratio 1) hlog_nn]

/-- Unconditional Pólya–Vinogradov bound $|L'(1, \chi)| \le \frac{1}{2}(\log D)^2 + 3\log D$. -/
theorem norm_deriv_LFunction_one_le_polyaVinogradov {D : ℕ} [NeZero D] (hD : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} (hprim : χ.IsPrimitive) :
    ‖deriv χ.LFunction 1‖ ≤ (1 / 2 : ℝ) * (Real.log (D : ℝ)) ^ 2 + 3 * Real.log (D : ℝ) := by
  have hχ1 : χ ≠ 1 := fun h1 ↦ by
    rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at hprim
    omega
  have hlog_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D))
  have hbase := norm_deriv_LFunction_one_le_of_charSumBound hχ1
    (Real.sqrt (D : ℝ) * (1 + Real.log (D : ℝ))) (norm_partialCharSum_le_polyaVinogradov hD hprim)
  linarith [mul_le_mul_of_nonneg_right (add_le_add_left (sqrt_mul_one_add_log_div_le_two hD) 1)
    hlog_nn]

/-- Unconditional Pólya–Vinogradov logarithmic-derivative bound at $s = 1$ for primitive $\chi$. -/
theorem norm_logDeriv_LFunction_one_le_polyaVinogradov {D : ℕ} [NeZero D] (hD : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} (hprim : χ.IsPrimitive) : ‖logDeriv χ.LFunction 1‖ ≤
      ((1 / 2 : ℝ) * (Real.log (D : ℝ)) ^ 2 + 3 * Real.log (D : ℝ)) / ‖χ.LFunction 1‖ := by
  have hχ1 : χ ≠ 1 := fun h1 ↦ by
    rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at hprim
    omega
  rw [logDeriv_apply, norm_div]
  exact div_le_div_of_nonneg_right (norm_deriv_LFunction_one_le_polyaVinogradov hD hprim)
    (le_of_lt (norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero hχ1)))

/-- Combined functional-equation and Pólya–Vinogradov bound at $s = 0$ for odd quadratic $\chi$. -/
theorem norm_logDeriv_zero_le_polyaVinogradov {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}
    (hχ : IsPrimitiveOddQuadratic χ) : ‖logDeriv χ.LFunction 0‖ ≤
      ((1 / 2 : ℝ) * (Real.log (D : ℝ)) ^ 2 + 3 * Real.log (D : ℝ)) / ‖χ.LFunction 1‖ +
        Real.log (D : ℝ) + |Real.eulerMascheroniConstant + Real.log (2 * Real.pi)| := by
  rcases hχ with ⟨hD, hprim, hodd, hquad⟩
  have hfe := (norm_logDeriv_zero_bounds_of_functionalEq hD hprim hodd hquad
    (LFunction_zero_ne_zero_of_odd hD hprim hodd)
    (DirichletCharacter.LFunction_apply_one_ne_zero (ne_one_of_odd hodd))).2
  linarith [norm_logDeriv_LFunction_one_le_polyaVinogradov (by omega : 2 ≤ D) hprim]

/-! ### Part 4: Certified Structures and Concrete Ground Instances at $D = 3, 4, 7$ -/
/-- Numerical record of special values and odd archimedean shift at conductor $m + 1$. -/
structure OddLogDerivRelation where
  /-- Predecessor $m = D - 1$ of the positive conductor $D = m + 1$. -/
  conductorPred : ℕ
  /-- Complex Dirichlet character $\chi$ modulo $D = m + 1$. -/
  character : DirichletCharacter ℂ (conductorPred + 1)
  /-- Real special value $L(0, \chi)$ at $s = 0$. -/
  valueZero : ℝ
  /-- Real special value $L(1, \chi)$ at $s = 1$. -/
  valueOne : ℝ
  /-- Odd archimedean logarithmic-derivative shift $\Delta_{\mathrm{odd}}(D)$. -/
  archimedeanShift : ℝ

/-- Predicate certifying a primitive odd quadratic character and its exact special values. -/
def IsExactOddLogDeriv (R : OddLogDerivRelation) : Prop :=
  IsPrimitiveOddQuadratic R.character ∧ R.character.LFunction 0 = (R.valueZero : ℂ) ∧
    R.character.LFunction 1 = (R.valueOne : ℂ) ∧
    R.archimedeanShift = oddDigammaShift (R.conductorPred + 1)

/-- Certified odd logarithmic-derivative records obey Davenport's identity and special-value law. -/
theorem IsExactOddLogDeriv.identities {R : OddLogDerivRelation} (hR : IsExactOddLogDeriv R) :
    -logDeriv R.character.LFunction 0 - logDeriv R.character.LFunction 1 =
        (R.archimedeanShift : ℂ) ∧
      R.valueOne = Real.pi / Real.sqrt ((R.conductorPred + 1 : ℕ) : ℝ) * |R.valueZero| := by
  rcases hR with ⟨hχ, hL0, hL1, hshift⟩
  refine ⟨hshift ▸ neg_logDeriv_zero_sub_one_of_oddQuad hχ, ?_⟩
  have hone := LFunction_one_eq_pi_div_sqrt_mul_norm hχ
  rw [hL1, hL0, Complex.norm_real, Real.norm_eq_abs] at hone
  exact Complex.ofReal_injective hone

/-- Numerical record of a partial-character-sum cap and linear-logarithmic coefficient. -/
structure PolyaPartialSumBound where
  /-- Predecessor $m = D - 1$ of the positive modulus $D = m + 1$. -/
  conductorPred : ℕ
  /-- Complex Dirichlet character $\chi$ modulo $D = m + 1$. -/
  character : DirichletCharacter ℂ (conductorPred + 1)
  /-- Uniform upper bound $M_\chi$ on $|S_\chi(n)|$ for all $n \ge 0$. -/
  charSumCap : ℝ
  /-- Coefficient $1 + M_\chi / D$ of the linear $\log D$ remainder term. -/
  linearCoeff : ℝ

/-- Predicate certifying uniform partial-character-sum bounds for a nonprincipal character. -/
def IsCertifiedPolyaBound (P : PolyaPartialSumBound) : Prop :=
  0 < P.conductorPred ∧ P.character ≠ 1 ∧ (∀ n : ℕ, ‖partialCharSum P.character n‖ ≤ P.charSumCap) ∧
    P.linearCoeff = 1 + P.charSumCap / ((P.conductorPred + 1 : ℕ) : ℝ)

/-- Certified partial-sum bounds yield explicit quadratic-logarithmic upper bounds. -/
theorem IsCertifiedPolyaBound.deriv_and_logDeriv_bounds {P : PolyaPartialSumBound}
    (hP : IsCertifiedPolyaBound P) :
    ‖deriv P.character.LFunction 1‖ ≤ (1 / 2 : ℝ) * (Real.log ((P.conductorPred + 1 : ℕ) : ℝ)) ^ 2 +
        P.linearCoeff * Real.log ((P.conductorPred + 1 : ℕ) : ℝ) ∧
      ‖logDeriv P.character.LFunction 1‖ ≤
        ((1 / 2 : ℝ) * (Real.log ((P.conductorPred + 1 : ℕ) : ℝ)) ^ 2 +
          P.linearCoeff * Real.log ((P.conductorPred + 1 : ℕ) : ℝ)) /
          ‖P.character.LFunction 1‖ := by
  rcases hP with ⟨_, hχ, hcap, hlin⟩
  rw [hlin]
  exact ⟨norm_deriv_LFunction_one_le_of_charSumBound hχ P.charSumCap hcap,
    norm_logDeriv_LFunction_one_le_of_charSumBound hχ P.charSumCap hcap
      (DirichletCharacter.LFunction_apply_one_ne_zero hχ)⟩

/-- The Legendre–Kronecker quadratic Dirichlet character modulo a prime $p$. -/
noncomputable def primeQuadChar (p : ℕ) [Fact p.Prime] : DirichletCharacter ℂ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

private theorem isPrimitiveOddQuadratic_primeQuadChar (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    IsPrimitiveOddQuadratic (primeQuadChar p) := by
  have hp : p.Prime := Fact.out
  have hch : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hodd : (primeQuadChar p).Odd := by
    rw [DirichletCharacter.Odd, primeQuadChar, MulChar.ringHomComp_apply,
      quadraticChar_neg_one hch, ZMod.card, ZMod.χ₄_nat_three_mod_four hp4]
    norm_num
  have hprim : (primeQuadChar p).IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    exact ((Nat.dvd_prime hp).mp (DirichletCharacter.conductor_dvd_level _)).resolve_left
      fun h1 ↦ ne_one_of_odd hodd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)
  exact ⟨hp.one_lt, hprim, hodd, (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)⟩

private theorem primeQuadChar_apply_sq (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) :
    primeQuadChar p (a ^ 2) = 1 := by
  rw [primeQuadChar, MulChar.ringHomComp_apply, quadraticChar_sq_one' ha]
  norm_num

private theorem generalizedBernoulli_one_eq_sum_range {D : ℕ} [NeZero D]
    {χ : DirichletCharacter ℂ D} (hχ : χ ≠ 1) :
    χ.generalizedBernoulli 1 = ∑ k ∈ Finset.range D, χ k * ((k : ℂ) / (D : ℂ)) := by
  rw [DirichletCharacter.generalizedBernoulli_one_of_ne_one hχ, sum_zmod_eq_sum_range]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)]
  simp

/-- The primitive odd quadratic Dirichlet character $\chi_{-3}$ modulo $3$. -/
noncomputable def quadCharModThree : DirichletCharacter ℂ 3 := @primeQuadChar 3 ⟨by norm_num⟩

/-- The primitive odd quadratic Dirichlet character $\chi_{-4}$ modulo $4$. -/
noncomputable def quadCharModFour : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- The primitive odd quadratic Dirichlet character $\chi_{-7}$ modulo $7$. -/
noncomputable def quadCharModSeven : DirichletCharacter ℂ 7 := @primeQuadChar 7 ⟨by norm_num⟩

/-- Special values $L(0, \chi_{-3}) = \frac{1}{3}$ and $L(1, \chi_{-3}) = \frac{\pi}{3\sqrt{3}}$. -/
theorem quadCharModThree_specialValues :
    IsPrimitiveOddQuadratic quadCharModThree ∧ quadCharModThree.LFunction 0 = (1 / 3 : ℂ) ∧
      quadCharModThree.LFunction 1 = (((Real.pi / (3 * Real.sqrt 3)) : ℝ) : ℂ) := by
  have hχ : IsPrimitiveOddQuadratic quadCharModThree :=
    @isPrimitiveOddQuadratic_primeQuadChar 3 ⟨by norm_num⟩ (by norm_num)
  have h2 : quadCharModThree 2 = -1 := by
    have hz : ((2 : ZMod 3) + 1) = ((3 : ℕ) : ZMod 3) := by norm_num
    rw [ZMod.natCast_self] at hz
    exact (eq_neg_of_add_eq_zero_left hz) ▸ hχ.2.2.1
  have hL0 : quadCharModThree.LFunction 0 = (1 / 3 : ℂ) := by
    rw [LFunction_zero_eq_neg_generalizedBernoulli_one hχ.1 hχ.2.1 hχ.2.2.1,
      generalizedBernoulli_one_eq_sum_range (ne_one_of_odd hχ.2.2.1)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, zero_add, quadCharModThree.map_zero' (by norm_num), map_one quadCharModThree,
      h2]
    norm_num
  have hL1 : quadCharModThree.LFunction 1 = (((Real.pi / (3 * Real.sqrt 3)) : ℝ) : ℂ) := by
    rw [LFunction_one_eq_pi_div_sqrt_mul_norm hχ, hL0]
    congr 1
    rw [show ‖(1 / 3 : ℂ)‖ = (1 / 3 : ℝ) by norm_num, Nat.cast_ofNat]
    ring
  exact ⟨hχ, hL0, hL1⟩

/-- Special values $L(0, \chi_{-4}) = \frac{1}{2}$ and $L(1, \chi_{-4}) = \frac{\pi}{4}$. -/
theorem quadCharModFour_specialValues :
    IsPrimitiveOddQuadratic quadCharModFour ∧ quadCharModFour.LFunction 0 = (1 / 2 : ℂ) ∧
      quadCharModFour.LFunction 1 = (((Real.pi / 4) : ℝ) : ℂ) := by
  have h2 : quadCharModFour 2 = 0 := by
    change ((ZMod.χ₄ (2 : ℕ) : ℤ) : ℂ) = 0
    rw [ZMod.χ₄_nat_eq_if_mod_four 2]
    norm_num
  have h3 : quadCharModFour 3 = -1 := by
    change ((ZMod.χ₄ (3 : ℕ) : ℤ) : ℂ) = -1
    rw [ZMod.χ₄_nat_three_mod_four (by norm_num)]
    norm_num
  have hodd : quadCharModFour.Odd := by
    rw [DirichletCharacter.Odd]
    have hz : ((3 : ZMod 4) + 1) = ((4 : ℕ) : ZMod 4) := by norm_num
    rw [ZMod.natCast_self] at hz
    rw [(eq_neg_of_add_eq_zero_left hz).symm, h3]
  have hprim : quadCharModFour.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    refine DirichletCharacter.conductor_eq_four_of_apply_one_ne_apply_three quadCharModFour ?_
    change quadCharModFour 1 ≠ quadCharModFour 3
    rw [map_one quadCharModFour, h3]
    norm_num
  have hχ : IsPrimitiveOddQuadratic quadCharModFour :=
    ⟨by norm_num, hprim, hodd, ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)⟩
  have hL0 : quadCharModFour.LFunction 0 = (1 / 2 : ℂ) := by
    rw [LFunction_zero_eq_neg_generalizedBernoulli_one hχ.1 hχ.2.1 hχ.2.2.1,
      generalizedBernoulli_one_eq_sum_range (ne_one_of_odd hχ.2.2.1)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, zero_add, quadCharModFour.map_zero' (by norm_num), map_one quadCharModFour,
      h2, h3]
    norm_num
  have hL1 : quadCharModFour.LFunction 1 = (((Real.pi / 4) : ℝ) : ℂ) := by
    rw [LFunction_one_eq_pi_div_sqrt_mul_norm hχ, hL0]
    congr 1
    rw [show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, Nat.cast_ofNat,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  exact ⟨hχ, hL0, hL1⟩

/-- Special values $L(0, \chi_{-7}) = 1$ and $L(1, \chi_{-7}) = \frac{\pi}{\sqrt{7}}$. -/
theorem quadCharModSeven_specialValues :
    IsPrimitiveOddQuadratic quadCharModSeven ∧ quadCharModSeven.LFunction 0 = (1 : ℂ) ∧
      quadCharModSeven.LFunction 1 = (((Real.pi / Real.sqrt 7) : ℝ) : ℂ) := by
  have hχ : IsPrimitiveOddQuadratic quadCharModSeven :=
    @isPrimitiveOddQuadratic_primeQuadChar 7 ⟨by norm_num⟩ (by norm_num)
  have h4 : quadCharModSeven 4 = 1 := by
    rw [show (4 : ZMod 7) = (2 : ZMod 7) ^ 2 by norm_num]
    exact @primeQuadChar_apply_sq 7 ⟨by norm_num⟩ 2
      (fun hz ↦ by have hd := (ZMod.natCast_eq_zero_iff 2 7).mp hz
                   omega)
  have h2 : quadCharModSeven 2 = 1 := by
    have hz : (3 : ZMod 7) ^ 2 - 2 = ((7 : ℕ) : ZMod 7) := by norm_num
    rw [ZMod.natCast_self] at hz
    rw [(sub_eq_zero.mp hz).symm]
    exact @primeQuadChar_apply_sq 7 ⟨by norm_num⟩ 3
      (fun hz' ↦ by have hd := (ZMod.natCast_eq_zero_iff 3 7).mp hz'
                    omega)
  have hneg_pair (a b : ZMod 7) (hab : a + b = ((7 : ℕ) : ZMod 7)) (hb : quadCharModSeven b = 1) :
      quadCharModSeven a = -1 := by
    rw [ZMod.natCast_self] at hab
    rw [eq_neg_of_add_eq_zero_left hab, show -b = (-1 : ZMod 7) * b by ring, map_mul, hχ.2.2.1,
      hb, mul_one]
  have hL0 : quadCharModSeven.LFunction 0 = (1 : ℂ) := by
    rw [LFunction_zero_eq_neg_generalizedBernoulli_one hχ.1 hχ.2.1 hχ.2.2.1,
      generalizedBernoulli_one_eq_sum_range (ne_one_of_odd hχ.2.2.1)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, zero_add, quadCharModSeven.map_zero' (by norm_num), map_one quadCharModSeven,
      h2, hneg_pair 3 4 (by norm_num) h4, h4, hneg_pair 5 2 (by norm_num) h2,
      hneg_pair 6 1 (by norm_num) (map_one quadCharModSeven)]
    norm_num
  have hL1 : quadCharModSeven.LFunction 1 = (((Real.pi / Real.sqrt 7) : ℝ) : ℂ) := by
    rw [LFunction_one_eq_pi_div_sqrt_mul_norm hχ, hL0]
    congr 1
    rw [norm_one, mul_one, Nat.cast_ofNat]
  exact ⟨hχ, hL0, hL1⟩

private theorem mkExactOdd {m : ℕ} {χ : DirichletCharacter ℂ (m + 1)} {v0 v1 : ℝ}
    (hχ : IsPrimitiveOddQuadratic χ) (h0 : χ.LFunction 0 = (v0 : ℂ))
    (h1 : χ.LFunction 1 = (v1 : ℂ)) :
    let R : OddLogDerivRelation := ⟨m, χ, v0, v1, oddDigammaShift (m + 1)⟩
    IsExactOddLogDeriv R ∧
      -logDeriv R.character.LFunction 0 - logDeriv R.character.LFunction 1 =
        (R.archimedeanShift : ℂ) ∧
      R.valueOne = Real.pi / Real.sqrt ((R.conductorPred + 1 : ℕ) : ℝ) * |R.valueZero| :=
  let hc : IsExactOddLogDeriv ⟨m, χ, v0, v1, oddDigammaShift (m + 1)⟩ := ⟨hχ, h0, h1, rfl⟩
  ⟨hc, hc.identities.1, hc.identities.2⟩

/-- Concrete ground odd logarithmic-derivative relation at conductor $D = 3$. -/
noncomputable def oddLogDerivModThree : OddLogDerivRelation :=
  ⟨2, quadCharModThree, 1 / 3, Real.pi / (3 * Real.sqrt 3), oddDigammaShift 3⟩

/-- Certification and field-level functional-equation evaluation for $D = 3$. -/
theorem isExactOddLogDeriv_modThree : IsExactOddLogDeriv oddLogDerivModThree ∧
    -logDeriv oddLogDerivModThree.character.LFunction 0 -
        logDeriv oddLogDerivModThree.character.LFunction 1 =
      (oddLogDerivModThree.archimedeanShift : ℂ) ∧ oddLogDerivModThree.valueOne =
      Real.pi / Real.sqrt ((oddLogDerivModThree.conductorPred + 1 : ℕ) : ℝ) *
        |oddLogDerivModThree.valueZero| := by
  obtain ⟨hχ, hL0, hL1⟩ := quadCharModThree_specialValues
  exact mkExactOdd hχ (hL0.trans (by norm_num)) hL1

/-- Concrete ground odd logarithmic-derivative relation at conductor $D = 4$. -/
noncomputable def oddLogDerivModFour : OddLogDerivRelation :=
  ⟨3, quadCharModFour, 1 / 2, Real.pi / 4, oddDigammaShift 4⟩

/-- Certification and field-level functional-equation evaluation for $D = 4$. -/
theorem isExactOddLogDeriv_modFour : IsExactOddLogDeriv oddLogDerivModFour ∧
    -logDeriv oddLogDerivModFour.character.LFunction 0 -
        logDeriv oddLogDerivModFour.character.LFunction 1 =
      (oddLogDerivModFour.archimedeanShift : ℂ) ∧ oddLogDerivModFour.valueOne =
      Real.pi / Real.sqrt ((oddLogDerivModFour.conductorPred + 1 : ℕ) : ℝ) *
        |oddLogDerivModFour.valueZero| := by
  obtain ⟨hχ, hL0, hL1⟩ := quadCharModFour_specialValues
  exact mkExactOdd hχ (hL0.trans (by norm_num)) hL1

/-- Concrete ground odd logarithmic-derivative relation at conductor $D = 7$. -/
noncomputable def oddLogDerivModSeven : OddLogDerivRelation :=
  ⟨6, quadCharModSeven, 1, Real.pi / Real.sqrt 7, oddDigammaShift 7⟩

/-- Certification and field-level functional-equation evaluation for $D = 7$. -/
theorem isExactOddLogDeriv_modSeven : IsExactOddLogDeriv oddLogDerivModSeven ∧
    -logDeriv oddLogDerivModSeven.character.LFunction 0 -
        logDeriv oddLogDerivModSeven.character.LFunction 1 =
      (oddLogDerivModSeven.archimedeanShift : ℂ) ∧ oddLogDerivModSeven.valueOne =
      Real.pi / Real.sqrt ((oddLogDerivModSeven.conductorPred + 1 : ℕ) : ℝ) *
        |oddLogDerivModSeven.valueZero| := by
  obtain ⟨hχ, hL0, hL1⟩ := quadCharModSeven_specialValues
  exact mkExactOdd hχ (hL0.trans (by norm_num)) hL1

private theorem mkPolyaCert {P : PolyaPartialSumBound} (hm : 0 < P.conductorPred)
    (hχ : IsPrimitiveOddQuadratic P.character)
    (hcap : P.charSumCap = Real.sqrt ((P.conductorPred + 1 : ℕ) : ℝ) *
      (1 + Real.log ((P.conductorPred + 1 : ℕ) : ℝ)))
    (hlin : P.linearCoeff = 1 + P.charSumCap / ((P.conductorPred + 1 : ℕ) : ℝ)) :
    IsCertifiedPolyaBound P ∧ ‖deriv P.character.LFunction 1‖ ≤
      (1 / 2 : ℝ) * (Real.log ((P.conductorPred + 1 : ℕ) : ℝ)) ^ 2 +
        P.linearCoeff * Real.log ((P.conductorPred + 1 : ℕ) : ℝ) := by
  have hc : IsCertifiedPolyaBound P := ⟨hm, ne_one_of_odd hχ.2.2.1, fun n ↦ hcap ▸
    norm_partialCharSum_le_polyaVinogradov (by omega : 2 ≤ P.conductorPred + 1) hχ.2.1 n, hlin⟩
  exact ⟨hc, hc.deriv_and_logDeriv_bounds.1⟩

/-- Concrete ground Pólya–Vinogradov partial-sum bound record at conductor $D = 3$. -/
noncomputable def polyaBoundModThree : PolyaPartialSumBound :=
  ⟨2, quadCharModThree, Real.sqrt 3 * (1 + Real.log 3), 1 + Real.sqrt 3 * (1 + Real.log 3) / 3⟩

/-- Certification and derivative bound evaluation for $\chi_{-3}$ modulo $3$. -/
theorem isCertifiedPolyaBound_modThree : IsCertifiedPolyaBound polyaBoundModThree ∧
    ‖deriv polyaBoundModThree.character.LFunction 1‖ ≤ (1 / 2 : ℝ) *
      (Real.log ((polyaBoundModThree.conductorPred + 1 : ℕ) : ℝ)) ^ 2 +
      polyaBoundModThree.linearCoeff *
        Real.log ((polyaBoundModThree.conductorPred + 1 : ℕ) : ℝ) :=
  mkPolyaCert (by norm_num [polyaBoundModThree]) quadCharModThree_specialValues.1
    (by norm_num [polyaBoundModThree]) (by norm_num [polyaBoundModThree])

/-- Concrete ground Pólya–Vinogradov partial-sum bound record at conductor $D = 4$. -/
noncomputable def polyaBoundModFour : PolyaPartialSumBound :=
  ⟨3, quadCharModFour, Real.sqrt 4 * (1 + Real.log 4), 1 + Real.sqrt 4 * (1 + Real.log 4) / 4⟩

/-- Certification and derivative bound evaluation for $\chi_{-4}$ modulo $4$. -/
theorem isCertifiedPolyaBound_modFour : IsCertifiedPolyaBound polyaBoundModFour ∧
    ‖deriv polyaBoundModFour.character.LFunction 1‖ ≤ (1 / 2 : ℝ) *
      (Real.log ((polyaBoundModFour.conductorPred + 1 : ℕ) : ℝ)) ^ 2 +
      polyaBoundModFour.linearCoeff *
        Real.log ((polyaBoundModFour.conductorPred + 1 : ℕ) : ℝ) :=
  mkPolyaCert (by norm_num [polyaBoundModFour]) quadCharModFour_specialValues.1
    (by norm_num [polyaBoundModFour]) (by norm_num [polyaBoundModFour])

/-- Concrete ground Pólya–Vinogradov partial-sum bound record at conductor $D = 7$. -/
noncomputable def polyaBoundModSeven : PolyaPartialSumBound :=
  ⟨6, quadCharModSeven, Real.sqrt 7 * (1 + Real.log 7), 1 + Real.sqrt 7 * (1 + Real.log 7) / 7⟩

/-- Certification and derivative bound evaluation for $\chi_{-7}$ modulo $7$. -/
theorem isCertifiedPolyaBound_modSeven : IsCertifiedPolyaBound polyaBoundModSeven ∧
    ‖deriv polyaBoundModSeven.character.LFunction 1‖ ≤ (1 / 2 : ℝ) *
      (Real.log ((polyaBoundModSeven.conductorPred + 1 : ℕ) : ℝ)) ^ 2 +
      polyaBoundModSeven.linearCoeff *
        Real.log ((polyaBoundModSeven.conductorPred + 1 : ℕ) : ℝ) :=
  mkPolyaCert (by norm_num [polyaBoundModSeven]) quadCharModSeven_specialValues.1
    (by norm_num [polyaBoundModSeven]) (by norm_num [polyaBoundModSeven])

/-! ### Part 5: Sharpness and Obstruction Theorems -/

/-- Sharpness of odd parity: for even $\chi$, $\gamma_\chi(0) = 0$ and the digamma shift differs. -/
theorem sharpness_even_character_digamma_shift_differs {D : ℕ} {χ : DirichletCharacter ℂ D}
    (heven : χ.Even) : χ.gammaFactor 0 = 0 ∧
      logDeriv χ.gammaFactor 1 - logDeriv quadCharModFour.gammaFactor 1 =
        -((Real.log 2 : ℝ) : ℂ) ∧
      logDeriv χ.gammaFactor 1 ≠ logDeriv quadCharModFour.gammaFactor 1 := by
  have h0 : χ.gammaFactor 0 = 0 := by
    rw [heven.gammaFactor_def, Complex.Gammaℝ_def, zero_div, Complex.Gamma_zero, mul_zero]
  have hodd4 := quadCharModFour_specialValues.1.2.2.1
  have heq_zero : logDeriv χ.gammaFactor 1 = logDeriv quadCharModFour.gammaFactor 0 := by
    rw [heven.logDeriv_gammaFactor, hodd4.logDeriv_gammaFactor, zero_add]
  have hdiff : logDeriv χ.gammaFactor 1 - logDeriv quadCharModFour.gammaFactor 1 =
      -((Real.log 2 : ℝ) : ℂ) := by
    rw [heq_zero, logDeriv_gammaFactor_odd_zero hodd4, logDeriv_gammaFactor_odd_one hodd4]
    push_cast
    ring
  refine ⟨h0, hdiff, fun heq ↦ ?_⟩
  have hz : (-((Real.log 2 : ℝ) : ℂ)) = 0 := by rw [← hdiff, heq, sub_self]
  exact (Real.log_pos one_lt_two).ne' (Complex.ofReal_eq_zero.mp (neg_eq_zero.mp hz))

/-- Sharpness of the quadratic $(\log D)^2$ main term on $[1, D]$. -/
theorem sharpness_harmonic_log_sum_quadratic_lower_bound :
    (∀ D : ℕ, 1 ≤ D → (1 / 4 : ℝ) * (Real.log (D : ℝ)) ^ 2 ≤ harmonicLogSum D) ∧
      ∀ C : ℝ, ∃ D : ℕ, 3 ≤ D ∧ C * Real.log (D : ℝ) < harmonicLogSum D := by
  have hquad (D : ℕ) (hD : 1 ≤ D) : (1 / 4 : ℝ) * (Real.log (D : ℝ)) ^ 2 ≤ harmonicLogSum D := by
    induction D, hD using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [harmonicLogSum] at ih ⊢
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      obtain ⟨_, hδ_le⟩ := log_succ_sub_log_bounds hk
      let δ : ℝ := Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)
      have hδ_nn : 0 ≤ δ :=
        sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr hk) (by exact_mod_cast Nat.le_succ k))
      have hlog_nn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 1))
      have hsq_step : (1 / 4 : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ)) ^ 2 -
          (1 / 4 : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤ Real.log ((k + 1 : ℕ) : ℝ) / (2 * (k : ℝ)) := by
        have hfac : (1 / 4 : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ)) ^ 2 -
            (1 / 4 : ℝ) * (Real.log (k : ℝ)) ^ 2 =
            (1 / 4 : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) + Real.log (k : ℝ)) * δ := by
          dsimp [δ]
          ring
        have hm := mul_le_mul (by linarith : (1 / 4 : ℝ) *
          (Real.log ((k + 1 : ℕ) : ℝ) + Real.log (k : ℝ)) ≤
            (1 / 2 : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) hδ_le hδ_nn (by positivity)
        linarith [show (1 / 2 : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) * (k : ℝ)⁻¹ =
          Real.log ((k + 1 : ℕ) : ℝ) / (2 * (k : ℝ)) by ring]
      have hk2 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
        push_cast
        linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
      linarith [div_le_div_of_nonneg_left hlog_nn (by positivity : 0 < ((k + 1 : ℕ) : ℝ)) hk2]
  refine ⟨hquad, fun C ↦ ?_⟩
  let t : ℝ := max 2 (4 * C + 1)
  let D : ℕ := max 3 (Nat.ceil (Real.exp t))
  have ht_le_log : t ≤ Real.log (D : ℝ) := (Real.log_exp t) ▸ Real.log_le_log (Real.exp_pos t)
    ((Nat.le_ceil (Real.exp t)).trans (by exact_mod_cast le_max_right 3 _))
  have hlog_ge2 : 2 ≤ Real.log (D : ℝ) := (le_max_left 2 _).trans ht_le_log
  have hlog_gt : 4 * C < Real.log (D : ℝ) := by
    linarith [(le_max_right 2 (4 * C + 1)).trans ht_le_log]
  exact ⟨D, le_max_left 3 _,
    (by nlinarith : C * Real.log (D : ℝ) < (1 / 4 : ℝ) * (Real.log (D : ℝ)) ^ 2).trans_le
      (hquad D (by omega))⟩

/-- Entire perturbation $(\varepsilon + s(1 - s))\,L(s, \chi_{-4})$ as $\varepsilon \to 0^+$. -/
noncomputable def perturbationModFour (ε : ℝ) (s : ℂ) : ℂ :=
  ((ε : ℂ) + s * (1 - s)) * quadCharModFour.LFunction s

private theorem logDeriv_perturbationModFour_props {ε : ℝ} (hε : 0 < ε) :
    logDeriv (perturbationModFour ε) 0 = 1 / (ε : ℂ) + logDeriv quadCharModFour.LFunction 0 ∧
      logDeriv (perturbationModFour ε) 1 = -1 / (ε : ℂ) + logDeriv quadCharModFour.LFunction 1 ∧
      deriv (perturbationModFour ε) 1 =
        -quadCharModFour.LFunction 1 + (ε : ℂ) * deriv quadCharModFour.LFunction 1 := by
  obtain ⟨hχ, hL0, _⟩ := quadCharModFour_specialValues
  have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hdiffL := DirichletCharacter.differentiable_LFunction (ne_one_of_odd hχ.2.2.1)
  let q : ℂ → ℂ := (fun _ ↦ (ε : ℂ)) + id * ((fun _ ↦ (1 : ℂ)) - id)
  have hmul : perturbationModFour ε = q * quadCharModFour.LFunction := rfl
  have hL0_ne : quadCharModFour.LFunction 0 ≠ 0 := by norm_num [hL0]
  have hL1_ne := DirichletCharacter.LFunction_apply_one_ne_zero (ne_one_of_odd hχ.2.2.1)
  have hq0 := (hasDerivAt_const (0 : ℂ) (ε : ℂ)).add ((hasDerivAt_id (0 : ℂ)).mul
    ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (0 : ℂ))))
  have hq1 := (hasDerivAt_const (1 : ℂ) (ε : ℂ)).add ((hasDerivAt_id (1 : ℂ)).mul
    ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (1 : ℂ))))
  refine ⟨?_, ?_, ?_⟩
  · rw [hmul, logDeriv_mul 0 (by simpa [q] using hε_ne) hL0_ne hq0.differentiableAt (hdiffL 0),
      logDeriv_apply, hq0.deriv]
    simp
  · rw [hmul, logDeriv_mul 1 (by simpa [q] using hε_ne) hL1_ne hq1.differentiableAt (hdiffL 1),
      logDeriv_apply, hq1.deriv]
    simp [neg_div]
  · rw [hmul, (hq1.mul (hdiffL 1).hasDerivAt).deriv]
    simp

/-- Sharpness of lower bounds on $|L(1, \chi)|$: $F_\varepsilon$ obeys Davenport's identity and
bounded $|F_\varepsilon'(1)|$, yet $|F_\varepsilon'/F_\varepsilon|$ blows up at $0$ and $1$. -/
theorem sharpness_log_deriv_blowup_as_L_one_tends_to_zero :
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      -logDeriv (perturbationModFour ε) 0 - logDeriv (perturbationModFour ε) 1 =
          (oddDigammaShift 4 : ℂ) ∧
        ‖deriv (perturbationModFour ε) 1‖ ≤ Real.pi / 4 + ‖deriv quadCharModFour.LFunction 1‖) ∧
      ∀ B : ℝ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
        B < min ‖logDeriv (perturbationModFour ε) 1‖ ‖logDeriv (perturbationModFour ε) 0‖ := by
  obtain ⟨hχ, _, hL1⟩ := quadCharModFour_specialValues
  refine ⟨fun ε hε hε1 ↦ ?_, fun B ↦ ?_⟩
  · obtain ⟨hd0, hd1, hd_prod⟩ := logDeriv_perturbationModFour_props hε
    have hid : -logDeriv (perturbationModFour ε) 0 - logDeriv (perturbationModFour ε) 1 =
        (oddDigammaShift 4 : ℂ) := by
      rw [hd0, hd1, ← neg_logDeriv_zero_sub_one_of_oddQuad hχ]
      ring
    rw [hd_prod]
    have htri := norm_add_le (-quadCharModFour.LFunction 1)
      ((ε : ℂ) * deriv quadCharModFour.LFunction 1)
    have hn1 : ‖-quadCharModFour.LFunction 1‖ = Real.pi / 4 := by
      rw [norm_neg, hL1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hn2 : ‖(ε : ℂ) * deriv quadCharModFour.LFunction 1‖ ≤
        ‖deriv quadCharModFour.LFunction 1‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      exact mul_le_of_le_one_left (norm_nonneg _) hε1
    exact ⟨hid, by linarith⟩
  · let M : ℝ := max 1 (max B 0 + ‖logDeriv quadCharModFour.LFunction 0‖ +
      ‖logDeriv quadCharModFour.LFunction 1‖ + 1)
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM_pos : 0 < M := by linarith
    let ε : ℝ := 1 / M
    have hε_pos : 0 < ε := div_pos one_pos hM_pos
    obtain ⟨hd0, hd1, _⟩ := logDeriv_perturbationModFour_props hε_pos
    have hinv_norm : ‖(1 : ℂ) / (ε : ℂ)‖ = M := by
      have hdiv_eq : (1 : ℂ) / (ε : ℂ) = (M : ℂ) := by
        dsimp [ε]
        push_cast
        field_simp [hM_pos.ne']
      rw [hdiv_eq, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
    have hM_big : max B 0 + ‖logDeriv quadCharModFour.LFunction 0‖ +
        ‖logDeriv quadCharModFour.LFunction 1‖ + 1 ≤ M := le_max_right _ _
    have hB_le : B ≤ max B 0 := le_max_left B 0
    have hlow (w c : ℂ) (hw : ‖w‖ = M)
        (hc : ‖c‖ ≤ ‖logDeriv quadCharModFour.LFunction 0‖ +
          ‖logDeriv quadCharModFour.LFunction 1‖) : B < ‖w + c‖ := by
      have htri : ‖w‖ ≤ ‖w + c‖ + ‖c‖ := by simpa [add_sub_cancel_right] using norm_sub_le (w + c) c
      linarith
    exact ⟨ε, hε_pos, div_le_one_of_le₀ hM1 hM_pos.le, lt_min
      (hd1 ▸ hlow (-(1 : ℂ) / (ε : ℂ)) _ (by rw [neg_div, norm_neg, hinv_norm])
        (le_add_of_nonneg_left (norm_nonneg _)))
      (hd0 ▸ hlow ((1 : ℂ) / (ε : ℂ)) _ hinv_norm (le_add_of_nonneg_right (norm_nonneg _)))⟩

/-- Sharpness of $\chi \neq 1$: the principal character $\chi_0 = 1$ modulo $D \ge 2$ has
$S_{\chi_0}(D) = \varphi(D) \neq 0$ and unbounded partial sums along multiples of $D$. -/
theorem sharpness_principal_char_linear_growth {D : ℕ} [NeZero D] (hD : 2 ≤ D) :
    partialCharSum (1 : DirichletCharacter ℂ D) D = (D.totient : ℂ) ∧
      partialCharSum (1 : DirichletCharacter ℂ D) D ≠ 0 ∧
      ∀ B : ℝ, ∃ k : ℕ, B < ‖partialCharSum (1 : DirichletCharacter ℂ D) (k * D)‖ := by
  have hD1 : D ≠ 1 := by omega
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbern0 := DirichletCharacter.generalizedBernoulli_zero (1 : DirichletCharacter ℂ D)
  rw [DirichletCharacter.generalizedBernoulli_zero_one] at hbern0
  have hsum_zmod : ∑ a : ZMod D, (1 : DirichletCharacter ℂ D) a = (D.totient : ℂ) :=
    (mul_right_inj' (by simp [hD_ne] : algebraMap ℚ ℂ (D : ℚ)⁻¹ ≠ 0)).mp hbern0.symm
  rw [sum_zmod_eq_sum_range] at hsum_zmod
  have h0 : (1 : DirichletCharacter ℂ D) (0 : ℕ) = 0 := by
    simpa using (1 : DirichletCharacter ℂ D).map_zero' hD1
  have hmul_zero (k : ℕ) : (1 : DirichletCharacter ℂ D) (k * D : ℕ) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
    exact (1 : DirichletCharacter ℂ D).map_zero' hD1
  have hrange_eq (k : ℕ) : partialCharSum (1 : DirichletCharacter ℂ D) (k * D) =
      ∑ n ∈ Finset.range (k * D), (1 : DirichletCharacter ℂ D) n := by
    rw [partialCharSum, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sub _ (by omega : 1 ≤ k * D + 1), Finset.sum_range_succ, hmul_zero k,
      add_zero, Finset.sum_range_one, h0, sub_zero]
  have hmul_D (k : ℕ) :
      partialCharSum (1 : DirichletCharacter ℂ D) (k * D) = (k : ℂ) * (D.totient : ℂ) := by
    rw [hrange_eq]
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_one_mul, Finset.sum_range_add, ih,
        show ∑ x ∈ Finset.range D, (1 : DirichletCharacter ℂ D) (m * D + x : ℕ) =
          ∑ x ∈ Finset.range D, (1 : DirichletCharacter ℂ D) x from
          Finset.sum_congr rfl fun x _ ↦ by
            rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add], hsum_zmod]
      push_cast
      ring
  have hperiod : partialCharSum (1 : DirichletCharacter ℂ D) D = (D.totient : ℂ) := by
    simpa using hmul_D 1
  have htot_pos : 0 < D.totient := Nat.totient_pos.mpr (by omega)
  refine ⟨hperiod, hperiod ▸ Nat.cast_ne_zero.mpr htot_pos.ne', fun B ↦ ?_⟩
  let k : ℕ := Nat.floor (max 0 B) + 1
  refine ⟨k, ?_⟩
  rw [hmul_D k, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hk_gt : B < (k : ℝ) := by
    push_cast [k]
    linarith [le_max_right 0 B, Nat.lt_floor_add_one (max 0 B)]
  nlinarith [show (1 : ℝ) ≤ (D.totient : ℝ) by exact_mod_cast htot_pos, Nat.cast_nonneg (α := ℝ) k]

/-- Sharpness of the integer monotonicity cutoff $n \ge 3$ for $n \mapsto \frac{\log n}{n}$. -/
theorem sharpness_log_div_self_not_antitone_below_three :
    Real.log 1 / 1 < Real.log 2 / 2 ∧ Real.log 2 / 2 < Real.log 3 / 3 := by
  refine ⟨by simpa [Real.log_one] using div_pos (Real.log_pos one_lt_two) two_pos, ?_⟩
  rw [div_lt_div_iff₀ two_pos (by norm_num : (0 : ℝ) < 3),
    show Real.log 2 * 3 = Real.log ((2 : ℝ) ^ 3) by
      rw [Real.log_pow]
      ring,
    show Real.log 3 * 2 = Real.log ((3 : ℝ) ^ 2) by
      rw [Real.log_pow]
      ring]
  exact Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) ^ 3 < (3 : ℝ) ^ 2)
end NumberTheory.Cyclotomic.PolyaLogDerivat1
