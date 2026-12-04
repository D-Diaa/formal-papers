/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.WeightedWienerAlgebra
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The Wiener Algebra, Gelfand Spectrum, Wiener's $1/f$ Theorem, and Winding-Logarithm Factorization

This module specializes `DiscreteConvolution.WeightedAddLpOneAlgebra` to the unweighted discrete
convolution algebra $\mathcal{W} = \ell^1(\mathbb{Z}, \mathbb{C})$
(`DiscreteConvolution.WienerAlgebra`) with unit weight `WeightedAddLpOneAlgebra.expAbsWeight 1`,
and develops its Gelfand spectral theory and Bohr--Wiener--L\'evy exponential-logarithm
factorization under standard Lean axioms.

## Main declarations

* `DiscreteConvolution.WienerAlgebra`: unweighted Wiener convolution Banach algebra
  `WeightedAddLpOneAlgebra ℤ (WeightedAddLpOneAlgebra.expAbsWeight 1)`.
* `DiscreteConvolution.fourierEvalAlgHom`: Fourier series evaluation `WienerAlgebra →ₐ[ℂ] ℂ` at
  angle `θ : ℝ`, with continuity, `2π`-periodicity, point-mass, and Banach exponential lemmas.
* `DiscreteConvolution.spectrum_eq_range_fourierEval`,
  `DiscreteConvolution.isUnit_iff_fourierEval_ne_zero`,
  `DiscreteConvolution.coeff_im_eq_zero_of_mul_eq_one`,
  `DiscreteConvolution.coeff_unit_inv_im_eq_zero`: Gelfand spectrum, Wiener's $1/f$ theorem, and
  preservation of real Fourier coefficients under inversion.
* `DiscreteConvolution.exists_int_mul_exp_eq_of_fourierEval_ne_zero`,
  `DiscreteConvolution.exists_winding_and_real_log_of_fourierEval_ne_zero`: integer winding-number
  and $\ell^1$ real logarithm decomposition of nonvanishing elements of `WienerAlgebra`.
* `DiscreteConvolution.witness_wiener_isUnit_one_third_two_thirds`,
  `DiscreteConvolution.witness_wiener_not_isUnit_half_half`: positive and negative unit witnesses.
-/

public section

noncomputable section

open Filter Set Topology
open scoped NNReal ENNReal ComplexConjugate

namespace DiscreteConvolution

open WeightedAddLpOneAlgebra

/-! ### Unweighted Wiener algebra on `ℤ` -/

section WienerCarrier

/-- Canonical `IsSubmultiplicativeWeight` instance for the constant unit weight
`expAbsWeight 1` on `ℤ`. -/
instance instIsSubmultiplicativeWeightExpAbsWeightOne :
    IsSubmultiplicativeWeight (expAbsWeight 1) :=
  isSubmultiplicativeWeight_expAbsWeight le_rfl

/-- The unweighted Wiener convolution Banach algebra $\ell^1(\mathbb{Z}, \mathbb{C})$, realized as
`WeightedAddLpOneAlgebra ℤ (expAbsWeight 1)`. -/
abbrev WienerAlgebra := WeightedAddLpOneAlgebra ℤ (expAbsWeight 1)

/-- The unit exponential weight `expAbsWeight 1` evaluates identically to `1`. -/
@[simp] theorem expAbsWeight_one_apply (k : ℤ) : expAbsWeight 1 k = 1 := by
  simp [expAbsWeight_def]

/-- In `WienerAlgebra`, the norm equals the unweighted $\ell^1$ sum of coefficient norms. -/
theorem norm_wiener_eq_tsum (a : WienerAlgebra) : ‖a‖ = ∑' k : ℤ, ‖a.coeff k‖ := by
  simpa using (tsum_norm_mul_weight a).symm

/-- Every element of `WienerAlgebra` has summable coefficient norms. -/
theorem summable_norm_coeff_wiener (a : WienerAlgebra) : Summable fun k : ℤ ↦ ‖a.coeff k‖ := by
  simpa using summable_norm_mul_weight a

/-- Every element of `WienerAlgebra` has unconditionally summable coefficients. -/
theorem summable_coeff_wiener (a : WienerAlgebra) : Summable fun k : ℤ ↦ a.coeff k :=
  (summable_norm_coeff_wiener a).of_norm

/-- Every Fourier coefficient of `a : WienerAlgebra` is bounded in norm by `‖a‖`. -/
theorem norm_coeff_le_norm_wiener (a : WienerAlgebra) (k : ℤ) : ‖a.coeff k‖ ≤ ‖a‖ := by
  simpa using norm_coeff_mul_weight_le a k

private theorem single_one_pow (n : ℕ) :
    (single 1 1 : WienerAlgebra) ^ n = single (n : ℤ) 1 := by
  induction n with
  | zero => simp [one_def]
  | succ n ih => rw [pow_succ, ih, single_mul_single, mul_one]; push_cast; rfl

private theorem single_neg_one_pow (n : ℕ) :
    (single (-1) 1 : WienerAlgebra) ^ n = single (-(n : ℤ)) 1 := by
  induction n with
  | zero => simp [one_def]
  | succ n ih => rw [pow_succ, ih, single_mul_single, mul_one]; congr 1; omega

private theorem single_mul_single_neg (m : ℤ) :
    (single m 1 : WienerAlgebra) * single (-m) 1 = 1 := by
  rw [single_mul_single, add_neg_cancel, mul_one, one_def]

private theorem exp_add_comm {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (x y : A) : NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (Commute.all x y)
    ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)

end WienerCarrier

/-! ### Fourier series evaluation algebra homomorphism -/

section FourierEval

private theorem norm_exp_I_mul_int_mul (θ : ℝ) (k : ℤ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))‖ = 1 := by
  rw [show Complex.I * (k : ℂ) * (θ : ℂ) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem summable_coeff_mul_exp (θ : ℝ) (a : WienerAlgebra) :
    Summable fun k : ℤ ↦ a.coeff k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
  refine Summable.of_norm <| (summable_norm_coeff_wiener a).congr fun k ↦ ?_
  rw [norm_mul, norm_exp_I_mul_int_mul, mul_one]

private theorem norm_tsum_coeff_mul_exp_le (θ : ℝ) (a : WienerAlgebra) :
    ‖∑' k : ℤ, a.coeff k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))‖ ≤ ‖a‖ := by
  have hnorm : Summable fun k : ℤ ↦
      ‖a.coeff k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))‖ :=
    (summable_norm_coeff_wiener a).congr fun k ↦ by rw [norm_mul, norm_exp_I_mul_int_mul, mul_one]
  calc ‖∑' k : ℤ, a.coeff k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))‖
      ≤ ∑' k : ℤ, ‖a.coeff k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))‖ :=
        norm_tsum_le_tsum_norm hnorm
    _ = ∑' k : ℤ, ‖a.coeff k‖ := tsum_congr fun k ↦ by
        rw [norm_mul, norm_exp_I_mul_int_mul, mul_one]
    _ = ‖a‖ := (norm_wiener_eq_tsum a).symm

private def fourierEvalCLM (θ : ℝ) : WienerAlgebra →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ∑' k : ℤ, a.coeff k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))
      map_add' := fun a b ↦ by
        simp only [coeff_add, add_mul]
        exact (summable_coeff_mul_exp θ a).tsum_add (summable_coeff_mul_exp θ b)
      map_smul' := fun c a ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        refine (tsum_congr fun k ↦ ?_).trans ((summable_coeff_mul_exp θ a).tsum_mul_left c)
        rw [coeff_smul, mul_assoc] }
    1 (fun a ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using norm_tsum_coeff_mul_exp_le θ a)

private theorem fourierEvalCLM_single (θ : ℝ) (k : ℤ) (c : ℂ) :
    fourierEvalCLM θ (single k c) = c * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
  change (∑' j : ℤ, (single k c : WienerAlgebra).coeff j *
    Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))) = _
  rw [tsum_eq_single k (fun j hj ↦ by rw [coeff_single_of_ne c hj, zero_mul]), coeff_single_self]

private theorem fourierEvalCLM_mul (θ : ℝ) (a b : WienerAlgebra) :
    fourierEvalCLM θ (a * b) = fourierEvalCLM θ a * fourierEvalCLM θ b := by
  have hsingle_b (j : ℤ) : fourierEvalCLM θ (single j (a.coeff j) * b) =
      fourierEvalCLM θ (single j (a.coeff j)) * fourierEvalCLM θ b := by
    have hL := (WeightedAddLpOneAlgebra.hasSum_single b).mapL
      ((fourierEvalCLM θ).comp (ContinuousLinearMap.mulLeftRight ℂ WienerAlgebra
        (single j (a.coeff j)) 1))
    have hR := ((WeightedAddLpOneAlgebra.hasSum_single b).mapL (fourierEvalCLM θ)).mul_left
      (fourierEvalCLM θ (single j (a.coeff j)))
    have hU := hL.unique (hR.congr_fun fun l ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply, mul_one,
        single_mul_single, fourierEvalCLM_single]
      rw [mul_mul_mul_comm, ← Complex.exp_add]; congr 2; push_cast; ring)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
      mul_one] using hU
  have hL := ((WeightedAddLpOneAlgebra.hasSum_single a).mapL
    ((fourierEvalCLM θ).comp (ContinuousLinearMap.mulLeftRight ℂ WienerAlgebra 1 b))).congr_fun
    fun j ↦ by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
        one_mul] using (hsingle_b j).symm
  have hU := hL.unique (((WeightedAddLpOneAlgebra.hasSum_single a).mapL
    (fourierEvalCLM θ)).mul_right (fourierEvalCLM θ b))
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
    one_mul] using hU

/-- Pointwise Fourier series evaluation `a ↦ ∑' k : ℤ, a.coeff k * exp (I * k * θ)` as a unital
`ℂ`-algebra homomorphism on `WienerAlgebra`. -/
def fourierEvalAlgHom (θ : ℝ) : WienerAlgebra →ₐ[ℂ] ℂ where
  toFun := fourierEvalCLM θ
  map_one' := by simp [one_def, fourierEvalCLM_single]
  map_mul' := fourierEvalCLM_mul θ
  map_zero' := (fourierEvalCLM θ).map_zero
  map_add' := (fourierEvalCLM θ).map_add
  commutes' c := by simp [algebraMap_eq_single, fourierEvalCLM_single]

/-- Unapplied definitional equation for `fourierEvalAlgHom`. -/
theorem fourierEvalAlgHom_def (θ : ℝ) :
    (fourierEvalAlgHom θ : WienerAlgebra → ℂ) =
      fun a ↦ ∑' k : ℤ, a.coeff k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
  rfl

/-- Pointwise evaluation formula for `fourierEvalAlgHom θ a`. -/
@[grind =] theorem fourierEvalAlgHom_apply (θ : ℝ) (a : WienerAlgebra) :
    fourierEvalAlgHom θ a =
      ∑' k : ℤ, a.coeff k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
  rfl

/-- Uniform bound `‖fourierEvalAlgHom θ a‖ ≤ ‖a‖` by the $\ell^1$ norm. -/
theorem norm_fourierEvalAlgHom_le (θ : ℝ) (a : WienerAlgebra) :
    ‖fourierEvalAlgHom θ a‖ ≤ ‖a‖ :=
  norm_tsum_coeff_mul_exp_le θ a

/-- For each fixed angle `θ : ℝ`, `fourierEvalAlgHom θ` is continuous on `WienerAlgebra`. -/
theorem continuous_fourierEvalAlgHom (θ : ℝ) : Continuous (fourierEvalAlgHom θ) :=
  (fourierEvalCLM θ).continuous

/-- For each `a : WienerAlgebra`, `θ ↦ fourierEvalAlgHom θ a` is a continuous function on `ℝ`. -/
theorem continuous_fourierEvalAlgHom_left (a : WienerAlgebra) :
    Continuous fun θ : ℝ ↦ fourierEvalAlgHom θ a := by
  simp only [fourierEvalAlgHom_apply]
  refine continuous_tsum (fun k ↦ by fun_prop) (summable_norm_coeff_wiener a) fun k θ ↦ ?_
  rw [norm_mul, norm_exp_I_mul_int_mul, mul_one]

/-- `fourierEvalAlgHom` is `2π`-periodic in the angle variable `θ`. -/
@[simp] theorem fourierEvalAlgHom_add_two_pi (θ : ℝ) (a : WienerAlgebra) :
    fourierEvalAlgHom (θ + 2 * Real.pi) a = fourierEvalAlgHom θ a := by
  simp only [fourierEvalAlgHom_apply]
  refine tsum_congr fun k ↦ congrArg (a.coeff k * ·) ?_
  rw [show Complex.I * (k : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (k : ℂ) * (θ : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Periodicity predicate `Function.Periodic (fourierEvalAlgHom · a) (2 * π)`. -/
theorem periodic_fourierEvalAlgHom (a : WienerAlgebra) :
    Function.Periodic (fun θ : ℝ ↦ fourierEvalAlgHom θ a) (2 * Real.pi) :=
  fun θ ↦ fourierEvalAlgHom_add_two_pi θ a

/-- At `θ = 0`, `fourierEvalAlgHom 0 a` is the sum of all Fourier coefficients of `a`. -/
theorem fourierEvalAlgHom_zero_apply (a : WienerAlgebra) :
    fourierEvalAlgHom 0 a = ∑' k : ℤ, a.coeff k := by
  simp [fourierEvalAlgHom_apply]

/-- Evaluation of `fourierEvalAlgHom θ` on a point mass `single k c`. -/
@[simp, grind =] theorem fourierEvalAlgHom_single (θ : ℝ) (k : ℤ) (c : ℂ) :
    fourierEvalAlgHom θ (single k c) = c * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) :=
  fourierEvalCLM_single θ k c

/-- `fourierEvalAlgHom θ` intertwines `NormedSpace.exp` on `WienerAlgebra` with `Complex.exp`. -/
@[simp] theorem fourierEvalAlgHom_exp (θ : ℝ) (a : WienerAlgebra) :
    fourierEvalAlgHom θ (NormedSpace.exp a) = Complex.exp (fourierEvalAlgHom θ a) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (fourierEvalAlgHom θ)
    (continuous_fourierEvalAlgHom θ) a
    ((NormedSpace.expSeries_radius_eq_top ℂ WienerAlgebra).symm ▸ edist_lt_top _ _)

end FourierEval

/-! ### Gelfand spectrum, Wiener's $1/f$ theorem, and real-coefficient inverses -/

section SpectrumAndUnits

private theorem exists_angle_of_character (φ : WeakDual.characterSpace ℂ WienerAlgebra) :
    ∃ θ : ℝ, ∀ a : WienerAlgebra, φ a = fourierEvalAlgHom θ a := by
  let z : ℂ := φ (single 1 1)
  let w : ℂ := φ (single (-1) 1)
  have hzw : z * w = 1 := by rw [← map_mul φ, single_mul_single_neg 1, map_one φ]
  have hz_le : ‖z‖ ≤ 1 := by
    have hball := spectrum.subset_closedBall_norm (single 1 1 : WienerAlgebra)
      (WeakDual.CharacterSpace.apply_mem_spectrum φ (single 1 1))
    simpa [Metric.mem_closedBall, dist_zero_right] using hball
  have hw_le : ‖w‖ ≤ 1 := by
    have hball := spectrum.subset_closedBall_norm (single (-1) 1 : WienerAlgebra)
      (WeakDual.CharacterSpace.apply_mem_spectrum φ (single (-1) 1))
    simpa [Metric.mem_closedBall, dist_zero_right] using hball
  have hprod_norm : ‖z‖ * ‖w‖ = 1 := by simpa [norm_mul] using congrArg norm hzw
  have hz_norm : ‖z‖ = 1 := by nlinarith [norm_nonneg z, norm_nonneg w]
  let θ : ℝ := Complex.arg z
  have hexp_θ : Complex.exp (Complex.I * (θ : ℂ)) = z := by
    simpa [θ, hz_norm, mul_comm] using Complex.norm_mul_exp_arg_mul_I z
  have hexp_neg_θ : Complex.exp (-Complex.I * (θ : ℂ)) = w := by
    apply mul_left_cancel₀ (a := z) (by intro hz0; simp [hz0] at hz_norm)
    rw [hzw, ← hexp_θ, ← Complex.exp_add, show Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 by
      ring, Complex.exp_zero]
  have hsingle_one (k : ℤ) :
      φ (single k 1) = Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
    cases k with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, ← single_one_pow n, map_pow φ,
        show φ (single 1 1) = z from rfl, ← hexp_θ, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    | negSucc n =>
      rw [show Int.negSucc n = -(((n + 1 : ℕ) : ℤ)) from rfl, ← single_neg_one_pow (n + 1),
        map_pow φ, show φ (single (-1) 1) = w from rfl, ← hexp_neg_θ, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
  refine ⟨θ, fun a ↦
    ((WeightedAddLpOneAlgebra.hasSum_single a).mapL (WeakDual.CharacterSpace.toCLM φ)).unique
      (((WeightedAddLpOneAlgebra.hasSum_single a).mapL (fourierEvalCLM θ)).congr_fun fun k ↦ ?_)⟩
  have hsmul : (single k (a.coeff k) : WienerAlgebra) = a.coeff k • single k 1 := by
    rw [← single_smul, mul_one]
  change φ (single k (a.coeff k)) = fourierEvalCLM θ (single k (a.coeff k))
  rw [fourierEvalCLM_single, hsmul, map_smul φ, smul_eq_mul, hsingle_one k]

/-- The Gelfand spectrum of any `a : WienerAlgebra` over `ℂ` coincides with the range of its
Fourier series `θ ↦ fourierEvalAlgHom θ a` on `ℝ`. -/
theorem spectrum_eq_range_fourierEval (a : WienerAlgebra) :
    spectrum ℂ a = Set.range (fun θ : ℝ ↦ fourierEvalAlgHom θ a) := by
  ext z
  rw [WeakDual.CharacterSpace.mem_spectrum_iff_exists, Set.mem_range]
  constructor
  · rintro ⟨φ, rfl⟩
    obtain ⟨θ, hθ⟩ := exists_angle_of_character φ
    exact ⟨θ, (hθ a).symm⟩
  · rintro ⟨θ, rfl⟩
    exact WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp
      (AlgHom.apply_mem_spectrum (fourierEvalAlgHom θ) a)

/-- **Wiener's $1/f$ theorem**: an element `a : WienerAlgebra` is invertible in `WienerAlgebra` if
and only if its Fourier series `fourierEvalAlgHom θ a` vanishes nowhere on `ℝ`. -/
theorem isUnit_iff_fourierEval_ne_zero (a : WienerAlgebra) :
    IsUnit a ↔ ∀ θ : ℝ, fourierEvalAlgHom θ a ≠ 0 := by
  rw [← spectrum.zero_notMem_iff (R := ℂ), spectrum_eq_range_fourierEval, Set.mem_range,
    not_exists]

private def conjCoeff (a : WienerAlgebra) : WienerAlgebra :=
  ofCoeff (fun k : ℤ ↦ star (a.coeff k)) (by
    simpa [expAbsWeight_one_apply] using summable_norm_coeff_wiener a)

private theorem coeff_conjCoeff (a : WienerAlgebra) (k : ℤ) :
    (conjCoeff a).coeff k = star (a.coeff k) :=
  coeff_ofCoeff _ _ k

private theorem conjCoeff_one : conjCoeff 1 = 1 := by
  apply ext_coeff; intro k; rw [coeff_conjCoeff]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [coeff_one_of_ne hk]

private theorem conjCoeff_mul (a b : WienerAlgebra) :
    conjCoeff (a * b) = conjCoeff a * conjCoeff b := by
  apply ext_coeff; intro k
  rw [coeff_conjCoeff, coeff_mul_apply, coeff_mul_apply,
    show star (∑' j : ℤ, a.coeff j * b.coeff (k - j)) =
      ∑' j : ℤ, star (a.coeff j * b.coeff (k - j)) from Complex.conjCLE.map_tsum]
  exact tsum_congr fun j ↦ by simp [coeff_conjCoeff]

private theorem conjCoeff_eq_self_iff {a : WienerAlgebra} :
    conjCoeff a = a ↔ ∀ k : ℤ, (a.coeff k).im = 0 := by
  refine ⟨fun h k ↦ Complex.conj_eq_iff_im.mp ?_, fun h ↦ ext_coeff fun k ↦ ?_⟩
  · simpa [coeff_conjCoeff] using congrArg (fun x : WienerAlgebra ↦ x.coeff k) h
  · rw [coeff_conjCoeff]; exact Complex.conj_eq_iff_im.mpr (h k)

private theorem fourierEvalAlgHom_conjCoeff (θ : ℝ) (a : WienerAlgebra) :
    fourierEvalAlgHom θ (conjCoeff a) = star (fourierEvalAlgHom (-θ) a) := by
  rw [fourierEvalAlgHom_apply, fourierEvalAlgHom_apply,
    show star (∑' k : ℤ, a.coeff k * Complex.exp (Complex.I * (k : ℂ) * ((-θ : ℝ) : ℂ))) =
      ∑' k : ℤ, star (a.coeff k * Complex.exp (Complex.I * (k : ℂ) * ((-θ : ℝ) : ℂ))) from
      Complex.conjCLE.map_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [coeff_conjCoeff, star_mul', RCLike.star_def, ← Complex.exp_conj]
  congr 2; simp [Complex.conj_ofReal]

/-- If `a : WienerAlgebra` has real Fourier coefficients and `a * b = 1`, then `b` also has real
Fourier coefficients. -/
theorem coeff_im_eq_zero_of_mul_eq_one {a b : WienerAlgebra}
    (hre : ∀ k : ℤ, (a.coeff k).im = 0) (hab : a * b = 1) (k : ℤ) :
    (b.coeff k).im = 0 := by
  have ha : conjCoeff a = a := conjCoeff_eq_self_iff.mpr hre
  have hab_conj : a * conjCoeff b = 1 := by
    rw [← ha, ← conjCoeff_mul, hab, conjCoeff_one]
  have hb : conjCoeff b = b := by
    calc conjCoeff b = (b * a) * conjCoeff b := by rw [mul_comm b a, hab, one_mul]
      _ = b * (a * conjCoeff b) := mul_assoc _ _ _
      _ = b := by rw [hab_conj, mul_one]
  exact conjCoeff_eq_self_iff.mp hb k

/-- If `a : WienerAlgebra` has real Fourier coefficients and is a unit, its inverse in
`WienerAlgebra` also has real Fourier coefficients. -/
theorem coeff_unit_inv_im_eq_zero {a : WienerAlgebra}
    (hre : ∀ k : ℤ, (a.coeff k).im = 0) (ha : IsUnit a) (k : ℤ) :
    ((↑ha.unit⁻¹ : WienerAlgebra).coeff k).im = 0 :=
  coeff_im_eq_zero_of_mul_eq_one hre ha.mul_val_inv k

end SpectrumAndUnits

/-! ### Stone--Weierstrass approximation, Banach logarithm, and winding factorization -/

section WindingAndLog

private def conjFlip (a : WienerAlgebra) : WienerAlgebra :=
  ofCoeff (fun k : ℤ ↦ star (a.coeff (-k))) (by
    exact (((Equiv.neg ℤ).summable_iff.2 (summable_norm_coeff_wiener a)).congr fun k ↦ by simp))

private theorem fourierEvalAlgHom_conjFlip (θ : ℝ) (a : WienerAlgebra) :
    fourierEvalAlgHom θ (conjFlip a) = star (fourierEvalAlgHom θ a) := by
  rw [fourierEvalAlgHom_apply, fourierEvalAlgHom_apply,
    show star (∑' k : ℤ, a.coeff k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) =
      ∑' k : ℤ, star (a.coeff k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) from
      Complex.conjCLE.map_tsum,
    ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [Equiv.neg_apply, conjFlip, coeff_ofCoeff, neg_neg, star_mul', RCLike.star_def,
    ← Complex.exp_conj]
  congr 2; simp [Complex.conj_ofReal]

private def toAddCircleAlgHom : WienerAlgebra →ₐ[ℂ] C(AddCircle (2 * Real.pi), ℂ) where
  toFun a := ⟨(periodic_fourierEvalAlgHom a).lift,
    continuous_coinduced_dom.mpr (continuous_fourierEvalAlgHom_left a)⟩
  map_one' := by
    ext x; induction x using QuotientAddGroup.induction_on with
    | _ θ => exact map_one (fourierEvalAlgHom θ)
  map_mul' a b := by
    ext x; induction x using QuotientAddGroup.induction_on with
    | _ θ => exact map_mul (fourierEvalAlgHom θ) a b
  map_zero' := by
    ext x; induction x using QuotientAddGroup.induction_on with
    | _ θ => exact map_zero (fourierEvalAlgHom θ)
  map_add' a b := by
    ext x; induction x using QuotientAddGroup.induction_on with
    | _ θ => exact map_add (fourierEvalAlgHom θ) a b
  commutes' c := by
    ext x; induction x using QuotientAddGroup.induction_on with
    | _ θ => exact AlgHomClass.commutes (fourierEvalAlgHom θ) c

private theorem toAddCircleAlgHom_apply_mk (a : WienerAlgebra) (θ : ℝ) :
    toAddCircleAlgHom a (θ : AddCircle (2 * Real.pi)) = fourierEvalAlgHom θ a := rfl

private theorem exists_wiener_approx_periodic {h : ℝ → ℂ} (hcont : Continuous h)
    (hper : Function.Periodic h (2 * Real.pi)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : WienerAlgebra, ∀ θ : ℝ, ‖fourierEvalAlgHom θ p - h θ‖ < ε := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let A : StarSubalgebra ℂ C(AddCircle (2 * Real.pi), ℂ) :=
    { toAddCircleAlgHom.range with
      star_mem' := by
        rintro _ ⟨a, rfl⟩
        refine ⟨conjFlip a, ?_⟩
        ext x; induction x using QuotientAddGroup.induction_on
        exact fourierEvalAlgHom_conjFlip _ a }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    let e₁ : WienerAlgebra := single 1 1
    refine ⟨_, ⟨toAddCircleAlgHom e₁, ⟨e₁, rfl⟩, rfl⟩, fun heq ↦ hxy ?_⟩
    apply AddCircle.homeomorphCircle'.injective; apply Subtype.ext
    induction x using QuotientAddGroup.induction_on with | _ θ₁ => ?_
    induction y using QuotientAddGroup.induction_on with | _ θ₂ => ?_
    dsimp at heq
    rw [toAddCircleAlgHom_apply_mk, toAddCircleAlgHom_apply_mk] at heq
    simpa [e₁, fourierEvalAlgHom_single, AddCircle.homeomorphCircle'_apply_mk,
      Circle.coe_exp, mul_comm] using heq
  have hdense : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let H : C(AddCircle (2 * Real.pi), ℂ) := ⟨hper.lift, continuous_coinduced_dom.mpr hcont⟩
  have hmem : H ∈ closure (A : Set C(AddCircle (2 * Real.pi), ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, hdense]; trivial
  obtain ⟨_, ⟨p, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  rw [dist_comm, dist_eq_norm, ContinuousMap.norm_lt_iff _ hε] at hdist
  exact ⟨p, fun θ ↦ hdist (θ : AddCircle (2 * Real.pi))⟩

private theorem summable_geometric_of_spectralRadius_lt_half {A : Type*} [NormedCommRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {x : A} (hr : spectralRadius ℂ x < (1 / 2 : ℝ≥0)) :
    Summable fun n : ℕ ↦ (5 / 4 : ℝ) ^ n * ‖x ^ n‖ := by
  have hlt : spectralRadius ℂ x < ((3 / 5 : ℝ≥0) : ℝ≥0∞) :=
    hr.trans (by exact_mod_cast (show (1 / 2 : ℝ) < 3 / 5 by norm_num))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp <|
    (spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius x).eventually (gt_mem_nhds hlt)
  have hbound : ∀ n ≥ max N 1, (5 / 4 : ℝ) ^ n * ‖x ^ n‖ ≤ (3 / 4 : ℝ) ^ n := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one
      (le_trans (le_max_right _ _) hn))
    have h_pow := ENNReal.rpow_le_rpow (hN n (le_trans (le_max_left _ _) hn)).le hn_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hn_pos.ne', ENNReal.rpow_one,
      ENNReal.rpow_natCast, ← ENNReal.coe_pow] at h_pow
    have h_nn : (‖x ^ n‖₊ : ℝ≥0) ≤ (3 / 5 : ℝ≥0) ^ n := ENNReal.coe_le_coe.mp h_pow
    have h_real : ‖x ^ n‖ ≤ (3 / 5 : ℝ) ^ n := mod_cast h_nn
    calc (5 / 4 : ℝ) ^ n * ‖x ^ n‖ ≤ (5 / 4 : ℝ) ^ n * (3 / 5 : ℝ) ^ n := by gcongr
      _ = (3 / 4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  rw [← summable_nat_add_iff (max N 1)]
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ hbound _ (Nat.le_add_left _ _))
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective (max N 1)))

private theorem exists_exp_eq_one_add_of_spectralRadius_lt {A : Type*} [NormedCommRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {x : A} (hr : spectralRadius ℂ x < (1 / 2 : ℝ≥0)) :
    ∃ v : A, NormedSpace.exp v = 1 + x := by
  have hu0 := summable_geometric_of_spectralRadius_lt_half hr
  have hu : Summable fun n : ℕ ↦ (5 / 4 : ℝ) ^ n * ‖x ^ (n + 1)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hu0.mul_right ‖x‖)
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_mul_le (x ^ n) x) (by positivity)
  let g : ℕ → ℂ → A := fun n z ↦
    ((-1 : ℂ) ^ n * z ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) • x ^ (n + 1)
  let g' : ℕ → ℂ → A := fun n z ↦ (-z) ^ n • x ^ (n + 1)
  let L : ℂ → A := fun z ↦ ∑' n : ℕ, g n z
  let s : Set ℂ := Metric.ball 0 (5 / 4)
  have hg_deriv : ∀ n : ℕ, ∀ z ∈ s, HasDerivAt (g n) (g' n z) z := by
    intro n z _
    have h1 := ((hasDerivAt_pow (n + 1) z).const_mul ((-1 : ℂ) ^ n)).div_const ((n + 1 : ℕ) : ℂ)
    have hn0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    refine (h1.congr_deriv ?_).smul_const (x ^ (n + 1))
    rw [Nat.add_sub_cancel, mul_left_comm, mul_div_cancel_left₀ _ hn0, ← mul_pow, neg_one_mul]
  have hg'_bound : ∀ n : ℕ, ∀ z ∈ s, ‖g' n z‖ ≤ (5 / 4 : ℝ) ^ n * ‖x ^ (n + 1)‖ := by
    intro n z hz
    have hz_le : ‖z‖ ≤ 5 / 4 := (by simpa [s, Metric.mem_ball] using hz : ‖z‖ < 5 / 4).le
    rw [norm_smul, norm_pow, norm_neg]; gcongr
  have hg0 : Summable fun n : ℕ ↦ g n 0 := by
    simp only [g, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_div, zero_smul]
    exact summable_zero
  have hL_deriv : ∀ z ∈ s, HasDerivAt L (∑' n : ℕ, g' n z) z := fun z hz ↦
    hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball 0 (5 / 4)).isPreconnected
      hg_deriv hg'_bound (Metric.mem_ball_self (by norm_num)) hg0 hz
  have hL'_eq : ∀ z ∈ s, (1 + z • x) * (∑' n : ℕ, g' n z) = x := by
    intro z hz
    have hz_le : ‖z‖ ≤ 5 / 4 := (by simpa [s, Metric.mem_ball] using hz : ‖z‖ < 5 / 4).le
    let y : A := (-z) • x
    have hy_sum : Summable fun n : ℕ ↦ y ^ n := by
      refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hu0
      simp only [y, smul_pow, norm_smul, norm_pow, norm_neg]; gcongr
    have htel : (1 - y) * (∑' n : ℕ, y ^ n) = 1 := by
      rw [sub_mul, one_mul]
      have hmul := (ContinuousLinearMap.mulLeftRight ℂ A y 1).map_tsum hy_sum
      simp only [ContinuousLinearMap.mulLeftRight_apply, mul_one, ← pow_succ'] at hmul
      rw [hmul, hy_sum.tsum_eq_zero_add, pow_zero, add_sub_cancel_right]
    have hg'_y : (∑' n : ℕ, g' n z) = (∑' n : ℕ, y ^ n) * x := by
      have hmul := (ContinuousLinearMap.mulLeftRight ℂ A 1 x).map_tsum hy_sum
      simp only [ContinuousLinearMap.mulLeftRight_apply, one_mul] at hmul
      refine (tsum_congr fun n ↦ ?_).trans hmul.symm
      dsimp only [g', y]
      rw [pow_succ, ← smul_mul_assoc, ← smul_pow]
    rw [show 1 + z • x = 1 - y by simp [y, sub_neg_eq_add], hg'_y, ← mul_assoc, htel, one_mul]
  let F : ℂ → A := fun z ↦ (1 + z • x) * NormedSpace.exp (-L z)
  have hF_deriv : ∀ z ∈ s, HasDerivAt F 0 z := by
    intro z hz
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 + w • x) x z := by
      simpa using ((hasDerivAt_id z).smul_const x).const_add (1 : A)
    have h2 : HasDerivAt (fun w : ℂ ↦ NormedSpace.exp (-L w))
        (-(NormedSpace.exp (-L z) * ∑' n : ℕ, g' n z)) z := by
      have hexp := (hasFDerivAt_exp (𝕂 := ℂ) (x := -L z)).comp_hasDerivAt z (hL_deriv z hz).neg
      exact hexp.congr_deriv (by simp [smul_eq_mul])
    refine (h1.mul h2).congr_deriv ?_
    calc x * NormedSpace.exp (-L z) +
          (1 + z • x) * -(NormedSpace.exp (-L z) * ∑' n : ℕ, g' n z)
        = (x - (1 + z • x) * (∑' n : ℕ, g' n z)) * NormedSpace.exp (-L z) := by ring
      _ = 0 := by rw [hL'_eq z hz, sub_self, zero_mul]
  have hF10 : F 1 = F 0 :=
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 (5 / 4)).isPreconnected
      (fun z hz ↦ (hF_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hF_deriv z hz).deriv)
      (by simp [Metric.mem_ball]; norm_num) (Metric.mem_ball_self (by norm_num))
  have hL0 : L 0 = 0 := by simp [L, g, zero_pow (Nat.succ_ne_zero _)]
  have hprod : (1 + x) * NormedSpace.exp (-L 1) = 1 := by simpa [F, hL0] using hF10
  refine ⟨L 1, ?_⟩
  calc NormedSpace.exp (L 1)
      = ((1 + x) * NormedSpace.exp (-L 1)) * NormedSpace.exp (L 1) := by rw [hprod, one_mul]
    _ = (1 + x) * (NormedSpace.exp (-L 1) * NormedSpace.exp (L 1)) := mul_assoc _ _ _
    _ = 1 + x := by rw [← exp_add_comm, neg_add_cancel, NormedSpace.exp_zero, mul_one]

private theorem exists_continuous_lift_periodic_ne_zero {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_ne : ∀ θ : ℝ, f θ ≠ 0) (z₀ : ℂ)
    (hz₀ : Complex.exp z₀ = f 0) :
    ∃ (m : ℤ) (h : ℝ → ℂ), Continuous h ∧ Function.Periodic h (2 * Real.pi) ∧ h 0 = z₀ ∧
      ∀ θ : ℝ, f θ = Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ) + h θ) := by
  let f' : C(ℝ, {z : ℂ // z ≠ 0}) := ⟨fun θ ↦ ⟨f θ, hf_ne θ⟩, hf_cont.subtype_mk hf_ne⟩
  obtain ⟨F, ⟨hF0, hFlift⟩, -⟩ :=
    Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f' 0 z₀ (Subtype.ext hz₀)
  have hF_exp : ∀ θ : ℝ, Complex.exp (F θ) = f θ := fun θ ↦
    congrArg Subtype.val (congr_fun hFlift θ)
  have hdiff_exp : ∀ θ : ℝ, Complex.exp (F (θ + 2 * Real.pi) - F θ) = 1 := fun θ ↦ by
    rw [Complex.exp_sub, hF_exp, hF_exp, hf_per θ, div_self (hf_ne θ)]
  have hdiff_const : ∀ θ : ℝ, F (θ + 2 * Real.pi) - F θ = F (2 * Real.pi) - z₀ := by
    intro θ
    have hconst := Complex.isCoveringMap_exp.const_of_comp
      (g := fun t : ℝ ↦ F (t + 2 * Real.pi) - F t)
      ((F.continuous.comp (continuous_id.add continuous_const)).sub F.continuous)
      (fun t₁ t₂ ↦ Subtype.ext (by dsimp; rw [hdiff_exp t₁, hdiff_exp t₂])) θ 0
    simpa [hF0] using hconst
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (by simpa [hF0] using hdiff_exp 0)
  let h : ℝ → ℂ := fun θ ↦ F θ - Complex.I * (m : ℂ) * (θ : ℂ)
  refine ⟨m, h, F.continuous.sub (continuous_const.mul Complex.continuous_ofReal),
    fun θ ↦ ?_, by simp [h, hF0], fun θ ↦ by dsimp [h]; rw [add_sub_cancel, ← hF_exp θ]⟩
  dsimp [h]
  have hstep : F (θ + 2 * Real.pi) = F θ + (m : ℂ) * (2 * Real.pi * Complex.I) := by
    calc F (θ + 2 * Real.pi) = F θ + (F (θ + 2 * Real.pi) - F θ) := by ring
      _ = F θ + (m : ℂ) * (2 * Real.pi * Complex.I) := by rw [hdiff_const θ, hm]
  rw [hstep]; push_cast; ring

/-- **Bohr--Wiener--L\'evy factorization**: every `a : WienerAlgebra` whose Fourier series
`fourierEvalAlgHom θ a` is everywhere nonzero on `ℝ` factors in `WienerAlgebra` as
`single m 1 * NormedSpace.exp w` for an integer winding number `m : ℤ` and an element
`w : WienerAlgebra`. -/
theorem exists_int_mul_exp_eq_of_fourierEval_ne_zero {a : WienerAlgebra}
    (hne : ∀ θ : ℝ, fourierEvalAlgHom θ a ≠ 0) :
    ∃ (m : ℤ) (w : WienerAlgebra), a = single m 1 * NormedSpace.exp w := by
  obtain ⟨m, h, hh_cont, hh_per, -, hh_eq⟩ :=
    exists_continuous_lift_periodic_ne_zero (continuous_fourierEvalAlgHom_left a)
      (periodic_fourierEvalAlgHom a) hne (Complex.log (fourierEvalAlgHom 0 a))
      (Complex.exp_log (hne 0))
  obtain ⟨p, hp⟩ := exists_wiener_approx_periodic hh_cont hh_per (ε := 1 / 8) (by norm_num)
  let u : WienerAlgebra := a * single (-m) 1 * NormedSpace.exp (-p)
  have hu_spec : ∀ z ∈ spectrum ℂ (u - 1), ‖z‖₊ < (1 / 2 : ℝ≥0) := by
    intro z hz
    rw [spectrum_eq_range_fourierEval] at hz
    obtain ⟨θ, rfl⟩ := hz
    change ‖fourierEvalAlgHom θ (u - 1)‖ < (1 / 2 : ℝ)
    have heval : fourierEvalAlgHom θ (u - 1) =
        Complex.exp (h θ - fourierEvalAlgHom θ p) - 1 := by
      simp only [u, map_sub, map_one, map_mul, map_neg, fourierEvalAlgHom_single,
        fourierEvalAlgHom_exp, hh_eq θ, one_mul]
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring
    have hdiff : ‖h θ - fourierEvalAlgHom θ p‖ < 1 / 8 := by simpa [norm_sub_rev] using hp θ
    rw [heval]
    calc ‖Complex.exp (h θ - fourierEvalAlgHom θ p) - 1‖
        ≤ 2 * ‖h θ - fourierEvalAlgHom θ p‖ :=
          Complex.norm_exp_sub_one_le (hdiff.le.trans (by norm_num))
      _ < 1 / 2 := by linarith
  obtain ⟨v, hv⟩ := exists_exp_eq_one_add_of_spectralRadius_lt
    (spectrum.spectralRadius_lt_of_forall_lt (u - 1) hu_spec)
  have hv_u : NormedSpace.exp v = u := by simpa using hv
  refine ⟨m, v + p, ?_⟩
  calc a = a * (single (-m) 1 * single m 1) * (NormedSpace.exp (-p) * NormedSpace.exp p) := by
        rw [mul_comm (single (-m) 1) (single m 1), single_mul_single_neg m,
          ← exp_add_comm, neg_add_cancel, NormedSpace.exp_zero, mul_one, mul_one]
    _ = single m 1 * (u * NormedSpace.exp p) := by simp only [u]; ring
    _ = single m 1 * NormedSpace.exp (v + p) := by rw [← hv_u, exp_add_comm]

/-- **Real winding-logarithm representation**: if `a : WienerAlgebra` has real Fourier coefficients,
satisfies `fourierEvalAlgHom 0 a = 1`, and vanishes nowhere on `ℝ`, then there exist an integer
winding number `m : ℤ` and an $\ell^1$ real sequence `b : ℤ → ℝ` with `b 0 = 0` such that
`fourierEvalAlgHom θ a = exp (I * m * θ + ∑' k : ℤ, b k * (exp (I * k * θ) - 1))` for all
`θ : ℝ`. -/
theorem exists_winding_and_real_log_of_fourierEval_ne_zero {a : WienerAlgebra}
    (hre : ∀ k : ℤ, (a.coeff k).im = 0) (h0 : fourierEvalAlgHom 0 a = 1)
    (hne : ∀ θ : ℝ, fourierEvalAlgHom θ a ≠ 0) :
    ∃ (m : ℤ) (b : ℤ → ℝ), b 0 = 0 ∧ Summable (fun k : ℤ ↦ |b k|) ∧
      ∀ θ : ℝ, fourierEvalAlgHom θ a =
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ) +
          ∑' k : ℤ, (b k : ℂ) * (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) - 1)) := by
  obtain ⟨m, w₀, hw₀⟩ := exists_int_mul_exp_eq_of_fourierEval_ne_zero hne
  let w₁ : WienerAlgebra := w₀ - single 0 (fourierEvalAlgHom 0 w₀)
  have hw₁_zero : fourierEvalAlgHom 0 w₁ = 0 := by simp [w₁]
  have hw₀_zero_exp : Complex.exp (fourierEvalAlgHom 0 w₀) = 1 := by
    have h := congrArg (fourierEvalAlgHom 0) hw₀
    simpa [h0, fourierEvalAlgHom_single, fourierEvalAlgHom_exp] using h.symm
  have hexp_w₁ : ∀ θ : ℝ, fourierEvalAlgHom θ a =
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ) + fourierEvalAlgHom θ w₁) := by
    intro θ
    have h := congrArg (fourierEvalAlgHom θ) hw₀
    simp only [map_mul, fourierEvalAlgHom_single, one_mul, fourierEvalAlgHom_exp] at h
    rw [h, show fourierEvalAlgHom θ w₁ = fourierEvalAlgHom θ w₀ - fourierEvalAlgHom 0 w₀ by
      simp [w₁], sub_eq_add_neg, ← add_assoc, Complex.exp_add, Complex.exp_add,
      Complex.exp_neg, hw₀_zero_exp, inv_one, mul_one]
  have ha_symm : ∀ θ : ℝ, star (fourierEvalAlgHom (-θ) a) = fourierEvalAlgHom θ a := fun θ ↦ by
    rw [← fourierEvalAlgHom_conjCoeff, conjCoeff_eq_self_iff.mpr hre]
  have hw₁_symm : ∀ θ : ℝ, star (fourierEvalAlgHom (-θ) w₁) = fourierEvalAlgHom θ w₁ := by
    let g₁ : ℝ → ℂ := fun θ ↦ Complex.I * (m : ℂ) * (θ : ℂ) + star (fourierEvalAlgHom (-θ) w₁)
    let g₂ : ℝ → ℂ := fun θ ↦ Complex.I * (m : ℂ) * (θ : ℂ) + fourierEvalAlgHom θ w₁
    have hg₁_cont : Continuous g₁ :=
      (continuous_const.mul Complex.continuous_ofReal).add
        (continuous_star.comp ((continuous_fourierEvalAlgHom_left w₁).comp continuous_neg))
    have hg₂_cont : Continuous g₂ :=
      (continuous_const.mul Complex.continuous_ofReal).add (continuous_fourierEvalAlgHom_left w₁)
    have hg_eq : g₁ = g₂ := by
      refine Complex.isCoveringMap_exp.eq_of_comp_eq hg₁_cont hg₂_cont ?_ 0
        (by simp [g₁, g₂, hw₁_zero])
      ext θ
      change Complex.exp (g₁ θ) = Complex.exp (g₂ θ)
      rw [← hexp_w₁ θ, ← ha_symm θ, hexp_w₁ (-θ), RCLike.star_def, ← Complex.exp_conj]
      congr 1; simp [g₁, Complex.conj_ofReal]
    intro θ; exact add_left_cancel (congr_fun hg_eq θ)
  let w : WienerAlgebra := (1 / 2 : ℂ) • (w₁ + conjCoeff w₁)
  have hw_eval : ∀ θ : ℝ, fourierEvalAlgHom θ w = fourierEvalAlgHom θ w₁ := fun θ ↦ by
    simp only [w, map_smul, map_add, fourierEvalAlgHom_conjCoeff, hw₁_symm θ, smul_eq_mul]; ring
  have hw_im : ∀ k : ℤ, (w.coeff k).im = 0 := by
    intro k
    have hc : w.coeff k = ((w₁.coeff k).re : ℂ) := by
      simp only [w, coeff_smul, coeff_add, coeff_conjCoeff]
      change (1 / 2 : ℂ) * (w₁.coeff k + conj (w₁.coeff k)) = ((w₁.coeff k).re : ℂ)
      rw [Complex.add_conj]; push_cast; ring
    rw [hc, Complex.ofReal_im]
  let b : ℤ → ℝ := fun k ↦ if k = 0 then 0 else (w.coeff k).re
  refine ⟨m, b, by simp [b], ?_, fun θ ↦ ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
      (summable_norm_coeff_wiener w)
    dsimp [b]; split_ifs
    · rw [abs_zero]; exact norm_nonneg _
    · exact Complex.abs_re_le_norm (w.coeff k)
  · have hterm : ∀ k : ℤ,
        (b k : ℂ) * (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) - 1) =
          w.coeff k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) - w.coeff k := by
      intro k
      by_cases hk : k = 0
      · subst hk; simp [b]
      · have hre_w : ((w.coeff k).re : ℂ) = w.coeff k := Complex.ext rfl (hw_im k).symm
        simp [b, hk, hre_w, mul_sub]
    rw [tsum_congr hterm, (summable_coeff_mul_exp θ w).tsum_sub (summable_coeff_wiener w),
      ← fourierEvalAlgHom_apply, ← fourierEvalAlgHom_zero_apply, hw_eval θ, hw_eval 0,
      hw₁_zero, sub_zero, ← hexp_w₁ θ]

end WindingAndLog

/-! ### Concrete unit and non-unit witnesses in `WienerAlgebra` -/

section Witnesses

/-- Positive witness: `a = (1/3) • single 0 1 + (2/3) • single 1 1` in `WienerAlgebra` has real
Fourier coefficients, satisfies `fourierEvalAlgHom 0 a = 1`, and is a unit in `WienerAlgebra`. -/
theorem witness_wiener_isUnit_one_third_two_thirds :
    let a : WienerAlgebra := (1 / 3 : ℂ) • single 0 1 + (2 / 3 : ℂ) • single 1 1
    (∀ k : ℤ, (a.coeff k).im = 0) ∧ fourierEvalAlgHom 0 a = 1 ∧ IsUnit a := by
  intro a
  refine ⟨fun k ↦ ?_, ?_, ?_⟩
  · simp only [a, coeff_add, coeff_smul]
    by_cases hk0 : k = 0
    · subst hk0; rw [coeff_single_self, coeff_single_of_ne 1 (by decide)]; norm_num
    · by_cases hk1 : k = 1
      · subst hk1; rw [coeff_single_of_ne 1 (by decide), coeff_single_self]; norm_num
      · rw [coeff_single_of_ne 1 hk0, coeff_single_of_ne 1 hk1]; simp
  · simp only [a, map_add, map_smul, fourierEvalAlgHom_single, smul_eq_mul]; norm_num
  · rw [isUnit_iff_fourierEval_ne_zero]
    intro θ hzero
    have heval : fourierEvalAlgHom θ a =
        (1 / 3 : ℂ) + (2 / 3 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
      simp [a]
    rw [heval] at hzero
    have heq : (2 / 3 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) = -(1 / 3 : ℂ) := by
      linear_combination hzero
    have hnorm := congrArg norm heq
    have hexp : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by simp
    rw [norm_mul, hexp, mul_one, norm_neg] at hnorm
    norm_num at hnorm

/-- Negative witness: `a = (1/2) • single 0 1 + (1/2) • single 1 1` vanishes at `θ = π` and is
therefore not a unit in `WienerAlgebra`. -/
theorem witness_wiener_not_isUnit_half_half :
    let a : WienerAlgebra := (1 / 2 : ℂ) • single 0 1 + (1 / 2 : ℂ) • single 1 1
    fourierEvalAlgHom Real.pi a = 0 ∧ ¬ IsUnit a := by
  intro a
  have hpi : fourierEvalAlgHom Real.pi a = 0 := by
    simp only [a, map_add, map_smul, fourierEvalAlgHom_single, smul_eq_mul, Int.cast_zero,
      Int.cast_one, mul_zero, zero_mul, Complex.exp_zero, mul_one, one_mul]
    rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]; ring
  exact ⟨hpi, fun hu ↦ (isUnit_iff_fourierEval_ne_zero a).mp hu Real.pi hpi⟩

end Witnesses

end DiscreteConvolution
