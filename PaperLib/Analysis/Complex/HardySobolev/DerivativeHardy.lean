/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySobolev.Basic
public import PaperLib.Analysis.Complex.WeightedHardy.DiskBridges

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Derivative-Hardy Weight Equivalence on $\mathcal{S}^2(\mathbb{D})$

This module defines the derivative-Hardy weight $w_m = (m + 1)(m + 2) / 2$ on $\mathbb{N}$,
proves that it is an admissible disc weight (`PaperLib.Complex.isDiscWeight_derivativeHardy`),
embeds the complex derivative of every function in `PaperLib.Complex.HardySobolevSpace`
($\mathcal{S}^2(\mathbb{D})$) into the Bergman space `Complex.DiskBergmanSpace 2`
($A^2(\mathbb{D})$), and constructs the canonical value- and coefficient-preserving continuous
linear equivalence
`PaperLib.Complex.HardySobolevSpace.derivativeHardyEquiv : HardySobolevSpace ≃L[ℂ]`
`WeightedHardySpace derivativeHardyWeight`.

Along this equivalence, the weighted Hardy norm and inner product decompose identically as
$$
  \|f\|_{H^2(w)}^2 = \|f\|_{H^2}^2 + \frac{3}{2}\,\|f'\|_{A^2}^2 + \frac{1}{2}\,\|f'\|_{H^2}^2
$$
and
$$
  \langle f, g \rangle_{H^2(w)}
  = \langle f, g \rangle_{H^2}
  + \frac{3}{2} \int_{\mathbb{D}} \overline{f'(z)}\,g'(z)\,\mathrm{d}A(z)
  + \frac{1}{2} \langle f', g' \rangle_{H^2}.
$$
The final section records explicit Taylor coefficient formulas for the reproducing and derivative
reproducing kernels of `WeightedHardySpace derivativeHardyWeight`.

## Main declarations

* `PaperLib.Complex.derivativeHardyWeight`, `PaperLib.Complex.derivativeHardyWeight_def`,
  `PaperLib.Complex.derivativeHardyWeight_apply`, `PaperLib.Complex.derivativeHardyWeight_pos`,
  `PaperLib.Complex.derivativeHardyWeight_inv_eq`,
  `PaperLib.Complex.isDiscWeight_derivativeHardy`,
  `PaperLib.Complex.instIsDiscWeightDerivativeHardy`:
  the derivative-Hardy weight $w_m = (m + 1)(m + 2)/2$ and its disc-weight admissibility.
* `PaperLib.Complex.HardySobolevSpace.derivBergman`,
  `PaperLib.Complex.HardySobolevSpace.derivBergman_def`,
  `PaperLib.Complex.HardySobolevSpace.derivBergmanCLM`,
  `PaperLib.Complex.HardySobolevSpace.derivBergmanCLM_apply`,
  `PaperLib.Complex.HardySobolevSpace.derivBergman_apply_of_mem`,
  `PaperLib.Complex.HardySobolevSpace.coeff_derivBergman`:
  continuous embedding $f \mapsto f'$ from $\mathcal{S}^2(\mathbb{D})$ into $A^2(\mathbb{D})$.
* `PaperLib.Complex.HardySobolevSpace.derivativeHardyEquiv`,
  `PaperLib.Complex.HardySobolevSpace.derivativeHardyEquiv_def`,
  `PaperLib.Complex.HardySobolevSpace.derivativeHardyEquiv_apply_of_mem`,
  `PaperLib.Complex.HardySobolevSpace.derivativeHardyEquiv_symm_apply_of_mem`,
  `PaperLib.Complex.HardySobolevSpace.coeff_derivativeHardyEquiv`,
  `PaperLib.Complex.HardySobolevSpace.coeff_derivativeHardyEquiv_symm`,
  `PaperLib.Complex.HardySobolevSpace.derivativeHardyEquiv_monomial`,
  `PaperLib.Complex.HardySobolevSpace.inner_derivativeHardyEquiv_eq_bergmanInner`,
  `PaperLib.Complex.HardySobolevSpace.inner_derivativeHardyEquiv`,
  `PaperLib.Complex.HardySobolevSpace.norm_sq_derivativeHardyEquiv`:
  continuous linear equivalence $\mathcal{S}^2(\mathbb{D}) \simeq H^2(w)$ and exact inner-product
  and norm decomposition.
* `PaperLib.Complex.WeightedHardySpace.reproducingKernel_derivativeHardy_coeff`,
  `PaperLib.Complex.WeightedHardySpace.derivReproducingKernel_derivativeHardy_coeff`:
  Taylor coefficients of the reproducing and derivative-reproducing kernels in $H^2(w)$.
-/

public section

noncomputable section

open _root_.Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace PaperLib.Complex

/-! ### Section 1: The Derivative-Hardy Weight -/

section Weight

/-- The derivative-Hardy weight sequence $w_m = (m + 1)(m + 2) / 2$ on $\mathbb{N}$. -/
@[expose]
def derivativeHardyWeight (m : ℕ) : ℝ := ((m : ℝ) + 1) * ((m : ℝ) + 2) / 2

/-- Function-level definitional identity for `PaperLib.Complex.derivativeHardyWeight`. -/
theorem derivativeHardyWeight_def :
    derivativeHardyWeight = fun m : ℕ ↦ ((m : ℝ) + 1) * ((m : ℝ) + 2) / 2 := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.Complex.derivativeHardyWeight`. -/
@[simp, grind =]
theorem derivativeHardyWeight_apply (m : ℕ) :
    derivativeHardyWeight m = ((m : ℝ) + 1) * ((m : ℝ) + 2) / 2 := by
  rfl

/-- Every term of `PaperLib.Complex.derivativeHardyWeight` is strictly positive. -/
theorem derivativeHardyWeight_pos (m : ℕ) : 0 < derivativeHardyWeight m := by
  rw [derivativeHardyWeight_apply]
  positivity

private lemma one_le_derivativeHardyWeight (m : ℕ) : 1 ≤ derivativeHardyWeight m := by
  rw [derivativeHardyWeight_apply]
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

private lemma derivativeHardyWeight_zero : derivativeHardyWeight 0 = 1 := by
  rw [derivativeHardyWeight_apply]
  norm_num

private lemma derivativeHardyWeight_succ (m : ℕ) :
    derivativeHardyWeight (m + 1) =
      1 + (3 / 2 : ℝ) * ((m : ℝ) + 1) + (1 / 2 : ℝ) * ((m : ℝ) + 1) ^ 2 := by
  rw [derivativeHardyWeight_apply]
  push_cast
  ring

private lemma derivativeHardyWeight_le_three_halves (m : ℕ) :
    derivativeHardyWeight m ≤ (3 / 2 : ℝ) * (1 + (m : ℝ) ^ 2) := by
  rw [derivativeHardyWeight_apply]
  cases m with
  | zero => norm_num
  | succ k =>
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

private lemma one_add_sq_le_two_mul_derivativeHardyWeight (m : ℕ) :
    1 + (m : ℝ) ^ 2 ≤ 2 * derivativeHardyWeight m := by
  rw [derivativeHardyWeight_apply]
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

/-- Admissibility of `PaperLib.Complex.derivativeHardyWeight` as a disc weight. -/
theorem isDiscWeight_derivativeHardy : IsDiscWeight derivativeHardyWeight := by
  rw [isDiscWeight_iff_eventually_pow_le]
  refine ⟨derivativeHardyWeight_pos, fun r hr ↦ ?_⟩
  exact Eventually.of_forall fun m ↦
    (pow_le_one₀ hr.1 hr.2.le).trans (one_le_derivativeHardyWeight m)

/-- Canonical `IsDiscWeight` instance for `PaperLib.Complex.derivativeHardyWeight`. -/
@[expose]
instance instIsDiscWeightDerivativeHardy : IsDiscWeight derivativeHardyWeight :=
  isDiscWeight_derivativeHardy

/-- Reciprocal formula for `PaperLib.Complex.derivativeHardyWeight`. -/
theorem derivativeHardyWeight_inv_eq (m : ℕ) :
    (derivativeHardyWeight m)⁻¹ = 2 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
  rw [derivativeHardyWeight_apply, inv_div]

end Weight

/-! ### Section 2: Derivative Bergman Embedding and Norm Equivalence on `HardySobolevSpace` -/

namespace HardySobolevSpace

section DerivBergman

private lemma bergmanWeight_le_one (m : ℕ) : ((m : ℝ) + 1)⁻¹ ≤ 1 * (1 : ℝ) := by
  rw [mul_one]
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])

private def derivBergmanMap : HardySobolevSpace →L[ℂ] DiskBergmanSpace 2 :=
  (_root_.Complex.WeightedHardySpace.diskBergmanTwoEquiv.symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap).comp
    ((_root_.Complex.WeightedHardySpace.inclusionCLM bergmanWeight_le_one).comp
      ((_root_.Complex.WeightedHardySpace.hardySpaceIso.symm.toContinuousLinearEquiv
          |>.toContinuousLinearMap).comp
        derivCLM))

/-- Embeds the derivative `f.derivHardy : TauCeti.HardySpace` of `f : HardySobolevSpace` into
the Bergman space `DiskBergmanSpace 2` ($A^2(\mathbb{D})$). -/
def derivBergman (f : HardySobolevSpace) : DiskBergmanSpace 2 :=
  derivBergmanMap f

/-- Bounded linear operator `f ↦ f.derivBergman` from `HardySobolevSpace` to
`DiskBergmanSpace 2`. -/
def derivBergmanCLM : HardySobolevSpace →L[ℂ] DiskBergmanSpace 2 :=
  derivBergmanMap

/-- Evaluation of `derivBergmanCLM` on `f : HardySobolevSpace`. -/
@[simp, grind =]
theorem derivBergmanCLM_apply (f : HardySobolevSpace) : derivBergmanCLM f = f.derivBergman := by
  rfl

/-- Function-level characterization of `f.derivBergman` on `ℂ`. -/
theorem derivBergman_def (f : HardySobolevSpace) :
    (f.derivBergman : ℂ → ℂ) = (ball (0 : ℂ) 1).indicator f.derivHardy.diskFunction := by
  funext z
  change (_root_.Complex.WeightedHardySpace.diskBergmanTwoEquiv.symm
    (_root_.Complex.WeightedHardySpace.inclusionCLM bergmanWeight_le_one
      (_root_.Complex.WeightedHardySpace.hardySpaceIso.symm f.derivHardy))) z = _
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [indicator_of_mem hz, _root_.Complex.WeightedHardySpace.diskBergmanTwoEquiv_symm_apply_fun,
      _root_.Complex.WeightedHardySpace.inclusionCLM_apply,
      _root_.Complex.WeightedHardySpace.hardySpaceIso_symm_apply_of_mem _ hz]
  · rw [indicator_of_notMem hz,
      _root_.Complex.WeightedHardySpace.diskBergmanTwoEquiv_symm_apply_fun,
      _root_.Complex.WeightedHardySpace.inclusionCLM_apply,
      _root_.Complex.WeightedHardySpace.eq_zero_of_notMem _ hz]

/-- On `Metric.ball (0 : ℂ) 1`, `f.derivBergman z` agrees with `f.derivHardy.diskFunction z`. -/
@[simp, grind =]
theorem derivBergman_apply_of_mem {f : HardySobolevSpace} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    f.derivBergman z = f.derivHardy.diskFunction z := by
  have h := congrFun (derivBergman_def f) z
  rwa [indicator_of_mem hz] at h

/-- Taylor coefficients of `f.derivBergman`: the `m`-th Taylor coefficient of `f'` at `0` equals
`(m + 1) * TauCeti.hardyBasis.repr f.toHardy (m + 1)`. -/
theorem coeff_derivBergman (f : HardySobolevSpace) (m : ℕ) :
    DiskBergmanSpace.taylorCoeffCLM 2 m f.derivBergman =
      ((m + 1 : ℕ) : ℂ) * TauCeti.hardyBasis.repr f.toHardy (m + 1) := by
  rw [← _root_.Complex.WeightedHardySpace.coeff_diskBergmanTwoEquiv]
  change (_root_.Complex.WeightedHardySpace.diskBergmanTwoEquiv
    (_root_.Complex.WeightedHardySpace.diskBergmanTwoEquiv.symm
      (_root_.Complex.WeightedHardySpace.inclusionCLM bergmanWeight_le_one
        (_root_.Complex.WeightedHardySpace.hardySpaceIso.symm f.derivHardy)))).coeff m = _
  rw [LinearIsometryEquiv.apply_symm_apply, _root_.Complex.WeightedHardySpace.coeff_inclusionCLM,
    _root_.Complex.WeightedHardySpace.coeff_hardySpaceIso_symm, ← TauCeti.hardyBasis_repr,
    PaperLib.HardySpace.hardyBasis_repr_deriv_eq f.deriv_eq' m]

end DerivBergman

section DerivativeHardyEquiv

private lemma summable_hardy_norm_sq (x : TauCeti.HardySpace) :
    Summable fun m : ℕ ↦ ‖TauCeti.hardyBasis.repr x m‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.memℓp (TauCeti.hardyBasis.repr x)).summable (by norm_num)

private lemma hardy_norm_sq_eq_tsum (x : TauCeti.HardySpace) :
    ‖x‖ ^ 2 = ∑' m : ℕ, ‖TauCeti.hardyBasis.repr x m‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (TauCeti.hardyBasis.repr x)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using h

private lemma summable_derivativeHardyWeight_coeff (f : HardySobolevSpace) :
    Summable fun m : ℕ ↦ ‖TauCeti.hardyBasis.repr f.toHardy m‖ ^ 2 * derivativeHardyWeight m := by
  have h0 : Summable fun m : ℕ ↦ ‖TauCeti.hardyBasis.repr f.toHardy (m + 1)‖ ^ 2 :=
    (summable_nat_add_iff 1).mpr (summable_hardy_norm_sq f.toHardy)
  have h1 : Summable fun m : ℕ ↦
      ((m : ℝ) + 1) ^ 2 * ‖TauCeti.hardyBasis.repr f.toHardy (m + 1)‖ ^ 2 := by
    refine (summable_hardy_norm_sq f.derivHardy).congr fun m ↦ ?_
    rw [PaperLib.HardySpace.hardyBasis_repr_deriv_eq f.deriv_eq' m, norm_mul,
      _root_.Complex.norm_natCast, mul_pow]
    push_cast
    rfl
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (sq_nonneg _)
    (derivativeHardyWeight_pos (m + 1)).le) (fun m ↦ ?_) ((h0.add h1).mul_left (3 / 2 : ℝ))
  have hle := derivativeHardyWeight_le_three_halves (m + 1)
  have hnn : 0 ≤ ‖TauCeti.hardyBasis.repr f.toHardy (m + 1)‖ ^ 2 := sq_nonneg _
  have hmul : ‖TauCeti.hardyBasis.repr f.toHardy (m + 1)‖ ^ 2 * derivativeHardyWeight (m + 1) ≤
      ‖TauCeti.hardyBasis.repr f.toHardy (m + 1)‖ ^ 2 *
        ((3 / 2 : ℝ) * (1 + ((m + 1 : ℕ) : ℝ) ^ 2)) :=
    mul_le_mul_of_nonneg_left hle hnn
  refine hmul.trans_eq ?_
  push_cast
  ring

private lemma forward_norm_sq_le (f : HardySobolevSpace) :
    ∑' m : ℕ, ‖TauCeti.hardyBasis.repr f.toHardy m‖ ^ 2 * derivativeHardyWeight m ≤
      (3 / 2 : ℝ) * ‖f‖ ^ 2 := by
  have hsum_f := summable_derivativeHardyWeight_coeff f
  have hsum0 := summable_hardy_norm_sq f.toHardy
  have hsum1 := summable_hardy_norm_sq f.derivHardy
  have hsplit : ∑' m : ℕ, ‖TauCeti.hardyBasis.repr f.toHardy m‖ ^ 2 * derivativeHardyWeight m =
      ‖TauCeti.hardyBasis.repr f.toHardy 0‖ ^ 2 * derivativeHardyWeight 0 +
        ∑' m : ℕ,
          ‖TauCeti.hardyBasis.repr f.toHardy (m + 1)‖ ^ 2 * derivativeHardyWeight (m + 1) :=
    hsum_f.tsum_eq_zero_add
  have hsplit0 : ∑' m : ℕ, ‖TauCeti.hardyBasis.repr f.toHardy m‖ ^ 2 =
      ‖TauCeti.hardyBasis.repr f.toHardy 0‖ ^ 2 +
        ∑' m : ℕ, ‖TauCeti.hardyBasis.repr f.toHardy (m + 1)‖ ^ 2 :=
    hsum0.tsum_eq_zero_add
  have htsum1 : ∑' m : ℕ, ‖TauCeti.hardyBasis.repr f.derivHardy m‖ ^ 2 =
      ∑' m : ℕ, ((m : ℝ) + 1) ^ 2 * ‖TauCeti.hardyBasis.repr f.toHardy (m + 1)‖ ^ 2 := by
    refine tsum_congr fun m ↦ ?_
    rw [PaperLib.HardySpace.hardyBasis_repr_deriv_eq f.deriv_eq' m, norm_mul,
      _root_.Complex.norm_natCast, mul_pow]
    push_cast
    rfl
  have hterm_le : ∀ m : ℕ,
      ‖TauCeti.hardyBasis.repr f.toHardy (m + 1)‖ ^ 2 * derivativeHardyWeight (m + 1) ≤
        (3 / 2 : ℝ) * (‖TauCeti.hardyBasis.repr f.toHardy (m + 1)‖ ^ 2 +
          ((m : ℝ) + 1) ^ 2 * ‖TauCeti.hardyBasis.repr f.toHardy (m + 1)‖ ^ 2) := by
    intro m
    have hle := derivativeHardyWeight_le_three_halves (m + 1)
    have hnn : 0 ≤ ‖TauCeti.hardyBasis.repr f.toHardy (m + 1)‖ ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hle hnn
    refine hmul.trans_eq ?_
    push_cast
    ring
  have hsum0_shift : Summable fun m : ℕ ↦ ‖TauCeti.hardyBasis.repr f.toHardy (m + 1)‖ ^ 2 :=
    (summable_nat_add_iff 1).mpr hsum0
  have hsum1_shift : Summable fun m : ℕ ↦
      ((m : ℝ) + 1) ^ 2 * ‖TauCeti.hardyBasis.repr f.toHardy (m + 1)‖ ^ 2 := by
    refine hsum1.congr fun m ↦ ?_
    rw [PaperLib.HardySpace.hardyBasis_repr_deriv_eq f.deriv_eq' m, norm_mul,
      _root_.Complex.norm_natCast, mul_pow]
    push_cast
    rfl
  have htail :
      ∑' m : ℕ, ‖TauCeti.hardyBasis.repr f.toHardy (m + 1)‖ ^ 2 * derivativeHardyWeight (m + 1) ≤
        (3 / 2 : ℝ) * ∑' m : ℕ, (‖TauCeti.hardyBasis.repr f.toHardy (m + 1)‖ ^ 2 +
          ((m : ℝ) + 1) ^ 2 * ‖TauCeti.hardyBasis.repr f.toHardy (m + 1)‖ ^ 2) := by
    rw [← tsum_mul_left]
    exact ((summable_nat_add_iff 1).mpr hsum_f).tsum_le_tsum hterm_le
      ((hsum0_shift.add hsum1_shift).mul_left _)
  rw [hsum0_shift.tsum_add hsum1_shift] at htail
  have h0_le : ‖TauCeti.hardyBasis.repr f.toHardy 0‖ ^ 2 * derivativeHardyWeight 0 ≤
      (3 / 2 : ℝ) * ‖TauCeti.hardyBasis.repr f.toHardy 0‖ ^ 2 := by
    rw [derivativeHardyWeight_zero, mul_one]
    nlinarith [sq_nonneg ‖TauCeti.hardyBasis.repr f.toHardy 0‖]
  rw [norm_sq_eq, hardy_norm_sq_eq_tsum f.toHardy, hardy_norm_sq_eq_tsum f.derivHardy, hsplit,
    hsplit0, htsum1]
  linarith

private def forwardCLM :
    HardySobolevSpace →L[ℂ] WeightedHardySpace derivativeHardyWeight :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        _root_.Complex.WeightedHardySpace.ofCoeff (fun m ↦ TauCeti.hardyBasis.repr f.toHardy m)
          (summable_derivativeHardyWeight_coeff f)
      map_add' := fun f g ↦ _root_.Complex.WeightedHardySpace.ext_coeff fun m ↦ by
        simp [toHardy_add, map_add]
      map_smul' := fun c f ↦ _root_.Complex.WeightedHardySpace.ext_coeff fun m ↦ by
        simp [toHardy_smul, map_smul] }
    (Real.sqrt (3 / 2 : ℝ)) fun f ↦ by
      change ‖_root_.Complex.WeightedHardySpace.ofCoeff
        (fun m ↦ TauCeti.hardyBasis.repr f.toHardy m)
        (summable_derivativeHardyWeight_coeff f)‖ ≤ Real.sqrt (3 / 2 : ℝ) * ‖f‖
      rw [_root_.Complex.WeightedHardySpace.norm_eq_sqrt_tsum, ← Real.sqrt_sq (norm_nonneg f),
        ← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      simpa only [_root_.Complex.WeightedHardySpace.coeff_ofCoeff] using forward_norm_sq_le f

private lemma const_one_le_derivativeHardyWeight (m : ℕ) :
    (1 : ℝ) ≤ 1 * derivativeHardyWeight m := by
  rw [one_mul]
  exact one_le_derivativeHardyWeight m

private lemma memℓp_deriv_coeff (g : WeightedHardySpace derivativeHardyWeight) :
    Memℓp (fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) * g.coeff (m + 1)) 2 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hsum : Summable fun m : ℕ ↦
      ‖g.coeff (m + 1)‖ ^ 2 * derivativeHardyWeight (m + 1) :=
    (summable_nat_add_iff 1).mpr g.summable_norm_sq_mul
  refine (hsum.mul_left 2).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun m ↦ ?_
  rw [norm_mul, _root_.Complex.norm_natCast, mul_pow]
  have hle : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * derivativeHardyWeight (m + 1) := by
    rw [derivativeHardyWeight_apply]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖g.coeff (m + 1)‖)
  linarith [hmul]

private def backwardHardy (g : WeightedHardySpace derivativeHardyWeight) : TauCeti.HardySpace :=
  _root_.Complex.WeightedHardySpace.hardySpaceIso
    (_root_.Complex.WeightedHardySpace.inclusionCLM const_one_le_derivativeHardyWeight g)

private def backwardDerivHardy (g : WeightedHardySpace derivativeHardyWeight) :
    TauCeti.HardySpace :=
  TauCeti.hardyBasis.repr.symm
    ⟨fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) * g.coeff (m + 1), memℓp_deriv_coeff g⟩

private lemma backward_deriv_eq (g : WeightedHardySpace derivativeHardyWeight)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (backwardHardy g).diskFunction z = (backwardDerivHardy g).diskFunction z := by
  have hev : (backwardHardy g).diskFunction =ᶠ[𝓝 z] (g : ℂ → ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    change (_root_.Complex.WeightedHardySpace.hardySpaceIso
      (_root_.Complex.WeightedHardySpace.inclusionCLM
        const_one_le_derivativeHardyWeight g)).diskFunction w = g w
    rw [_root_.Complex.WeightedHardySpace.diskFunction_hardySpaceIso_of_mem _ hw,
      _root_.Complex.WeightedHardySpace.inclusionCLM_apply]
  rw [hev.deriv_eq]
  have hg1 := _root_.Complex.WeightedHardySpace.hasSum_iteratedDeriv g 1 hz
  rw [iteratedDeriv_one] at hg1
  have hg1' : HasSum (fun n : ℕ ↦ (n : ℂ) * g.coeff n * z ^ (n - 1)) (deriv g z) := by
    refine hg1.congr_fun fun n ↦ ?_
    rw [Nat.descFactorial_one]
  have h0 : ((0 : ℕ) : ℂ) * g.coeff 0 * z ^ (0 - 1) = 0 := by simp
  have hg_shift : HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) * g.coeff (m + 1) * z ^ m)
      (deriv g z) := by
    rw [← hasSum_nat_add_iff' 1] at hg1'
    simpa [h0] using hg1'
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hd_sum : HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) * g.coeff (m + 1) * z ^ m)
      ((backwardDerivHardy g).diskFunction z) := by
    refine ((backwardDerivHardy g).hasSum_diskFunction hz_lt).congr_fun fun m ↦ ?_
    rw [← TauCeti.hardyBasis_repr]
    have hrepr : TauCeti.hardyBasis.repr (backwardDerivHardy g) m =
        ((m + 1 : ℕ) : ℂ) * g.coeff (m + 1) := by
      change TauCeti.hardyBasis.repr (TauCeti.hardyBasis.repr.symm
        ⟨fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * g.coeff (k + 1), memℓp_deriv_coeff g⟩) m = _
      rw [LinearIsometryEquiv.apply_symm_apply]
    rw [hrepr]
  exact hg_shift.unique hd_sum

private def backwardObj (g : WeightedHardySpace derivativeHardyWeight) : HardySobolevSpace where
  toHardy := backwardHardy g
  derivHardy := backwardDerivHardy g
  deriv_eq' _ hz := backward_deriv_eq g hz

private lemma backward_norm_sq_le (g : WeightedHardySpace derivativeHardyWeight) :
    ‖backwardObj g‖ ^ 2 ≤ 2 * ‖g‖ ^ 2 := by
  have hsum_g := g.summable_norm_sq_mul
  have h0_sum : Summable fun n : ℕ ↦ ‖g.coeff n‖ ^ 2 := by
    simpa only [_root_.Complex.WeightedHardySpace.coeff_inclusionCLM, mul_one] using
      (_root_.Complex.WeightedHardySpace.inclusionCLM
        const_one_le_derivativeHardyWeight g).summable_norm_sq_mul
  have h1_sum : Summable fun m : ℕ ↦ ‖((m + 1 : ℕ) : ℂ) * g.coeff (m + 1)‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp ⟨fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) * g.coeff (m + 1),
        memℓp_deriv_coeff g⟩).summable (by norm_num)
  have h0_norm : ‖backwardHardy g‖ ^ 2 = ∑' n : ℕ, ‖g.coeff n‖ ^ 2 := by
    change ‖_root_.Complex.WeightedHardySpace.hardySpaceIso
      (_root_.Complex.WeightedHardySpace.inclusionCLM
        const_one_le_derivativeHardyWeight g)‖ ^ 2 = _
    rw [LinearIsometryEquiv.norm_map, _root_.Complex.WeightedHardySpace.norm_sq_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [_root_.Complex.WeightedHardySpace.coeff_inclusionCLM, mul_one]
  have h1_norm : ‖backwardDerivHardy g‖ ^ 2 =
      ∑' m : ℕ, ‖((m + 1 : ℕ) : ℂ) * g.coeff (m + 1)‖ ^ 2 := by
    change ‖TauCeti.hardyBasis.repr.symm
      ⟨fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) * g.coeff (m + 1), memℓp_deriv_coeff g⟩‖ ^ 2 = _
    rw [LinearIsometryEquiv.norm_map]
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
      ⟨fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) * g.coeff (m + 1), memℓp_deriv_coeff g⟩
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
  rw [norm_sq_eq]
  change ‖backwardHardy g‖ ^ 2 + ‖backwardDerivHardy g‖ ^ 2 ≤ 2 * ‖g‖ ^ 2
  rw [h0_norm, h1_norm, _root_.Complex.WeightedHardySpace.norm_sq_eq_tsum,
    h0_sum.tsum_eq_zero_add, hsum_g.tsum_eq_zero_add]
  have hadd : (∑' m : ℕ, ‖g.coeff (m + 1)‖ ^ 2) +
      ∑' m : ℕ, ‖((m + 1 : ℕ) : ℂ) * g.coeff (m + 1)‖ ^ 2 =
      ∑' m : ℕ, (‖g.coeff (m + 1)‖ ^ 2 + ‖((m + 1 : ℕ) : ℂ) * g.coeff (m + 1)‖ ^ 2) :=
    (((summable_nat_add_iff 1).mpr h0_sum).tsum_add h1_sum).symm
  have htail_le :
      ∑' m : ℕ, (‖g.coeff (m + 1)‖ ^ 2 + ‖((m + 1 : ℕ) : ℂ) * g.coeff (m + 1)‖ ^ 2) ≤
        2 * ∑' m : ℕ, ‖g.coeff (m + 1)‖ ^ 2 * derivativeHardyWeight (m + 1) := by
    rw [← tsum_mul_left]
    refine (((summable_nat_add_iff 1).mpr h0_sum).add h1_sum).tsum_le_tsum (fun m ↦ ?_)
      (((summable_nat_add_iff 1).mpr hsum_g).mul_left 2)
    rw [norm_mul, _root_.Complex.norm_natCast, mul_pow]
    have hle := one_add_sq_le_two_mul_derivativeHardyWeight (m + 1)
    have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖g.coeff (m + 1)‖)
    have hpow : (((m + 1 : ℕ) : ℝ) ^ 2) * ‖g.coeff (m + 1)‖ ^ 2 =
        ‖g.coeff (m + 1)‖ ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 := by ring
    linarith [hmul, hpow]
  have h0_le : ‖g.coeff 0‖ ^ 2 ≤ 2 * (‖g.coeff 0‖ ^ 2 * derivativeHardyWeight 0) := by
    rw [derivativeHardyWeight_zero, mul_one]
    nlinarith [sq_nonneg ‖g.coeff 0‖]
  linarith

private def backwardCLM :
    WeightedHardySpace derivativeHardyWeight →L[ℂ] HardySobolevSpace :=
  LinearMap.mkContinuous
    { toFun := backwardObj
      map_add' := fun g₁ g₂ ↦ HardySobolevSpace.ext <| by
        change backwardHardy (g₁ + g₂) = backwardHardy g₁ + backwardHardy g₂
        simp only [backwardHardy, map_add]
      map_smul' := fun c g ↦ HardySobolevSpace.ext <| by
        change backwardHardy (c • g) = c • backwardHardy g
        simp only [backwardHardy, map_smul] }
    (Real.sqrt 2) fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Real.sqrt_sq (norm_nonneg (backwardObj g)), ← Real.sqrt_sq (norm_nonneg g),
        ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (backward_norm_sq_le g)

/-- The canonical continuous linear equivalence between `HardySobolevSpace`
($\mathcal{S}^2(\mathbb{D})$) and the weighted Hardy space
`WeightedHardySpace derivativeHardyWeight` ($H^2((m + 1)(m + 2) / 2)$). -/
def derivativeHardyEquiv :
    HardySobolevSpace ≃L[ℂ] WeightedHardySpace derivativeHardyWeight :=
  ContinuousLinearEquiv.equivOfInverse forwardCLM backwardCLM
    (fun f ↦ HardySobolevSpace.ext <| by
      apply TauCeti.hardyBasis.repr.injective
      ext m
      change TauCeti.hardyBasis.repr (backwardHardy (forwardCLM f)) m =
        TauCeti.hardyBasis.repr f.toHardy m
      rw [backwardHardy, _root_.Complex.WeightedHardySpace.hardyBasis_repr_hardySpaceIso,
        _root_.Complex.WeightedHardySpace.coeff_inclusionCLM]
      rfl)
    (fun g ↦ _root_.Complex.WeightedHardySpace.ext_coeff fun m ↦ by
      change TauCeti.hardyBasis.repr (backwardHardy g) m = g.coeff m
      rw [backwardHardy, _root_.Complex.WeightedHardySpace.hardyBasis_repr_hardySpaceIso,
        _root_.Complex.WeightedHardySpace.coeff_inclusionCLM])

/-- Function-level characterization of `derivativeHardyEquiv f` on `ℂ`. -/
theorem derivativeHardyEquiv_def (f : HardySobolevSpace) :
    (derivativeHardyEquiv f : ℂ → ℂ) = (ball (0 : ℂ) 1).indicator f.toHardy.diskFunction := by
  funext z
  change (forwardCLM f) z = _
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [indicator_of_mem hz]
    change (_root_.Complex.WeightedHardySpace.ofCoeff
      (fun m ↦ TauCeti.hardyBasis.repr f.toHardy m)
      (summable_derivativeHardyWeight_coeff f)) z = f.toHardy.diskFunction z
    rw [_root_.Complex.WeightedHardySpace.ofCoeff_apply_of_mem _ _ hz,
      TauCeti.HardySpace.diskFunction_def]
    exact tsum_congr fun m ↦ by rw [TauCeti.hardyBasis_repr]
  · rw [indicator_of_notMem hz, _root_.Complex.WeightedHardySpace.eq_zero_of_notMem _ hz]

/-- On `Metric.ball (0 : ℂ) 1`, `(derivativeHardyEquiv f) z = f.toHardy.diskFunction z`. -/
@[simp, grind =]
theorem derivativeHardyEquiv_apply_of_mem {f : HardySobolevSpace} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    derivativeHardyEquiv f z = f.toHardy.diskFunction z := by
  have h := congrFun (derivativeHardyEquiv_def f) z
  rwa [indicator_of_mem hz] at h

/-- On `Metric.ball (0 : ℂ) 1`, `(derivativeHardyEquiv.symm g).toHardy.diskFunction z = g z`. -/
@[simp, grind =]
theorem derivativeHardyEquiv_symm_apply_of_mem
    {g : WeightedHardySpace derivativeHardyWeight} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (derivativeHardyEquiv.symm g).toHardy.diskFunction z = g z := by
  rw [← derivativeHardyEquiv_apply_of_mem hz, ContinuousLinearEquiv.apply_symm_apply]

/-- `derivativeHardyEquiv` preserves Taylor/Fourier coefficients at `0`. -/
@[simp, grind =]
theorem coeff_derivativeHardyEquiv (f : HardySobolevSpace) (m : ℕ) :
    (derivativeHardyEquiv f).coeff m = TauCeti.hardyBasis.repr f.toHardy m := by
  rfl

/-- `derivativeHardyEquiv.symm` preserves Taylor/Fourier coefficients at `0`. -/
@[simp, grind =]
theorem coeff_derivativeHardyEquiv_symm
    (g : WeightedHardySpace derivativeHardyWeight) (m : ℕ) :
    TauCeti.hardyBasis.repr (derivativeHardyEquiv.symm g).toHardy m = g.coeff m := by
  rw [← coeff_derivativeHardyEquiv (derivativeHardyEquiv.symm g) m,
    ContinuousLinearEquiv.apply_symm_apply]

/-- `derivativeHardyEquiv` maps `HardySobolevSpace.monomial n` to
`_root_.Complex.WeightedHardySpace.monomial derivativeHardyWeight n`. -/
@[simp]
theorem derivativeHardyEquiv_monomial (n : ℕ) :
    derivativeHardyEquiv (monomial n) =
      _root_.Complex.WeightedHardySpace.monomial derivativeHardyWeight n := by
  apply _root_.Complex.WeightedHardySpace.ext_coeff
  intro m
  rw [coeff_derivativeHardyEquiv, toHardy_monomial, TauCeti.hardyBasis.repr_self,
    lp.single_apply, _root_.Complex.WeightedHardySpace.coeff_monomial]
  by_cases hmn : m = n
  · subst hmn
    simp
  · simp [hmn]

private lemma hardy_inner_eq_tsum (x y : TauCeti.HardySpace) :
    ⟪x, y⟫_ℂ =
      ∑' m : ℕ, starRingEnd ℂ (TauCeti.hardyBasis.repr x m) * TauCeti.hardyBasis.repr y m := by
  rw [← TauCeti.hardyBasis.repr.inner_map_map x y, lp.inner_eq_tsum]
  refine tsum_congr fun m ↦ ?_
  rw [RCLike.inner_apply, mul_comm]

private lemma summable_hardy_inner_term (x y : TauCeti.HardySpace) :
    Summable fun m : ℕ ↦
      starRingEnd ℂ (TauCeti.hardyBasis.repr x m) * TauCeti.hardyBasis.repr y m := by
  refine (lp.summable_inner (TauCeti.hardyBasis.repr x)
    (TauCeti.hardyBasis.repr y)).congr fun m ↦ ?_
  rw [RCLike.inner_apply, mul_comm]

/-- Inner product identity for `derivativeHardyEquiv` in terms of `TauCeti.HardySpace` and
`Complex.WeightedHardySpace.diskBergmanTwoEquiv`. -/
theorem inner_derivativeHardyEquiv_eq_bergmanInner (f g : HardySobolevSpace) :
    ⟪derivativeHardyEquiv f, derivativeHardyEquiv g⟫_ℂ =
      ⟪f.toHardy, g.toHardy⟫_ℂ +
        (3 / 2 : ℂ) *
          ⟪_root_.Complex.WeightedHardySpace.diskBergmanTwoEquiv f.derivBergman,
            _root_.Complex.WeightedHardySpace.diskBergmanTwoEquiv g.derivBergman⟫_ℂ +
        (1 / 2 : ℂ) * ⟪f.derivHardy, g.derivHardy⟫_ℂ := by
  let a : ℕ → ℂ := fun m ↦ TauCeti.hardyBasis.repr f.toHardy m
  let b : ℕ → ℂ := fun m ↦ TauCeti.hardyBasis.repr g.toHardy m
  have hsum_L :=
    _root_.Complex.WeightedHardySpace.summable_inner_term
      (derivativeHardyEquiv f) (derivativeHardyEquiv g)
  have hsum_0 := summable_hardy_inner_term f.toHardy g.toHardy
  have hsum_B := _root_.Complex.WeightedHardySpace.summable_inner_term
    (_root_.Complex.WeightedHardySpace.diskBergmanTwoEquiv f.derivBergman)
    (_root_.Complex.WeightedHardySpace.diskBergmanTwoEquiv g.derivBergman)
  have hsum_1 := summable_hardy_inner_term f.derivHardy g.derivHardy
  have hL :
      ⟪derivativeHardyEquiv f, derivativeHardyEquiv g⟫_ℂ =
        starRingEnd ℂ (a 0) * b 0 +
          ∑' m : ℕ, starRingEnd ℂ (a (m + 1)) * b (m + 1) *
            (derivativeHardyWeight (m + 1) : ℂ) := by
    rw [_root_.Complex.WeightedHardySpace.inner_def, hsum_L.tsum_eq_zero_add]
    simp only [coeff_derivativeHardyEquiv, derivativeHardyWeight_zero,
      _root_.Complex.ofReal_one, mul_one]
    rfl
  have h0 :
      ⟪f.toHardy, g.toHardy⟫_ℂ =
        starRingEnd ℂ (a 0) * b 0 + ∑' m : ℕ, starRingEnd ℂ (a (m + 1)) * b (m + 1) := by
    rw [hardy_inner_eq_tsum, hsum_0.tsum_eq_zero_add]
  have hB :
      ⟪_root_.Complex.WeightedHardySpace.diskBergmanTwoEquiv f.derivBergman,
          _root_.Complex.WeightedHardySpace.diskBergmanTwoEquiv g.derivBergman⟫_ℂ =
        ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * (starRingEnd ℂ (a (m + 1)) * b (m + 1)) := by
    rw [_root_.Complex.WeightedHardySpace.inner_def]
    refine tsum_congr fun m ↦ ?_
    rw [_root_.Complex.WeightedHardySpace.coeff_diskBergmanTwoEquiv,
      _root_.Complex.WeightedHardySpace.coeff_diskBergmanTwoEquiv,
      coeff_derivBergman, coeff_derivBergman, map_mul, map_natCast]
    have hne : ((m : ℂ) + 1) ≠ 0 := by
      rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; rfl]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    push_cast
    field_simp [hne]
    ring
  have h1 :
      ⟪f.derivHardy, g.derivHardy⟫_ℂ =
        ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ 2 * (starRingEnd ℂ (a (m + 1)) * b (m + 1)) := by
    rw [hardy_inner_eq_tsum]
    refine tsum_congr fun m ↦ ?_
    rw [PaperLib.HardySpace.hardyBasis_repr_deriv_eq f.deriv_eq' m,
      PaperLib.HardySpace.hardyBasis_repr_deriv_eq g.deriv_eq' m, map_mul, map_natCast]
    change (((m + 1 : ℕ) : ℂ) * starRingEnd ℂ (a (m + 1))) *
      (((m + 1 : ℕ) : ℂ) * b (m + 1)) = _
    ring
  have hsum_0_shift : Summable fun m : ℕ ↦ starRingEnd ℂ (a (m + 1)) * b (m + 1) := by
    refine ((summable_nat_add_iff 1).mpr hsum_0).congr fun m ↦ ?_
    rfl
  have hsum_B' :
      Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) * (starRingEnd ℂ (a (m + 1)) * b (m + 1)) := by
    refine hsum_B.congr fun m ↦ ?_
    rw [_root_.Complex.WeightedHardySpace.coeff_diskBergmanTwoEquiv,
      _root_.Complex.WeightedHardySpace.coeff_diskBergmanTwoEquiv,
      coeff_derivBergman, coeff_derivBergman, map_mul, map_natCast]
    have hne : ((m : ℂ) + 1) ≠ 0 := by
      rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; rfl]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    push_cast
    field_simp [hne]
    ring
  have hsum_1' :
      Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) ^ 2 * (starRingEnd ℂ (a (m + 1)) * b (m + 1)) := by
    refine hsum_1.congr fun m ↦ ?_
    rw [PaperLib.HardySpace.hardyBasis_repr_deriv_eq f.deriv_eq' m,
      PaperLib.HardySpace.hardyBasis_repr_deriv_eq g.deriv_eq' m, map_mul, map_natCast]
    change (((m + 1 : ℕ) : ℂ) * starRingEnd ℂ (a (m + 1))) *
      (((m + 1 : ℕ) : ℂ) * b (m + 1)) = _
    ring
  have hcomb :
      ∑' m : ℕ, starRingEnd ℂ (a (m + 1)) * b (m + 1) * (derivativeHardyWeight (m + 1) : ℂ) =
        (∑' m : ℕ, starRingEnd ℂ (a (m + 1)) * b (m + 1)) +
          (3 / 2 : ℂ) *
            (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * (starRingEnd ℂ (a (m + 1)) * b (m + 1))) +
          (1 / 2 : ℂ) *
            (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ 2 * (starRingEnd ℂ (a (m + 1)) * b (m + 1))) := by
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← hsum_0_shift.tsum_add (hsum_B'.mul_left (3 / 2 : ℂ)),
      ← ((hsum_0_shift.add (hsum_B'.mul_left (3 / 2 : ℂ))).tsum_add
        (hsum_1'.mul_left (1 / 2 : ℂ)))]
    refine tsum_congr fun m ↦ ?_
    rw [derivativeHardyWeight_succ]
    push_cast
    ring
  rw [hL, h0, hB, h1, hcomb]
  ring

/-- Inner product decomposition for `derivativeHardyEquiv` using the Bergman area integral
on `Metric.ball (0 : ℂ) 1`. -/
theorem inner_derivativeHardyEquiv (f g : HardySobolevSpace) :
    ⟪derivativeHardyEquiv f, derivativeHardyEquiv g⟫_ℂ =
      ⟪f.toHardy, g.toHardy⟫_ℂ +
        (3 / 2 : ℂ) * ∫ z, star (f.derivBergman z) * g.derivBergman z ∂diskAreaMeasure +
        (1 / 2 : ℂ) * ⟪f.derivHardy, g.derivHardy⟫_ℂ := by
  rw [_root_.Complex.WeightedHardySpace.integral_star_mul_eq_inner_diskBergmanTwoEquiv]
  exact inner_derivativeHardyEquiv_eq_bergmanInner f g

/-- Squared norm decomposition for `derivativeHardyEquiv`:
`‖derivativeHardyEquiv f‖ ^ 2 = ‖f.toHardy‖ ^ 2 + (3 / 2) * ‖f.derivBergman‖ ^ 2 +
(1 / 2) * ‖f.derivHardy‖ ^ 2`. -/
theorem norm_sq_derivativeHardyEquiv (f : HardySobolevSpace) :
    ‖derivativeHardyEquiv f‖ ^ 2 =
      ‖f.toHardy‖ ^ 2 + (3 / 2 : ℝ) * ‖f.derivBergman‖ ^ 2 + (1 / 2 : ℝ) * ‖f.derivHardy‖ ^ 2 := by
  have hin := congrArg _root_.Complex.re (inner_derivativeHardyEquiv_eq_bergmanInner f f)
  rw [_root_.Complex.add_re, _root_.Complex.add_re] at hin
  have hre_0 : (⟪f.toHardy, f.toHardy⟫_ℂ).re = ‖f.toHardy‖ ^ 2 := by
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
  have hre_L : (⟪derivativeHardyEquiv f, derivativeHardyEquiv f⟫_ℂ).re =
      ‖derivativeHardyEquiv f‖ ^ 2 := by
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
  have hre_three_halves :
      ((3 / 2 : ℂ) *
        ⟪_root_.Complex.WeightedHardySpace.diskBergmanTwoEquiv f.derivBergman,
          _root_.Complex.WeightedHardySpace.diskBergmanTwoEquiv f.derivBergman⟫_ℂ).re =
        (3 / 2 : ℝ) * ‖f.derivBergman‖ ^ 2 := by
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, _root_.Complex.re_ofReal_mul,
      ← RCLike.re_to_complex, inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map]
  have hre_one_half :
      ((1 / 2 : ℂ) * ⟪f.derivHardy, f.derivHardy⟫_ℂ).re = (1 / 2 : ℝ) * ‖f.derivHardy‖ ^ 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, _root_.Complex.re_ofReal_mul,
      ← RCLike.re_to_complex, inner_self_eq_norm_sq]
  simpa only [hre_L, hre_0, hre_three_halves, hre_one_half] using hin

end DerivativeHardyEquiv

end HardySobolevSpace

/-! ### Section 3: Reproducing Kernel Coefficients on `WeightedHardySpace derivativeHardyWeight` -/

namespace WeightedHardySpace

section ReproducingKernels

/-- Explicit `m`-th Taylor coefficient of the reproducing kernel of
`WeightedHardySpace derivativeHardyWeight` at `w ∈ Metric.ball (0 : ℂ) 1`. -/
theorem reproducingKernel_derivativeHardy_coeff {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (m : ℕ) :
    (_root_.Complex.WeightedHardySpace.reproducingKernel derivativeHardyWeight hw).coeff m =
      (2 / (((m : ℂ) + 1) * ((m : ℂ) + 2))) * (star w) ^ m := by
  rw [_root_.Complex.WeightedHardySpace.coeff_reproducingKernel, _root_.Complex.star_def]
  have hden : (derivativeHardyWeight m : ℂ) = (((m : ℂ) + 1) * ((m : ℂ) + 2)) / 2 := by
    rw [derivativeHardyWeight_apply]
    push_cast
    rfl
  rw [hden, div_div_eq_mul_div]
  ring

/-- Explicit `m`-th Taylor coefficient of the `n`-th derivative reproducing kernel of
`WeightedHardySpace derivativeHardyWeight` at `w ∈ Metric.ball (0 : ℂ) 1`. -/
theorem derivReproducingKernel_derivativeHardy_coeff (n : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (m : ℕ) :
    (_root_.Complex.WeightedHardySpace.derivReproducingKernel
        derivativeHardyWeight n hw).coeff m =
      if n ≤ m then
        (m.descFactorial n : ℂ) * (2 / (((m : ℂ) + 1) * ((m : ℂ) + 2))) * (star w) ^ (m - n)
      else 0 := by
  rw [_root_.Complex.WeightedHardySpace.coeff_derivReproducingKernel]
  split_ifs with hnm
  · have hden : (derivativeHardyWeight m : ℂ) = (((m : ℂ) + 1) * ((m : ℂ) + 2)) / 2 := by
      rw [derivativeHardyWeight_apply]
      push_cast
      rfl
    rw [_root_.Complex.ofReal_natCast, _root_.Complex.star_def, hden, div_div_eq_mul_div]
    ring
  · rfl

end ReproducingKernels

end WeightedHardySpace

end PaperLib.Complex
