module

public import PaperLib.Probability.HypoellipticDiffusion.GaussianKernel

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Gaussian Fourier Moment Identities, Generator Bridge, and Uniqueness

This module computes the characteristic function and first/second Stein Fourier moments of
`gaussDensity m C`, proves the exact generator-integral bridge relating `B.generatorAt t` on
Fourier modes to `B.charFunDriftCoeffRe` / `B.charFunDriftCoeffIm`, establishes Fourier uniqueness
for continuous integrable functions on `ι → ℝ`, and proves the Gaussian mixture convolution
identity.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Filter Set Finset Topology
open scoped NNReal ENNReal ContDiff Matrix BigOperators

namespace ProbabilityTheory

/-! ### Section 1: Characteristic Functions, Stein Moments, and Generator Bridge -/

section CharFunAndBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]


omit [DecidableEq ι] in
/-- Complex characteristic function of `gaussianRefMeasure ι T`. -/
theorem charFunDual_gaussianRefMeasure (T : ℝ≥0) (v : ι → ℝ) :
    charFunDual (gaussianRefMeasure ι T) (dualDotCLM v) =
      Complex.exp (-(1 / 2 : ℂ) * (T : ℂ) * ((dotProduct v v : ℝ) : ℂ)) := by
  classical
  rw [gaussianRefMeasure_def, charFunDual_pi]
  have hfac (i : ι) :
      charFunDual (gaussianReal 0 T) ((dualDotCLM v).comp (.single ℝ (fun _ : ι ↦ ℝ) i)) =
        Complex.exp (-(1 / 2 : ℂ) * (T : ℂ) * ((v i) ^ 2 : ℂ)) := by
    have hcomp : ((dualDotCLM v).comp (.single ℝ (fun _ : ι ↦ ℝ) i)) =
        (v i) • ContinuousLinearMap.id ℝ ℝ := by
      ext
      simp [dualDotCLM_apply, dotProduct, Pi.single_apply]
    rw [hcomp, ← charFun_map_eq_charFunDual_smul]
    have hmap : (gaussianReal 0 T).map (ContinuousLinearMap.id ℝ ℝ) = gaussianReal 0 T := by
      simp
    rw [hmap, charFun_gaussianReal]
    congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    ring
  simp_rw [hfac, ← Complex.exp_sum]
  congr 1
  simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

omit [DecidableEq ι] in
theorem integral_cos_dotProduct_gaussianRefMeasure (T : ℝ≥0) (v : ι → ℝ) :
    ∫ z, Real.cos (dotProduct v z) ∂(gaussianRefMeasure ι T) =
      Real.exp (-(1 / 2 : ℝ) * (T : ℝ) * dotProduct v v) := by
  have hcf := charFunDual_gaussianRefMeasure T v
  have hint : Integrable (fun z : ι → ℝ ↦ Complex.exp (((dotProduct v z : ℝ) : ℂ) * Complex.I))
      (gaussianRefMeasure ι T) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · have hc : Continuous (fun z : ι → ℝ ↦
          Complex.exp (((dotProduct v z : ℝ) : ℂ) * Complex.I)) := by
        simp only [dotProduct]; fun_prop
      exact hc.aestronglyMeasurable
    · rw [Complex.norm_exp_ofReal_mul_I]
  have hre := congrArg Complex.re hcf
  rw [charFunDual_apply] at hre
  simp_rw [dualDotCLM_apply] at hre
  have hcomm := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at hcomm
  rw [← hcomm] at hre
  have hlhs : (fun z : ι → ℝ ↦ (Complex.exp (((dotProduct v z : ℝ) : ℂ) * Complex.I)).re) =
      fun z ↦ Real.cos (dotProduct v z) := funext fun z ↦ Complex.exp_ofReal_mul_I_re _
  have hrhs : (Complex.exp (-(1 / 2 : ℂ) * (T : ℂ) * ((dotProduct v v : ℝ) : ℂ))).re =
      Real.exp (-(1 / 2 : ℝ) * (T : ℝ) * dotProduct v v) := by
    have harg : (-(1 / 2 : ℂ) * (T : ℂ) * ((dotProduct v v : ℝ) : ℂ)) =
        ((-(1 / 2 : ℝ) * (T : ℝ) * dotProduct v v : ℝ) : ℂ) := by push_cast; ring
    rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]
  simpa only [hlhs, hrhs] using hre

omit [DecidableEq ι] in
theorem integral_sin_dotProduct_gaussianRefMeasure (T : ℝ≥0) (v : ι → ℝ) :
    ∫ z, Real.sin (dotProduct v z) ∂(gaussianRefMeasure ι T) = 0 := by
  have hcf := charFunDual_gaussianRefMeasure T v
  have hint : Integrable (fun z : ι → ℝ ↦ Complex.exp (((dotProduct v z : ℝ) : ℂ) * Complex.I))
      (gaussianRefMeasure ι T) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · have hc : Continuous (fun z : ι → ℝ ↦
          Complex.exp (((dotProduct v z : ℝ) : ℂ) * Complex.I)) := by
        simp only [dotProduct]; fun_prop
      exact hc.aestronglyMeasurable
    · rw [Complex.norm_exp_ofReal_mul_I]
  have him := congrArg Complex.im hcf
  rw [charFunDual_apply] at him
  simp_rw [dualDotCLM_apply] at him
  have hcomm := Complex.imCLM.integral_comp_comm hint
  simp only [Complex.imCLM_apply] at hcomm
  rw [← hcomm] at him
  have hlhs : (fun z : ι → ℝ ↦ (Complex.exp (((dotProduct v z : ℝ) : ℂ) * Complex.I)).im) =
      fun z ↦ Real.sin (dotProduct v z) := funext fun z ↦ Complex.exp_ofReal_mul_I_im _
  have hrhs : (Complex.exp (-(1 / 2 : ℂ) * (T : ℂ) * ((dotProduct v v : ℝ) : ℂ))).im = 0 := by
    have harg : (-(1 / 2 : ℂ) * (T : ℂ) * ((dotProduct v v : ℝ) : ℂ)) =
        ((-(1 / 2 : ℝ) * (T : ℝ) * dotProduct v v : ℝ) : ℂ) := by push_cast; ring
    rw [harg, ← Complex.ofReal_exp, Complex.ofReal_im]
  simpa only [hlhs, hrhs] using him

private lemma dotProduct_posDefFactor_transpose_mulVec {C : Matrix ι ι ℝ} (hC : C.PosDef)
    (w ξ : ι → ℝ) :
    dotProduct ((posDefFactor hC)ᵀ.mulVec w) ((posDefFactor hC)ᵀ.mulVec ξ) =
      dotProduct w (C.mulVec ξ) := by
  calc dotProduct ((posDefFactor hC)ᵀ.mulVec w) ((posDefFactor hC)ᵀ.mulVec ξ)
      = dotProduct w ((posDefFactor hC * (posDefFactor hC)ᵀ).mulVec ξ) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.transpose_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
    _ = dotProduct w (C.mulVec ξ) := by rw [posDefFactor_mul_transpose hC]

/-- Real part of the characteristic function of `gaussDensity m C`. -/
theorem integral_cos_dotProduct_mul_gaussDensity {m : ι → ℝ} {C : Matrix ι ι ℝ} (hC : C.PosDef)
    (ξ : ι → ℝ) :
    ∫ y, Real.cos (dotProduct ξ y) * gaussDensity m C y = charFunRe ξ m C := by
  rw [integral_mul_gaussDensity_eq hC]
  set A := posDefFactor hC
  set v : ι → ℝ := Aᵀ.mulVec ξ
  have hdot (z : ι → ℝ) : dotProduct ξ (m + A.mulVec z) = dotProduct ξ m + dotProduct v z := by
    rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hv_sq : dotProduct v v = dotProduct ξ (C.mulVec ξ) :=
    dotProduct_posDefFactor_transpose_mulVec hC ξ ξ
  have hrew : (fun z ↦ Real.cos (dotProduct ξ (m + A.mulVec z))) =
      fun z ↦ Real.cos (dotProduct ξ m) * Real.cos (dotProduct v z) -
        Real.sin (dotProduct ξ m) * Real.sin (dotProduct v z) := funext fun z ↦ by
    rw [hdot z, Real.cos_add]
  have hi_cos : Integrable (fun z ↦ Real.cos (dotProduct ξ m) * Real.cos (dotProduct v z))
      (gaussianRefMeasure ι 1) :=
    ((integrable_const (1 : ℝ)).mono'
      (by
        have hc : Continuous (fun z ↦ Real.cos (dotProduct v z)) := by
          simp only [dotProduct]; fun_prop
        exact hc.aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).const_mul _
  have hi_sin : Integrable (fun z ↦ Real.sin (dotProduct ξ m) * Real.sin (dotProduct v z))
      (gaussianRefMeasure ι 1) :=
    ((integrable_const (1 : ℝ)).mono'
      (by
        have hc : Continuous (fun z ↦ Real.sin (dotProduct v z)) := by
          simp only [dotProduct]; fun_prop
        exact hc.aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)).const_mul _
  rw [hrew, integral_sub hi_cos hi_sin, integral_const_mul, integral_const_mul,
    integral_cos_dotProduct_gaussianRefMeasure, integral_sin_dotProduct_gaussianRefMeasure]
  simp only [NNReal.coe_one, mul_one, mul_zero, sub_zero, charFunRe_apply, hv_sq]
  ring

/-- Imaginary part of the characteristic function of `gaussDensity m C`. -/
theorem integral_sin_dotProduct_mul_gaussDensity {m : ι → ℝ} {C : Matrix ι ι ℝ} (hC : C.PosDef)
    (ξ : ι → ℝ) :
    ∫ y, Real.sin (dotProduct ξ y) * gaussDensity m C y = charFunIm ξ m C := by
  rw [integral_mul_gaussDensity_eq hC]
  set A := posDefFactor hC
  set v : ι → ℝ := Aᵀ.mulVec ξ
  have hdot (z : ι → ℝ) : dotProduct ξ (m + A.mulVec z) = dotProduct ξ m + dotProduct v z := by
    rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hv_sq : dotProduct v v = dotProduct ξ (C.mulVec ξ) :=
    dotProduct_posDefFactor_transpose_mulVec hC ξ ξ
  have hrew : (fun z ↦ Real.sin (dotProduct ξ (m + A.mulVec z))) =
      fun z ↦ Real.sin (dotProduct ξ m) * Real.cos (dotProduct v z) +
        Real.cos (dotProduct ξ m) * Real.sin (dotProduct v z) := funext fun z ↦ by
    rw [hdot z, Real.sin_add]
  have hi_cos : Integrable (fun z ↦ Real.sin (dotProduct ξ m) * Real.cos (dotProduct v z))
      (gaussianRefMeasure ι 1) :=
    ((integrable_const (1 : ℝ)).mono'
      (by
        have hc : Continuous (fun z ↦ Real.cos (dotProduct v z)) := by
          simp only [dotProduct]; fun_prop
        exact hc.aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).const_mul _
  have hi_sin : Integrable (fun z ↦ Real.cos (dotProduct ξ m) * Real.sin (dotProduct v z))
      (gaussianRefMeasure ι 1) :=
    ((integrable_const (1 : ℝ)).mono'
      (by
        have hc : Continuous (fun z ↦ Real.sin (dotProduct v z)) := by
          simp only [dotProduct]; fun_prop
        exact hc.aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)).const_mul _
  rw [hrew, integral_add hi_cos hi_sin, integral_const_mul, integral_const_mul,
    integral_cos_dotProduct_gaussianRefMeasure, integral_sin_dotProduct_gaussianRefMeasure]
  simp only [NNReal.coe_one, mul_one, mul_zero, add_zero, charFunIm_apply, hv_sq]
  ring

omit [DecidableEq ι] in
private lemma hasPolynomialGrowth_cos_dotProduct (v : ι → ℝ) :
    HasPolynomialGrowth (fun z : ι → ℝ ↦ Real.cos (dotProduct v z)) :=
  (hasPolynomialGrowth_const 1).of_le fun _ ↦ Real.abs_cos_le_one _

omit [DecidableEq ι] in
private lemma hasPolynomialGrowth_sin_dotProduct (v : ι → ℝ) :
    HasPolynomialGrowth (fun z : ι → ℝ ↦ Real.sin (dotProduct v z)) :=
  (hasPolynomialGrowth_const 1).of_le fun _ ↦ Real.abs_sin_le_one _

omit [DecidableEq ι] in
private lemma hasPolynomialGrowth_dotProduct (u : ι → ℝ) :
    HasPolynomialGrowth (fun z : ι → ℝ ↦ dotProduct u z) := by
  have hfun : (fun z : ι → ℝ ↦ dotProduct u z) = fun z ↦ ∑ i : ι, u i * z i := rfl
  rw [hfun]
  exact HasPolynomialGrowth.finsetSum Finset.univ fun i _ ↦
    (isAdmissibleObservable_eval i).hasPolynomialGrowth.const_mul (u i)

private lemma coordPartial_cos_dot (v : ι → ℝ) (i : ι) (z : ι → ℝ) :
    coordPartial i (fun w ↦ Real.cos (dotProduct v w)) z =
      -Real.sin (dotProduct v z) * v i := by
  rw [coordPartial_eq_deriv_update]
  have hdot : (fun r : ℝ ↦ dotProduct v (Function.update z i r)) =
      fun r ↦ v i * r + (dotProduct v z - v i * z i) := funext fun r ↦ by
    simp only [dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, v j * Function.update z i r j =
        ∑ j ∈ Finset.univ.erase i, v j * z j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [Function.update_self, hrest]; ring
  have hfun : (fun r : ℝ ↦ Real.cos (dotProduct v (Function.update z i r))) =
      fun r ↦ Real.cos (v i * r + (dotProduct v z - v i * z i)) := funext fun r ↦ by
    rw [congrFun hdot r]
  rw [hfun]
  have hd : HasDerivAt (fun r : ℝ ↦ Real.cos (v i * r + (dotProduct v z - v i * z i)))
      (-Real.sin (v i * z i + (dotProduct v z - v i * z i)) * (v i * 1)) (z i) := by
    have hlin : HasDerivAt (fun r : ℝ ↦ v i * r + (dotProduct v z - v i * z i)) (v i * 1) (z i) :=
      ((hasDerivAt_id (z i)).const_mul (v i)).add_const _
    exact (Real.hasDerivAt_cos _).comp (z i) hlin
  rw [hd.deriv]; ring_nf

private lemma coordPartial_sin_dot (v : ι → ℝ) (i : ι) (z : ι → ℝ) :
    coordPartial i (fun w ↦ Real.sin (dotProduct v w)) z =
      Real.cos (dotProduct v z) * v i := by
  rw [coordPartial_eq_deriv_update]
  have hdot : (fun r : ℝ ↦ dotProduct v (Function.update z i r)) =
      fun r ↦ v i * r + (dotProduct v z - v i * z i) := funext fun r ↦ by
    simp only [dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, v j * Function.update z i r j =
        ∑ j ∈ Finset.univ.erase i, v j * z j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [Function.update_self, hrest]; ring
  have hfun : (fun r : ℝ ↦ Real.sin (dotProduct v (Function.update z i r))) =
      fun r ↦ Real.sin (v i * r + (dotProduct v z - v i * z i)) := funext fun r ↦ by
    rw [congrFun hdot r]
  rw [hfun]
  have hd : HasDerivAt (fun r : ℝ ↦ Real.sin (v i * r + (dotProduct v z - v i * z i)))
      (Real.cos (v i * z i + (dotProduct v z - v i * z i)) * (v i * 1)) (z i) := by
    have hlin : HasDerivAt (fun r : ℝ ↦ v i * r + (dotProduct v z - v i * z i)) (v i * 1) (z i) :=
      ((hasDerivAt_id (z i)).const_mul (v i)).add_const _
    exact (Real.hasDerivAt_sin _).comp (z i) hlin
  rw [hd.deriv]; ring_nf

omit [DecidableEq ι] in
private lemma integral_dotProduct_mul_cos_ref1 (u v : ι → ℝ) :
    ∫ z, dotProduct u z * Real.cos (dotProduct v z) ∂(gaussianRefMeasure ι 1) = 0 := by
  classical
  have hrew : (fun z : ι → ℝ ↦ dotProduct u z * Real.cos (dotProduct v z)) =
      fun z ↦ ∑ i : ι, u i * (z i * Real.cos (dotProduct v z)) := funext fun z ↦ by
    simp only [dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrew, integral_finsetSum Finset.univ fun i _ ↦
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
      (by simp only [dotProduct]; fun_prop)
      (((isAdmissibleObservable_eval i).hasPolynomialGrowth.mul
        (hasPolynomialGrowth_cos_dotProduct v)).const_mul (u i))]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul]
  have hcp_fun : coordPartial i (fun z : ι → ℝ ↦ Real.cos (dotProduct v z)) =
      fun z ↦ -Real.sin (dotProduct v z) * v i := funext (coordPartial_cos_dot v i)
  have hstein := integral_eval_mul_eq_mul_integral_coordPartial_gaussianRefMeasure i 1
    (F := fun z : ι → ℝ ↦ Real.cos (dotProduct v z))
    (fun z ↦ (Real.differentiable_cos.comp
      ((dualDotCLM v).differentiable.comp (differentiable_update_coord z i))))
    (integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
      (by rw [hcp_fun]; simp only [dotProduct]; fun_prop)
      (by rw [hcp_fun]
          exact (hasPolynomialGrowth_sin_dotProduct v).neg.mul (hasPolynomialGrowth_const _)))
    (integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
      (by simp only [dotProduct]; fun_prop)
      ((isAdmissibleObservable_eval i).hasPolynomialGrowth.mul
        (hasPolynomialGrowth_cos_dotProduct v)))
  rw [hstein, hcp_fun]
  have h1 : (fun z : ι → ℝ ↦ -Real.sin (dotProduct v z) * v i) =
      fun z ↦ (-v i) * Real.sin (dotProduct v z) := funext fun z ↦ by ring
  rw [h1, integral_const_mul, integral_sin_dotProduct_gaussianRefMeasure]; simp

omit [DecidableEq ι] in
private lemma integral_dotProduct_mul_sin_ref1 (u v : ι → ℝ) :
    ∫ z, dotProduct u z * Real.sin (dotProduct v z) ∂(gaussianRefMeasure ι 1) =
      dotProduct u v * Real.exp (-(1 / 2 : ℝ) * dotProduct v v) := by
  classical
  have hrew : (fun z : ι → ℝ ↦ dotProduct u z * Real.sin (dotProduct v z)) =
      fun z ↦ ∑ i : ι, u i * (z i * Real.sin (dotProduct v z)) := funext fun z ↦ by
    simp only [dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrew, integral_finsetSum Finset.univ fun i _ ↦
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
      (by simp only [dotProduct]; fun_prop)
      (((isAdmissibleObservable_eval i).hasPolynomialGrowth.mul
        (hasPolynomialGrowth_sin_dotProduct v)).const_mul (u i))]
  have hterm (i : ι) :
      ∫ z, u i * (z i * Real.sin (dotProduct v z)) ∂(gaussianRefMeasure ι 1) =
        (u i * v i) * Real.exp (-(1 / 2 : ℝ) * dotProduct v v) := by
    rw [integral_const_mul]
    have hcp_fun : coordPartial i (fun z : ι → ℝ ↦ Real.sin (dotProduct v z)) =
        fun z ↦ Real.cos (dotProduct v z) * v i := funext (coordPartial_sin_dot v i)
    have hstein := integral_eval_mul_eq_mul_integral_coordPartial_gaussianRefMeasure i 1
      (F := fun z : ι → ℝ ↦ Real.sin (dotProduct v z))
      (fun z ↦ (Real.differentiable_sin.comp
        ((dualDotCLM v).differentiable.comp (differentiable_update_coord z i))))
      (integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
        (by rw [hcp_fun]; simp only [dotProduct]; fun_prop)
        (by rw [hcp_fun]
            exact (hasPolynomialGrowth_cos_dotProduct v).mul (hasPolynomialGrowth_const _)))
      (integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
        (by simp only [dotProduct]; fun_prop)
        ((isAdmissibleObservable_eval i).hasPolynomialGrowth.mul
          (hasPolynomialGrowth_sin_dotProduct v)))
    rw [hstein, hcp_fun]
    have h1 : (fun z : ι → ℝ ↦ Real.cos (dotProduct v z) * v i) =
        fun z ↦ v i * Real.cos (dotProduct v z) := funext fun z ↦ by ring
    rw [h1, integral_const_mul, integral_cos_dotProduct_gaussianRefMeasure]
    simp only [NNReal.coe_one, mul_one]; ring
  simp_rw [hterm, ← Finset.sum_mul]; rfl

omit [DecidableEq ι] in
private lemma integral_dotProduct_sq_mul_cos_ref1 (u v : ι → ℝ) :
    ∫ z, (dotProduct u z) ^ 2 * Real.cos (dotProduct v z) ∂(gaussianRefMeasure ι 1) =
      (dotProduct u u - (dotProduct u v) ^ 2) * Real.exp (-(1 / 2 : ℝ) * dotProduct v v) := by
  classical
  have hrew : (fun z : ι → ℝ ↦ (dotProduct u z) ^ 2 * Real.cos (dotProduct v z)) =
      fun z ↦ ∑ i : ι, u i * (z i * (dotProduct u z * Real.cos (dotProduct v z))) :=
    funext fun z ↦ by
      rw [sq, dotProduct, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrew, integral_finsetSum Finset.univ fun i _ ↦
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
      (by simp only [dotProduct]; fun_prop)
      ((((isAdmissibleObservable_eval i).hasPolynomialGrowth.mul
        ((hasPolynomialGrowth_dotProduct u).mul
          (hasPolynomialGrowth_cos_dotProduct v)))).const_mul (u i))]
  have hcp (i : ι) (z : ι → ℝ) :
      coordPartial i (fun w ↦ dotProduct u w * Real.cos (dotProduct v w)) z =
        u i * Real.cos (dotProduct v z) -
          v i * (dotProduct u z * Real.sin (dotProduct v z)) := by
    rw [coordPartial_eq_deriv_update]
    have hlin (w : ι → ℝ) : HasDerivAt (fun r : ℝ ↦ dotProduct w (Function.update z i r))
        (w i) (z i) := by
      have h1 : (fun r : ℝ ↦ dotProduct w (Function.update z i r)) =
          fun r ↦ w i * r + (dotProduct w z - w i * z i) := funext fun r ↦ by
        simp only [dotProduct]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hrest : ∑ j ∈ Finset.univ.erase i, w j * Function.update z i r j =
            ∑ j ∈ Finset.univ.erase i, w j * z j :=
          Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [Function.update_self, hrest]; ring
      rw [h1]
      simpa using ((hasDerivAt_id (z i)).const_mul (w i)).add_const (dotProduct w z - w i * z i)
    have hcos : HasDerivAt (fun r : ℝ ↦ Real.cos (dotProduct v (Function.update z i r)))
        (-Real.sin (dotProduct v z) * v i) (z i) := by
      have h := (Real.hasDerivAt_cos (dotProduct v (Function.update z i (z i)))).comp (z i) (hlin v)
      rw [Function.update_eq_self] at h
      exact h
    have hmul := (hlin u).fun_mul hcos
    simp only [Function.update_eq_self] at hmul
    rw [hmul.deriv]; ring
  have hterm (i : ι) :
      ∫ z, u i * (z i * (dotProduct u z * Real.cos (dotProduct v z))) ∂(gaussianRefMeasure ι 1) =
        (u i * u i - u i * v i * dotProduct u v) * Real.exp (-(1 / 2 : ℝ) * dotProduct v v) := by
    rw [integral_const_mul]
    have hcp_fun : coordPartial i (fun w ↦ dotProduct u w * Real.cos (dotProduct v w)) =
        fun z ↦ u i * Real.cos (dotProduct v z) -
          v i * (dotProduct u z * Real.sin (dotProduct v z)) := funext (hcp i)
    have hstein := integral_eval_mul_eq_mul_integral_coordPartial_gaussianRefMeasure i 1
      (F := fun z : ι → ℝ ↦ dotProduct u z * Real.cos (dotProduct v z))
      (fun z ↦ (((dualDotCLM u).differentiable.comp (differentiable_update_coord z i)).mul
        (Real.differentiable_cos.comp
          ((dualDotCLM v).differentiable.comp (differentiable_update_coord z i)))))
      (integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
        (by rw [hcp_fun]; simp only [dotProduct]; fun_prop)
        (by rw [hcp_fun]
            exact ((hasPolynomialGrowth_cos_dotProduct v).const_mul (u i)).sub
              (((hasPolynomialGrowth_dotProduct u).mul
                (hasPolynomialGrowth_sin_dotProduct v)).const_mul (v i))))
      (integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
        (by simp only [dotProduct]; fun_prop)
        ((isAdmissibleObservable_eval i).hasPolynomialGrowth.mul
          ((hasPolynomialGrowth_dotProduct u).mul (hasPolynomialGrowth_cos_dotProduct v))))
    rw [hstein, hcp_fun]
    rw [integral_sub
      (integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
        (by simp only [dotProduct]; fun_prop)
        ((hasPolynomialGrowth_cos_dotProduct v).const_mul (u i)))
      (integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
        (by simp only [dotProduct]; fun_prop)
        (((hasPolynomialGrowth_dotProduct u).mul
          (hasPolynomialGrowth_sin_dotProduct v)).const_mul (v i))),
      integral_const_mul, integral_const_mul,
      integral_cos_dotProduct_gaussianRefMeasure, integral_dotProduct_mul_sin_ref1]
    simp only [NNReal.coe_one, mul_one]; ring
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]
  congr 1; simp only [dotProduct]; ring

omit [DecidableEq ι] in
private lemma integral_dotProduct_sq_mul_sin_ref1 (u v : ι → ℝ) :
    ∫ z, (dotProduct u z) ^ 2 * Real.sin (dotProduct v z) ∂(gaussianRefMeasure ι 1) = 0 := by
  classical
  have hrew : (fun z : ι → ℝ ↦ (dotProduct u z) ^ 2 * Real.sin (dotProduct v z)) =
      fun z ↦ ∑ i : ι, u i * (z i * (dotProduct u z * Real.sin (dotProduct v z))) :=
    funext fun z ↦ by
      rw [sq, dotProduct, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrew, integral_finsetSum Finset.univ fun i _ ↦
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
      (by simp only [dotProduct]; fun_prop)
      ((((isAdmissibleObservable_eval i).hasPolynomialGrowth.mul
        ((hasPolynomialGrowth_dotProduct u).mul
          (hasPolynomialGrowth_sin_dotProduct v)))).const_mul (u i))]
  have hcp (i : ι) (z : ι → ℝ) :
      coordPartial i (fun w ↦ dotProduct u w * Real.sin (dotProduct v w)) z =
        u i * Real.sin (dotProduct v z) +
          v i * (dotProduct u z * Real.cos (dotProduct v z)) := by
    rw [coordPartial_eq_deriv_update]
    have hlin (w : ι → ℝ) : HasDerivAt (fun r : ℝ ↦ dotProduct w (Function.update z i r))
        (w i) (z i) := by
      have h1 : (fun r : ℝ ↦ dotProduct w (Function.update z i r)) =
          fun r ↦ w i * r + (dotProduct w z - w i * z i) := funext fun r ↦ by
        simp only [dotProduct]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hrest : ∑ j ∈ Finset.univ.erase i, w j * Function.update z i r j =
            ∑ j ∈ Finset.univ.erase i, w j * z j :=
          Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [Function.update_self, hrest]; ring
      rw [h1]
      simpa using ((hasDerivAt_id (z i)).const_mul (w i)).add_const (dotProduct w z - w i * z i)
    have hsin : HasDerivAt (fun r : ℝ ↦ Real.sin (dotProduct v (Function.update z i r)))
        (Real.cos (dotProduct v z) * v i) (z i) := by
      have h := (Real.hasDerivAt_sin (dotProduct v (Function.update z i (z i)))).comp (z i) (hlin v)
      rw [Function.update_eq_self] at h
      exact h
    have hmul := (hlin u).fun_mul hsin
    simp only [Function.update_eq_self] at hmul
    rw [hmul.deriv]; ring
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul]
  have hcp_fun : coordPartial i (fun w ↦ dotProduct u w * Real.sin (dotProduct v w)) =
      fun z ↦ u i * Real.sin (dotProduct v z) +
        v i * (dotProduct u z * Real.cos (dotProduct v z)) := funext (hcp i)
  have hstein := integral_eval_mul_eq_mul_integral_coordPartial_gaussianRefMeasure i 1
    (F := fun z : ι → ℝ ↦ dotProduct u z * Real.sin (dotProduct v z))
    (fun z ↦ (((dualDotCLM u).differentiable.comp (differentiable_update_coord z i)).mul
      (Real.differentiable_sin.comp
        ((dualDotCLM v).differentiable.comp (differentiable_update_coord z i)))))
    (integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
      (by rw [hcp_fun]; simp only [dotProduct]; fun_prop)
      (by rw [hcp_fun]
          exact ((hasPolynomialGrowth_sin_dotProduct v).const_mul (u i)).add
            (((hasPolynomialGrowth_dotProduct u).mul
              (hasPolynomialGrowth_cos_dotProduct v)).const_mul (v i))))
    (integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
      (by simp only [dotProduct]; fun_prop)
      ((isAdmissibleObservable_eval i).hasPolynomialGrowth.mul
        ((hasPolynomialGrowth_dotProduct u).mul (hasPolynomialGrowth_sin_dotProduct v))))
  rw [hstein, hcp_fun]
  rw [integral_add
    (integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
      (by simp only [dotProduct]; fun_prop)
      ((hasPolynomialGrowth_sin_dotProduct v).const_mul (u i)))
    (integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
      (by simp only [dotProduct]; fun_prop)
      (((hasPolynomialGrowth_dotProduct u).mul
        (hasPolynomialGrowth_cos_dotProduct v)).const_mul (v i))),
    integral_const_mul, integral_const_mul,
    integral_sin_dotProduct_gaussianRefMeasure, integral_dotProduct_mul_cos_ref1]
  simp

theorem integral_dotProduct_mul_cos_gaussDensity {m : ι → ℝ} {C : Matrix ι ι ℝ} (hC : C.PosDef)
    (w ξ : ι → ℝ) :
    ∫ y, dotProduct w y * Real.cos (dotProduct ξ y) * gaussDensity m C y =
      dotProduct w m * charFunRe ξ m C - dotProduct w (C.mulVec ξ) * charFunIm ξ m C := by
  rw [integral_mul_gaussDensity_eq hC]
  set A := posDefFactor hC
  set u : ι → ℝ := Aᵀ.mulVec w
  set v : ι → ℝ := Aᵀ.mulVec ξ
  have huv : dotProduct u v = dotProduct w (C.mulVec ξ) :=
    dotProduct_posDefFactor_transpose_mulVec hC w ξ
  have hvv : dotProduct v v = dotProduct ξ (C.mulVec ξ) :=
    dotProduct_posDefFactor_transpose_mulVec hC ξ ξ
  have hrew : (fun z ↦ dotProduct w (m + A.mulVec z) * Real.cos (dotProduct ξ (m + A.mulVec z))) =
      fun z ↦
        (dotProduct w m * Real.cos (dotProduct ξ m) * Real.cos (dotProduct v z) -
          dotProduct w m * Real.sin (dotProduct ξ m) * Real.sin (dotProduct v z)) +
        (Real.cos (dotProduct ξ m) * (dotProduct u z * Real.cos (dotProduct v z)) -
          Real.sin (dotProduct ξ m) * (dotProduct u z * Real.sin (dotProduct v z))) := by
    ext z
    have h1 : dotProduct w (m + A.mulVec z) = dotProduct w m + dotProduct u z := by
      rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have h2 : dotProduct ξ (m + A.mulVec z) = dotProduct ξ m + dotProduct v z := by
      rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [h1, h2, Real.cos_add]; ring
  have hi1 : Integrable (fun z ↦ dotProduct w m * Real.cos (dotProduct ξ m) *
      Real.cos (dotProduct v z)) (gaussianRefMeasure ι 1) :=
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
      (by simp only [dotProduct]; fun_prop)
      ((hasPolynomialGrowth_cos_dotProduct v).const_mul _)
  have hi2 : Integrable (fun z ↦ dotProduct w m * Real.sin (dotProduct ξ m) *
      Real.sin (dotProduct v z)) (gaussianRefMeasure ι 1) :=
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
      (by simp only [dotProduct]; fun_prop)
      ((hasPolynomialGrowth_sin_dotProduct v).const_mul _)
  have hi3 : Integrable (fun z ↦ Real.cos (dotProduct ξ m) *
      (dotProduct u z * Real.cos (dotProduct v z))) (gaussianRefMeasure ι 1) :=
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
      (by simp only [dotProduct]; fun_prop)
      (((hasPolynomialGrowth_dotProduct u).mul (hasPolynomialGrowth_cos_dotProduct v)).const_mul _)
  have hi4 : Integrable (fun z ↦ Real.sin (dotProduct ξ m) *
      (dotProduct u z * Real.sin (dotProduct v z))) (gaussianRefMeasure ι 1) :=
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
      (by simp only [dotProduct]; fun_prop)
      (((hasPolynomialGrowth_dotProduct u).mul (hasPolynomialGrowth_sin_dotProduct v)).const_mul _)
  have hi12 : Integrable (fun z ↦ dotProduct w m * Real.cos (dotProduct ξ m) *
      Real.cos (dotProduct v z) -
      dotProduct w m * Real.sin (dotProduct ξ m) * Real.sin (dotProduct v z))
      (gaussianRefMeasure ι 1) := hi1.sub hi2
  have hi34 : Integrable (fun z ↦ Real.cos (dotProduct ξ m) *
      (dotProduct u z * Real.cos (dotProduct v z)) -
      Real.sin (dotProduct ξ m) * (dotProduct u z * Real.sin (dotProduct v z)))
      (gaussianRefMeasure ι 1) := hi3.sub hi4
  rw [hrew, integral_add hi12 hi34, integral_sub hi1 hi2, integral_sub hi3 hi4,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_cos_dotProduct_gaussianRefMeasure, integral_sin_dotProduct_gaussianRefMeasure,
    integral_dotProduct_mul_cos_ref1, integral_dotProduct_mul_sin_ref1]
  simp only [NNReal.coe_one, mul_one, mul_zero, sub_zero, zero_sub,
    charFunRe_apply, charFunIm_apply, huv, hvv]
  ring

theorem integral_dotProduct_mul_sin_gaussDensity {m : ι → ℝ} {C : Matrix ι ι ℝ} (hC : C.PosDef)
    (w ξ : ι → ℝ) :
    ∫ y, dotProduct w y * Real.sin (dotProduct ξ y) * gaussDensity m C y =
      dotProduct w m * charFunIm ξ m C + dotProduct w (C.mulVec ξ) * charFunRe ξ m C := by
  rw [integral_mul_gaussDensity_eq hC]
  set A := posDefFactor hC
  set u : ι → ℝ := Aᵀ.mulVec w
  set v : ι → ℝ := Aᵀ.mulVec ξ
  have huv : dotProduct u v = dotProduct w (C.mulVec ξ) :=
    dotProduct_posDefFactor_transpose_mulVec hC w ξ
  have hvv : dotProduct v v = dotProduct ξ (C.mulVec ξ) :=
    dotProduct_posDefFactor_transpose_mulVec hC ξ ξ
  have hrew : (fun z ↦ dotProduct w (m + A.mulVec z) * Real.sin (dotProduct ξ (m + A.mulVec z))) =
      fun z ↦
        (dotProduct w m * Real.sin (dotProduct ξ m) * Real.cos (dotProduct v z) +
          dotProduct w m * Real.cos (dotProduct ξ m) * Real.sin (dotProduct v z)) +
        (Real.sin (dotProduct ξ m) * (dotProduct u z * Real.cos (dotProduct v z)) +
          Real.cos (dotProduct ξ m) * (dotProduct u z * Real.sin (dotProduct v z))) := by
    ext z
    have h1 : dotProduct w (m + A.mulVec z) = dotProduct w m + dotProduct u z := by
      rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have h2 : dotProduct ξ (m + A.mulVec z) = dotProduct ξ m + dotProduct v z := by
      rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [h1, h2, Real.sin_add]; ring
  have hi1 : Integrable (fun z ↦ dotProduct w m * Real.sin (dotProduct ξ m) *
      Real.cos (dotProduct v z)) (gaussianRefMeasure ι 1) :=
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
      (by simp only [dotProduct]; fun_prop)
      ((hasPolynomialGrowth_cos_dotProduct v).const_mul _)
  have hi2 : Integrable (fun z ↦ dotProduct w m * Real.cos (dotProduct ξ m) *
      Real.sin (dotProduct v z)) (gaussianRefMeasure ι 1) :=
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
      (by simp only [dotProduct]; fun_prop)
      ((hasPolynomialGrowth_sin_dotProduct v).const_mul _)
  have hi3 : Integrable (fun z ↦ Real.sin (dotProduct ξ m) *
      (dotProduct u z * Real.cos (dotProduct v z))) (gaussianRefMeasure ι 1) :=
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
      (by simp only [dotProduct]; fun_prop)
      (((hasPolynomialGrowth_dotProduct u).mul (hasPolynomialGrowth_cos_dotProduct v)).const_mul _)
  have hi4 : Integrable (fun z ↦ Real.cos (dotProduct ξ m) *
      (dotProduct u z * Real.sin (dotProduct v z))) (gaussianRefMeasure ι 1) :=
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
      (by simp only [dotProduct]; fun_prop)
      (((hasPolynomialGrowth_dotProduct u).mul (hasPolynomialGrowth_sin_dotProduct v)).const_mul _)
  have hi12 : Integrable (fun z ↦ dotProduct w m * Real.sin (dotProduct ξ m) *
      Real.cos (dotProduct v z) +
      dotProduct w m * Real.cos (dotProduct ξ m) * Real.sin (dotProduct v z))
      (gaussianRefMeasure ι 1) := hi1.add hi2
  have hi34 : Integrable (fun z ↦ Real.sin (dotProduct ξ m) *
      (dotProduct u z * Real.cos (dotProduct v z)) +
      Real.cos (dotProduct ξ m) * (dotProduct u z * Real.sin (dotProduct v z)))
      (gaussianRefMeasure ι 1) := hi3.add hi4
  rw [hrew, integral_add hi12 hi34, integral_add hi1 hi2, integral_add hi3 hi4,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_cos_dotProduct_gaussianRefMeasure, integral_sin_dotProduct_gaussianRefMeasure,
    integral_dotProduct_mul_cos_ref1, integral_dotProduct_mul_sin_ref1]
  simp only [NNReal.coe_one, mul_one, mul_zero, add_zero, zero_add,
    charFunRe_apply, charFunIm_apply, huv, hvv]
  ring

theorem integral_dotProduct_sq_mul_cos_gaussDensity {m : ι → ℝ} {C : Matrix ι ι ℝ} (hC : C.PosDef)
    (w ξ : ι → ℝ) :
    ∫ y, (dotProduct w y) ^ 2 * Real.cos (dotProduct ξ y) * gaussDensity m C y =
      ((dotProduct w m) ^ 2 + dotProduct w (C.mulVec w) - (dotProduct w (C.mulVec ξ)) ^ 2) *
          charFunRe ξ m C -
        2 * dotProduct w m * dotProduct w (C.mulVec ξ) * charFunIm ξ m C := by
  rw [integral_mul_gaussDensity_eq hC]
  set A := posDefFactor hC
  set u : ι → ℝ := Aᵀ.mulVec w
  set v : ι → ℝ := Aᵀ.mulVec ξ
  have huu : dotProduct u u = dotProduct w (C.mulVec w) :=
    dotProduct_posDefFactor_transpose_mulVec hC w w
  have huv : dotProduct u v = dotProduct w (C.mulVec ξ) :=
    dotProduct_posDefFactor_transpose_mulVec hC w ξ
  have hvv : dotProduct v v = dotProduct ξ (C.mulVec ξ) :=
    dotProduct_posDefFactor_transpose_mulVec hC ξ ξ
  have hrew : (fun z ↦ (dotProduct w (m + A.mulVec z)) ^ 2 *
      Real.cos (dotProduct ξ (m + A.mulVec z))) =
      fun z ↦
        ((dotProduct w m) ^ 2 * Real.cos (dotProduct ξ m) * Real.cos (dotProduct v z) -
          (dotProduct w m) ^ 2 * Real.sin (dotProduct ξ m) * Real.sin (dotProduct v z)) +
        ((2 * dotProduct w m * Real.cos (dotProduct ξ m) *
            (dotProduct u z * Real.cos (dotProduct v z)) -
          2 * dotProduct w m * Real.sin (dotProduct ξ m) *
            (dotProduct u z * Real.sin (dotProduct v z))) +
        (Real.cos (dotProduct ξ m) * ((dotProduct u z) ^ 2 * Real.cos (dotProduct v z)) -
          Real.sin (dotProduct ξ m) * ((dotProduct u z) ^ 2 * Real.sin (dotProduct v z)))) := by
    ext z
    have h1 : dotProduct w (m + A.mulVec z) = dotProduct w m + dotProduct u z := by
      rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have h2 : dotProduct ξ (m + A.mulVec z) = dotProduct ξ m + dotProduct v z := by
      rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [h1, h2, Real.cos_add]; ring
  have hi0c : Integrable (fun z ↦ (dotProduct w m) ^ 2 * Real.cos (dotProduct ξ m) *
      Real.cos (dotProduct v z)) (gaussianRefMeasure ι 1) :=
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1 (by simp only [dotProduct]; fun_prop)
      ((hasPolynomialGrowth_cos_dotProduct v).const_mul _)
  have hi0s : Integrable (fun z ↦ (dotProduct w m) ^ 2 * Real.sin (dotProduct ξ m) *
      Real.sin (dotProduct v z)) (gaussianRefMeasure ι 1) :=
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1 (by simp only [dotProduct]; fun_prop)
      ((hasPolynomialGrowth_sin_dotProduct v).const_mul _)
  have hi1c : Integrable (fun z ↦ 2 * dotProduct w m * Real.cos (dotProduct ξ m) *
      (dotProduct u z * Real.cos (dotProduct v z))) (gaussianRefMeasure ι 1) :=
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1 (by simp only [dotProduct]; fun_prop)
      (((hasPolynomialGrowth_dotProduct u).mul (hasPolynomialGrowth_cos_dotProduct v)).const_mul _)
  have hi1s : Integrable (fun z ↦ 2 * dotProduct w m * Real.sin (dotProduct ξ m) *
      (dotProduct u z * Real.sin (dotProduct v z))) (gaussianRefMeasure ι 1) :=
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1 (by simp only [dotProduct]; fun_prop)
      (((hasPolynomialGrowth_dotProduct u).mul (hasPolynomialGrowth_sin_dotProduct v)).const_mul _)
  have hi2c : Integrable (fun z ↦ Real.cos (dotProduct ξ m) *
      ((dotProduct u z) ^ 2 * Real.cos (dotProduct v z))) (gaussianRefMeasure ι 1) :=
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1 (by simp only [dotProduct]; fun_prop)
      ((((hasPolynomialGrowth_dotProduct u).sq).mul
        (hasPolynomialGrowth_cos_dotProduct v)).const_mul _)
  have hi2s : Integrable (fun z ↦ Real.sin (dotProduct ξ m) *
      ((dotProduct u z) ^ 2 * Real.sin (dotProduct v z))) (gaussianRefMeasure ι 1) :=
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1 (by simp only [dotProduct]; fun_prop)
      ((((hasPolynomialGrowth_dotProduct u).sq).mul
        (hasPolynomialGrowth_sin_dotProduct v)).const_mul _)
  have hi0 : Integrable (fun z ↦ (dotProduct w m) ^ 2 * Real.cos (dotProduct ξ m) *
      Real.cos (dotProduct v z) -
      (dotProduct w m) ^ 2 * Real.sin (dotProduct ξ m) * Real.sin (dotProduct v z))
      (gaussianRefMeasure ι 1) := hi0c.sub hi0s
  have hi1 : Integrable (fun z ↦ 2 * dotProduct w m * Real.cos (dotProduct ξ m) *
      (dotProduct u z * Real.cos (dotProduct v z)) -
      2 * dotProduct w m * Real.sin (dotProduct ξ m) *
        (dotProduct u z * Real.sin (dotProduct v z)))
      (gaussianRefMeasure ι 1) := hi1c.sub hi1s
  have hi2 : Integrable (fun z ↦ Real.cos (dotProduct ξ m) *
      ((dotProduct u z) ^ 2 * Real.cos (dotProduct v z)) -
      Real.sin (dotProduct ξ m) * ((dotProduct u z) ^ 2 * Real.sin (dotProduct v z)))
      (gaussianRefMeasure ι 1) := hi2c.sub hi2s
  have hi12 : Integrable (fun z ↦ (2 * dotProduct w m * Real.cos (dotProduct ξ m) *
        (dotProduct u z * Real.cos (dotProduct v z)) -
      2 * dotProduct w m * Real.sin (dotProduct ξ m) *
        (dotProduct u z * Real.sin (dotProduct v z))) +
      (Real.cos (dotProduct ξ m) * ((dotProduct u z) ^ 2 * Real.cos (dotProduct v z)) -
        Real.sin (dotProduct ξ m) * ((dotProduct u z) ^ 2 * Real.sin (dotProduct v z))))
      (gaussianRefMeasure ι 1) := hi1.add hi2
  rw [hrew, integral_add hi0 hi12, integral_add hi1 hi2,
    integral_sub hi0c hi0s, integral_sub hi1c hi1s, integral_sub hi2c hi2s,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul,
    integral_cos_dotProduct_gaussianRefMeasure, integral_sin_dotProduct_gaussianRefMeasure,
    integral_dotProduct_mul_cos_ref1, integral_dotProduct_mul_sin_ref1,
    integral_dotProduct_sq_mul_cos_ref1, integral_dotProduct_sq_mul_sin_ref1]
  simp only [NNReal.coe_one, mul_one, mul_zero, sub_zero, zero_sub,
    charFunRe_apply, charFunIm_apply, huu, huv, hvv]
  ring

theorem integral_dotProduct_sq_mul_sin_gaussDensity {m : ι → ℝ} {C : Matrix ι ι ℝ} (hC : C.PosDef)
    (w ξ : ι → ℝ) :
    ∫ y, (dotProduct w y) ^ 2 * Real.sin (dotProduct ξ y) * gaussDensity m C y =
      ((dotProduct w m) ^ 2 + dotProduct w (C.mulVec w) - (dotProduct w (C.mulVec ξ)) ^ 2) *
          charFunIm ξ m C +
        2 * dotProduct w m * dotProduct w (C.mulVec ξ) * charFunRe ξ m C := by
  rw [integral_mul_gaussDensity_eq hC]
  set A := posDefFactor hC
  set u : ι → ℝ := Aᵀ.mulVec w
  set v : ι → ℝ := Aᵀ.mulVec ξ
  have huu : dotProduct u u = dotProduct w (C.mulVec w) :=
    dotProduct_posDefFactor_transpose_mulVec hC w w
  have huv : dotProduct u v = dotProduct w (C.mulVec ξ) :=
    dotProduct_posDefFactor_transpose_mulVec hC w ξ
  have hvv : dotProduct v v = dotProduct ξ (C.mulVec ξ) :=
    dotProduct_posDefFactor_transpose_mulVec hC ξ ξ
  have hrew : (fun z ↦ (dotProduct w (m + A.mulVec z)) ^ 2 *
      Real.sin (dotProduct ξ (m + A.mulVec z))) =
      fun z ↦
        ((dotProduct w m) ^ 2 * Real.sin (dotProduct ξ m) * Real.cos (dotProduct v z) +
          (dotProduct w m) ^ 2 * Real.cos (dotProduct ξ m) * Real.sin (dotProduct v z)) +
        ((2 * dotProduct w m * Real.sin (dotProduct ξ m) *
            (dotProduct u z * Real.cos (dotProduct v z)) +
          2 * dotProduct w m * Real.cos (dotProduct ξ m) *
            (dotProduct u z * Real.sin (dotProduct v z))) +
        (Real.sin (dotProduct ξ m) * ((dotProduct u z) ^ 2 * Real.cos (dotProduct v z)) +
          Real.cos (dotProduct ξ m) * ((dotProduct u z) ^ 2 * Real.sin (dotProduct v z)))) := by
    ext z
    have h1 : dotProduct w (m + A.mulVec z) = dotProduct w m + dotProduct u z := by
      rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have h2 : dotProduct ξ (m + A.mulVec z) = dotProduct ξ m + dotProduct v z := by
      rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [h1, h2, Real.sin_add]; ring
  have hi0c : Integrable (fun z ↦ (dotProduct w m) ^ 2 * Real.sin (dotProduct ξ m) *
      Real.cos (dotProduct v z)) (gaussianRefMeasure ι 1) :=
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1 (by simp only [dotProduct]; fun_prop)
      ((hasPolynomialGrowth_cos_dotProduct v).const_mul _)
  have hi0s : Integrable (fun z ↦ (dotProduct w m) ^ 2 * Real.cos (dotProduct ξ m) *
      Real.sin (dotProduct v z)) (gaussianRefMeasure ι 1) :=
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1 (by simp only [dotProduct]; fun_prop)
      ((hasPolynomialGrowth_sin_dotProduct v).const_mul _)
  have hi1c : Integrable (fun z ↦ 2 * dotProduct w m * Real.sin (dotProduct ξ m) *
      (dotProduct u z * Real.cos (dotProduct v z))) (gaussianRefMeasure ι 1) :=
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1 (by simp only [dotProduct]; fun_prop)
      (((hasPolynomialGrowth_dotProduct u).mul (hasPolynomialGrowth_cos_dotProduct v)).const_mul _)
  have hi1s : Integrable (fun z ↦ 2 * dotProduct w m * Real.cos (dotProduct ξ m) *
      (dotProduct u z * Real.sin (dotProduct v z))) (gaussianRefMeasure ι 1) :=
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1 (by simp only [dotProduct]; fun_prop)
      (((hasPolynomialGrowth_dotProduct u).mul (hasPolynomialGrowth_sin_dotProduct v)).const_mul _)
  have hi2c : Integrable (fun z ↦ Real.sin (dotProduct ξ m) *
      ((dotProduct u z) ^ 2 * Real.cos (dotProduct v z))) (gaussianRefMeasure ι 1) :=
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1 (by simp only [dotProduct]; fun_prop)
      ((((hasPolynomialGrowth_dotProduct u).sq).mul
        (hasPolynomialGrowth_cos_dotProduct v)).const_mul _)
  have hi2s : Integrable (fun z ↦ Real.cos (dotProduct ξ m) *
      ((dotProduct u z) ^ 2 * Real.sin (dotProduct v z))) (gaussianRefMeasure ι 1) :=
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1 (by simp only [dotProduct]; fun_prop)
      ((((hasPolynomialGrowth_dotProduct u).sq).mul
        (hasPolynomialGrowth_sin_dotProduct v)).const_mul _)
  have hi0 : Integrable (fun z ↦ (dotProduct w m) ^ 2 * Real.sin (dotProduct ξ m) *
      Real.cos (dotProduct v z) +
      (dotProduct w m) ^ 2 * Real.cos (dotProduct ξ m) * Real.sin (dotProduct v z))
      (gaussianRefMeasure ι 1) := hi0c.add hi0s
  have hi1 : Integrable (fun z ↦ 2 * dotProduct w m * Real.sin (dotProduct ξ m) *
      (dotProduct u z * Real.cos (dotProduct v z)) +
      2 * dotProduct w m * Real.cos (dotProduct ξ m) *
        (dotProduct u z * Real.sin (dotProduct v z)))
      (gaussianRefMeasure ι 1) := hi1c.add hi1s
  have hi2 : Integrable (fun z ↦ Real.sin (dotProduct ξ m) *
      ((dotProduct u z) ^ 2 * Real.cos (dotProduct v z)) +
      Real.cos (dotProduct ξ m) * ((dotProduct u z) ^ 2 * Real.sin (dotProduct v z)))
      (gaussianRefMeasure ι 1) := hi2c.add hi2s
  have hi12 : Integrable (fun z ↦ (2 * dotProduct w m * Real.sin (dotProduct ξ m) *
        (dotProduct u z * Real.cos (dotProduct v z)) +
      2 * dotProduct w m * Real.cos (dotProduct ξ m) *
        (dotProduct u z * Real.sin (dotProduct v z))) +
      (Real.sin (dotProduct ξ m) * ((dotProduct u z) ^ 2 * Real.cos (dotProduct v z)) +
        Real.cos (dotProduct ξ m) * ((dotProduct u z) ^ 2 * Real.sin (dotProduct v z))))
      (gaussianRefMeasure ι 1) := hi1.add hi2
  rw [hrew, integral_add hi0 hi12, integral_add hi1 hi2,
    integral_add hi0c hi0s, integral_add hi1c hi1s, integral_add hi2c hi2s,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul,
    integral_cos_dotProduct_gaussianRefMeasure, integral_sin_dotProduct_gaussianRefMeasure,
    integral_dotProduct_mul_cos_ref1, integral_dotProduct_mul_sin_ref1,
    integral_dotProduct_sq_mul_cos_ref1, integral_dotProduct_sq_mul_sin_ref1]
  simp only [NNReal.coe_one, mul_one, mul_zero, add_zero, zero_add,
    charFunRe_apply, charFunIm_apply, huu, huv, hvv]
  ring

/-- Real multiplier in the Itô drift of the conditional Gaussian characteristic function. -/
noncomputable def BoundaryLangevinDiffusion.charFunDriftCoeffRe {κ : Type*} [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (ξ m : ι → ℝ) (C : Matrix ι ι ℝ) : ℝ :=
  -dotProduct ξ (B.matD.mulVec (C.mulVec ξ)) - (1 / 2 : ℝ) * dotProduct ξ (B.matQ.mulVec ξ) -
    (1 / 2 : ℝ) * ∑ k : κ, dotProduct ((B.matN k).mulVec ξ) (C.mulVec ((B.matN k).mulVec ξ)) +
    (1 / 2 : ℝ) * ∑ k : κ,
      ((-dotProduct ξ ((B.matN k).mulVec (C.mulVec ξ))) ^ 2 -
        (dotProduct ξ ((B.matN k).mulVec m)) ^ 2)

/-- Imaginary multiplier in the Itô drift of the conditional Gaussian characteristic function. -/
noncomputable def BoundaryLangevinDiffusion.charFunDriftCoeffIm {κ : Type*} [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (t : ℝ) (ξ m : ι → ℝ) (C : Matrix ι ι ℝ) : ℝ :=
  affineCharFunDriftCoeffIm B.matD B.matN (B.vecB t) ξ m C

@[simp] lemma BoundaryLangevinDiffusion.charFunDriftCoeffRe_apply {κ : Type*} [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (ξ m : ι → ℝ) (C : Matrix ι ι ℝ) :
    B.charFunDriftCoeffRe ξ m C =
      -dotProduct ξ (B.matD.mulVec (C.mulVec ξ)) - (1 / 2 : ℝ) * dotProduct ξ (B.matQ.mulVec ξ) -
        (1 / 2 : ℝ) * ∑ k : κ, dotProduct ((B.matN k).mulVec ξ) (C.mulVec ((B.matN k).mulVec ξ)) +
        (1 / 2 : ℝ) * ∑ k : κ,
          ((-dotProduct ξ ((B.matN k).mulVec (C.mulVec ξ))) ^ 2 -
            (dotProduct ξ ((B.matN k).mulVec m)) ^ 2) := rfl

@[simp] lemma BoundaryLangevinDiffusion.charFunDriftCoeffIm_apply {κ : Type*} [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (t : ℝ) (ξ m : ι → ℝ) (C : Matrix ι ι ℝ) :
    B.charFunDriftCoeffIm t ξ m C =
      dotProduct ξ (B.matD.mulVec m + B.vecB t) +
        ∑ k : κ, (-dotProduct ξ ((B.matN k).mulVec (C.mulVec ξ))) *
          dotProduct ξ ((B.matN k).mulVec m) := by
  rw [BoundaryLangevinDiffusion.charFunDriftCoeffIm, affineCharFunDriftCoeffIm_apply]

private lemma BoundaryLangevinDiffusion.generatorAt_eq_affineGenerator
    {κ : Type*} [Fintype κ] (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    (t : ℝ) {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (y : ι → ℝ) :
    B.generatorAt t F y = affineGenerator B.matD (B.vecB t) B.matN B.matQ F y := by
  rw [B.generatorAt_eq_linear_form hA₀ hX t hF y, affineGenerator_apply]
  have hterm (i₀ : ι) : ∑ i : ι, ∑ j : ι,
      coordProjMat i₀ i j * fderiv ℝ (fderiv ℝ F) y (Pi.single i 1) (Pi.single j 1) =
      fderiv ℝ (fderiv ℝ F) y (Pi.single i₀ 1) (Pi.single i₀ 1) := by
    simp [coordProjMat_def, Matrix.diagonal_apply, Pi.single_apply]
  have hQ_sum : ∑ i : ι, ∑ j : ι,
      B.matQ i j * fderiv ℝ (fderiv ℝ F) y (Pi.single i 1) (Pi.single j 1) =
      B.scale * B.γTilde * (B.TMinus : ℝ) *
        fderiv ℝ (fderiv ℝ F) y (Pi.single B.iMinus 1) (Pi.single B.iMinus 1) +
      B.scale * B.γTilde * (B.TPlus : ℝ) *
        fderiv ℝ (fderiv ℝ F) y (Pi.single B.iPlus 1) (Pi.single B.iPlus 1) := by
    simp only [BoundaryLangevinDiffusion.matQ_def, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, add_mul, mul_assoc]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hterm]
  rw [hQ_sum]

/-- Explicit generator action on `y ↦ cos (ξ · y)`. -/
theorem BoundaryLangevinDiffusion.generatorAt_cos_dotProduct {κ : Type*} [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (t : ℝ) (ξ y : ι → ℝ) :
    B.generatorAt t (fun z ↦ Real.cos (dotProduct ξ z)) y =
      -Real.sin (dotProduct ξ y) * dotProduct ξ (B.matD.mulVec y + B.vecB t) -
        (1 / 2 : ℝ) * Real.cos (dotProduct ξ y) *
          (dotProduct ξ (B.matQ.mulVec ξ) + ∑ k : κ, (dotProduct ξ ((B.matN k).mulVec y)) ^ 2) := by
  let L : (ι → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ dotProduct ξ v, map_add' := dotProduct_add ξ,
      map_smul' := fun c v ↦ by rw [dotProduct_smul, RingHom.id_apply] }
  rw [B.generatorAt_eq_affineGenerator hA₀ hX t
    (F := fun z ↦ Real.cos (dotProduct ξ z)) (Real.contDiff_cos.comp L.contDiff) y,
    affineGenerator_cos_dotProduct]

/-- Explicit generator action on `y ↦ sin (ξ · y)`. -/
theorem BoundaryLangevinDiffusion.generatorAt_sin_dotProduct {κ : Type*} [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (t : ℝ) (ξ y : ι → ℝ) :
    B.generatorAt t (fun z ↦ Real.sin (dotProduct ξ z)) y =
      Real.cos (dotProduct ξ y) * dotProduct ξ (B.matD.mulVec y + B.vecB t) -
        (1 / 2 : ℝ) * Real.sin (dotProduct ξ y) *
          (dotProduct ξ (B.matQ.mulVec ξ) + ∑ k : κ, (dotProduct ξ ((B.matN k).mulVec y)) ^ 2) := by
  let L : (ι → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ dotProduct ξ v, map_add' := dotProduct_add ξ,
      map_smul' := fun c v ↦ by rw [dotProduct_smul, RingHom.id_apply] }
  rw [B.generatorAt_eq_affineGenerator hA₀ hX t
    (F := fun z ↦ Real.sin (dotProduct ξ z)) (Real.contDiff_sin.comp L.contDiff) y,
    affineGenerator_sin_dotProduct]

/-- **Exact cosine generator-integral bridge**: integrating `B.generatorAt t (cos (ξ ·))` against
`gaussDensity m C` recovers the exact Itô characteristic-function drift. -/
theorem BoundaryLangevinDiffusion.integral_generatorAt_cos_mul_gaussDensity
    {κ : Type*} [Fintype κ] (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {m : ι → ℝ} {C : Matrix ι ι ℝ} (hC : C.PosDef) (t : ℝ) (ξ : ι → ℝ) :
    ∫ y, B.generatorAt t (fun z ↦ Real.cos (dotProduct ξ z)) y * gaussDensity m C y =
      charFunRe ξ m C * B.charFunDriftCoeffRe ξ m C -
        charFunIm ξ m C * B.charFunDriftCoeffIm t ξ m C := by
  let wD : ι → ℝ := B.matDᵀ.mulVec ξ
  let wN : κ → ι → ℝ := fun k ↦ (B.matN k)ᵀ.mulVec ξ
  have hwD (y : ι → ℝ) : dotProduct ξ (B.matD.mulVec y) = dotProduct wD y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hwN (k : κ) (y : ι → ℝ) : dotProduct ξ ((B.matN k).mulVec y) = dotProduct (wN k) y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hrew : (fun y ↦ B.generatorAt t (fun z ↦ Real.cos (dotProduct ξ z)) y *
      gaussDensity m C y) =
      fun y ↦
        (-(dotProduct wD y * Real.sin (dotProduct ξ y) * gaussDensity m C y) -
          dotProduct ξ (B.vecB t) * (Real.sin (dotProduct ξ y) * gaussDensity m C y)) -
        ((1 / 2 : ℝ) * dotProduct ξ (B.matQ.mulVec ξ) *
            (Real.cos (dotProduct ξ y) * gaussDensity m C y) +
          (1 / 2 : ℝ) * ∑ k : κ,
            (dotProduct (wN k) y) ^ 2 * Real.cos (dotProduct ξ y) * gaussDensity m C y) := by
    ext y
    rw [B.generatorAt_cos_dotProduct hA₀ hX t ξ y, dotProduct_add, hwD y]
    simp_rw [hwN]
    have hsum : (∑ k : κ, (dotProduct (wN k) y) ^ 2) *
        (Real.cos (dotProduct ξ y) * gaussDensity m C y) =
        ∑ k : κ, (dotProduct (wN k) y) ^ 2 * Real.cos (dotProduct ξ y) * gaussDensity m C y := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hsum]
    ring
  have hi_g (g : (ι → ℝ) → ℝ) (hg_c : Continuous g) (hg_p : HasPolynomialGrowth g) :
      Integrable (fun y ↦ g y * gaussDensity m C y) volume :=
    integrable_mul_gaussDensity_of_hasPolynomialGrowth hC hg_c hg_p
  have hi_1 : Integrable (fun y ↦ -(dotProduct wD y * Real.sin (dotProduct ξ y) *
      gaussDensity m C y)) volume :=
    (hi_g _ (by simp only [dotProduct]; fun_prop)
      ((hasPolynomialGrowth_dotProduct wD).mul (hasPolynomialGrowth_sin_dotProduct ξ))).neg
  have hi_2 : Integrable (fun y ↦ dotProduct ξ (B.vecB t) *
      (Real.sin (dotProduct ξ y) * gaussDensity m C y)) volume :=
    (hi_g _ (by simp only [dotProduct]; fun_prop)
      (hasPolynomialGrowth_sin_dotProduct ξ)).const_mul _
  have hi_3 : Integrable (fun y ↦ (1 / 2 : ℝ) * dotProduct ξ (B.matQ.mulVec ξ) *
      (Real.cos (dotProduct ξ y) * gaussDensity m C y)) volume :=
    (hi_g _ (by simp only [dotProduct]; fun_prop)
      (hasPolynomialGrowth_cos_dotProduct ξ)).const_mul _
  have hi_4k (k : κ) : Integrable (fun y ↦ (dotProduct (wN k) y) ^ 2 *
      Real.cos (dotProduct ξ y) * gaussDensity m C y) volume :=
    hi_g _ (by simp only [dotProduct]; fun_prop)
      (((hasPolynomialGrowth_dotProduct (wN k)).sq).mul (hasPolynomialGrowth_cos_dotProduct ξ))
  have hi_4 : Integrable (fun y ↦ (1 / 2 : ℝ) * ∑ k : κ,
      (dotProduct (wN k) y) ^ 2 * Real.cos (dotProduct ξ y) * gaussDensity m C y) volume :=
    (integrable_finsetSum Finset.univ fun k _ ↦ hi_4k k).const_mul _
  have hi_12 : Integrable (fun y ↦ -(dotProduct wD y * Real.sin (dotProduct ξ y) *
      gaussDensity m C y) -
      dotProduct ξ (B.vecB t) * (Real.sin (dotProduct ξ y) * gaussDensity m C y)) volume :=
    hi_1.sub hi_2
  have hi_34 : Integrable (fun y ↦ (1 / 2 : ℝ) * dotProduct ξ (B.matQ.mulVec ξ) *
        (Real.cos (dotProduct ξ y) * gaussDensity m C y) +
      (1 / 2 : ℝ) * ∑ k : κ,
        (dotProduct (wN k) y) ^ 2 * Real.cos (dotProduct ξ y) * gaussDensity m C y) volume :=
    hi_3.add hi_4
  rw [hrew, integral_sub hi_12 hi_34, integral_sub hi_1 hi_2,
    integral_add hi_3 hi_4, integral_neg, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hi_4k k,
    integral_dotProduct_mul_sin_gaussDensity hC, integral_sin_dotProduct_mul_gaussDensity hC,
    integral_cos_dotProduct_mul_gaussDensity hC]
  simp_rw [integral_dotProduct_sq_mul_cos_gaussDensity hC]
  have hwD_C : dotProduct wD (C.mulVec ξ) = dotProduct ξ (B.matD.mulVec (C.mulVec ξ)) :=
    (hwD (C.mulVec ξ)).symm
  have hwN_C (k : κ) : dotProduct (wN k) (C.mulVec ξ) =
      dotProduct ξ ((B.matN k).mulVec (C.mulVec ξ)) := (hwN k (C.mulVec ξ)).symm
  have hwN_wN (k : κ) : dotProduct (wN k) (C.mulVec (wN k)) =
      dotProduct ((B.matN k).mulVec ξ) (C.mulVec ((B.matN k).mulVec ξ)) := by
    dsimp only [wN]
    rw [B.matN_transpose hX k, Matrix.neg_mulVec, neg_dotProduct, Matrix.mulVec_neg,
      dotProduct_neg, neg_neg]
  simp_rw [hwD_C, ← hwD m, hwN_C, hwN_wN, ← hwN _ m]
  simp only [BoundaryLangevinDiffusion.charFunDriftCoeffRe_apply,
    BoundaryLangevinDiffusion.charFunDriftCoeffIm_apply, dotProduct_add]
  have hsum_split :
      ∑ k : κ, (((dotProduct ξ ((B.matN k).mulVec m)) ^ 2 +
          dotProduct ((B.matN k).mulVec ξ) (C.mulVec ((B.matN k).mulVec ξ)) -
          (dotProduct ξ ((B.matN k).mulVec (C.mulVec ξ))) ^ 2) * charFunRe ξ m C -
        2 * dotProduct ξ ((B.matN k).mulVec m) *
          dotProduct ξ ((B.matN k).mulVec (C.mulVec ξ)) * charFunIm ξ m C) =
      charFunRe ξ m C * (∑ k : κ,
          dotProduct ((B.matN k).mulVec ξ) (C.mulVec ((B.matN k).mulVec ξ)) -
        ∑ k : κ, ((-dotProduct ξ ((B.matN k).mulVec (C.mulVec ξ))) ^ 2 -
          (dotProduct ξ ((B.matN k).mulVec m)) ^ 2)) +
      2 * charFunIm ξ m C * ∑ k : κ, (-dotProduct ξ ((B.matN k).mulVec (C.mulVec ξ))) *
        dotProduct ξ ((B.matN k).mulVec m) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    have h1 : (∑ k : κ, ((dotProduct ξ ((B.matN k).mulVec m)) ^ 2 +
          dotProduct ((B.matN k).mulVec ξ) (C.mulVec ((B.matN k).mulVec ξ)) -
          (dotProduct ξ ((B.matN k).mulVec (C.mulVec ξ))) ^ 2)) =
        ∑ k : κ, dotProduct ((B.matN k).mulVec ξ) (C.mulVec ((B.matN k).mulVec ξ)) -
        ∑ k : κ, ((-dotProduct ξ ((B.matN k).mulVec (C.mulVec ξ))) ^ 2 -
          (dotProduct ξ ((B.matN k).mulVec m)) ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : (∑ k : κ, 2 * dotProduct ξ ((B.matN k).mulVec m) *
          dotProduct ξ ((B.matN k).mulVec (C.mulVec ξ)) * charFunIm ξ m C) =
        -(2 * charFunIm ξ m C * ∑ k : κ, (-dotProduct ξ ((B.matN k).mulVec (C.mulVec ξ))) *
          dotProduct ξ ((B.matN k).mulVec m)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, h2]; ring
  rw [hsum_split]; ring

/-- **Exact sine generator-integral bridge**: integrating `B.generatorAt t (sin (ξ ·))` against
`gaussDensity m C` recovers the exact Itô characteristic-function drift. -/
theorem BoundaryLangevinDiffusion.integral_generatorAt_sin_mul_gaussDensity
    {κ : Type*} [Fintype κ] (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {m : ι → ℝ} {C : Matrix ι ι ℝ} (hC : C.PosDef) (t : ℝ) (ξ : ι → ℝ) :
    ∫ y, B.generatorAt t (fun z ↦ Real.sin (dotProduct ξ z)) y * gaussDensity m C y =
      charFunIm ξ m C * B.charFunDriftCoeffRe ξ m C +
        charFunRe ξ m C * B.charFunDriftCoeffIm t ξ m C := by
  let wD : ι → ℝ := B.matDᵀ.mulVec ξ
  let wN : κ → ι → ℝ := fun k ↦ (B.matN k)ᵀ.mulVec ξ
  have hwD (y : ι → ℝ) : dotProduct ξ (B.matD.mulVec y) = dotProduct wD y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hwN (k : κ) (y : ι → ℝ) : dotProduct ξ ((B.matN k).mulVec y) = dotProduct (wN k) y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hrew : (fun y ↦ B.generatorAt t (fun z ↦ Real.sin (dotProduct ξ z)) y *
      gaussDensity m C y) =
      fun y ↦
        (dotProduct wD y * Real.cos (dotProduct ξ y) * gaussDensity m C y +
          dotProduct ξ (B.vecB t) * (Real.cos (dotProduct ξ y) * gaussDensity m C y)) -
        ((1 / 2 : ℝ) * dotProduct ξ (B.matQ.mulVec ξ) *
            (Real.sin (dotProduct ξ y) * gaussDensity m C y) +
          (1 / 2 : ℝ) * ∑ k : κ,
            (dotProduct (wN k) y) ^ 2 * Real.sin (dotProduct ξ y) * gaussDensity m C y) := by
    ext y
    rw [B.generatorAt_sin_dotProduct hA₀ hX t ξ y, dotProduct_add, hwD y]
    simp_rw [hwN]
    have hsum : (∑ k : κ, (dotProduct (wN k) y) ^ 2) *
        (Real.sin (dotProduct ξ y) * gaussDensity m C y) =
        ∑ k : κ, (dotProduct (wN k) y) ^ 2 * Real.sin (dotProduct ξ y) * gaussDensity m C y := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hsum]
    ring
  have hi_g (g : (ι → ℝ) → ℝ) (hg_c : Continuous g) (hg_p : HasPolynomialGrowth g) :
      Integrable (fun y ↦ g y * gaussDensity m C y) volume :=
    integrable_mul_gaussDensity_of_hasPolynomialGrowth hC hg_c hg_p
  have hi_1 : Integrable (fun y ↦ dotProduct wD y * Real.cos (dotProduct ξ y) *
      gaussDensity m C y) volume :=
    hi_g _ (by simp only [dotProduct]; fun_prop)
      ((hasPolynomialGrowth_dotProduct wD).mul (hasPolynomialGrowth_cos_dotProduct ξ))
  have hi_2 : Integrable (fun y ↦ dotProduct ξ (B.vecB t) *
      (Real.cos (dotProduct ξ y) * gaussDensity m C y)) volume :=
    (hi_g _ (by simp only [dotProduct]; fun_prop)
      (hasPolynomialGrowth_cos_dotProduct ξ)).const_mul _
  have hi_3 : Integrable (fun y ↦ (1 / 2 : ℝ) * dotProduct ξ (B.matQ.mulVec ξ) *
      (Real.sin (dotProduct ξ y) * gaussDensity m C y)) volume :=
    (hi_g _ (by simp only [dotProduct]; fun_prop)
      (hasPolynomialGrowth_sin_dotProduct ξ)).const_mul _
  have hi_4k (k : κ) : Integrable (fun y ↦ (dotProduct (wN k) y) ^ 2 *
      Real.sin (dotProduct ξ y) * gaussDensity m C y) volume :=
    hi_g _ (by simp only [dotProduct]; fun_prop)
      (((hasPolynomialGrowth_dotProduct (wN k)).sq).mul (hasPolynomialGrowth_sin_dotProduct ξ))
  have hi_4 : Integrable (fun y ↦ (1 / 2 : ℝ) * ∑ k : κ,
      (dotProduct (wN k) y) ^ 2 * Real.sin (dotProduct ξ y) * gaussDensity m C y) volume :=
    (integrable_finsetSum Finset.univ fun k _ ↦ hi_4k k).const_mul _
  have hi_12 : Integrable (fun y ↦ dotProduct wD y * Real.cos (dotProduct ξ y) *
      gaussDensity m C y +
      dotProduct ξ (B.vecB t) * (Real.cos (dotProduct ξ y) * gaussDensity m C y)) volume :=
    hi_1.add hi_2
  have hi_34 : Integrable (fun y ↦ (1 / 2 : ℝ) * dotProduct ξ (B.matQ.mulVec ξ) *
        (Real.sin (dotProduct ξ y) * gaussDensity m C y) +
      (1 / 2 : ℝ) * ∑ k : κ,
        (dotProduct (wN k) y) ^ 2 * Real.sin (dotProduct ξ y) * gaussDensity m C y) volume :=
    hi_3.add hi_4
  rw [hrew, integral_sub hi_12 hi_34, integral_add hi_1 hi_2,
    integral_add hi_3 hi_4, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hi_4k k,
    integral_dotProduct_mul_cos_gaussDensity hC, integral_cos_dotProduct_mul_gaussDensity hC,
    integral_sin_dotProduct_mul_gaussDensity hC]
  simp_rw [integral_dotProduct_sq_mul_sin_gaussDensity hC]
  have hwD_C : dotProduct wD (C.mulVec ξ) = dotProduct ξ (B.matD.mulVec (C.mulVec ξ)) :=
    (hwD (C.mulVec ξ)).symm
  have hwN_C (k : κ) : dotProduct (wN k) (C.mulVec ξ) =
      dotProduct ξ ((B.matN k).mulVec (C.mulVec ξ)) := (hwN k (C.mulVec ξ)).symm
  have hwN_wN (k : κ) : dotProduct (wN k) (C.mulVec (wN k)) =
      dotProduct ((B.matN k).mulVec ξ) (C.mulVec ((B.matN k).mulVec ξ)) := by
    dsimp only [wN]
    rw [B.matN_transpose hX k, Matrix.neg_mulVec, neg_dotProduct, Matrix.mulVec_neg,
      dotProduct_neg, neg_neg]
  simp_rw [hwD_C, ← hwD m, hwN_C, hwN_wN, ← hwN _ m]
  simp only [BoundaryLangevinDiffusion.charFunDriftCoeffRe_apply,
    BoundaryLangevinDiffusion.charFunDriftCoeffIm_apply, dotProduct_add]
  have hsum_split :
      ∑ k : κ, (((dotProduct ξ ((B.matN k).mulVec m)) ^ 2 +
          dotProduct ((B.matN k).mulVec ξ) (C.mulVec ((B.matN k).mulVec ξ)) -
          (dotProduct ξ ((B.matN k).mulVec (C.mulVec ξ))) ^ 2) * charFunIm ξ m C +
        2 * dotProduct ξ ((B.matN k).mulVec m) *
          dotProduct ξ ((B.matN k).mulVec (C.mulVec ξ)) * charFunRe ξ m C) =
      charFunIm ξ m C * (∑ k : κ,
          dotProduct ((B.matN k).mulVec ξ) (C.mulVec ((B.matN k).mulVec ξ)) -
        ∑ k : κ, ((-dotProduct ξ ((B.matN k).mulVec (C.mulVec ξ))) ^ 2 -
          (dotProduct ξ ((B.matN k).mulVec m)) ^ 2)) -
      2 * charFunRe ξ m C * ∑ k : κ, (-dotProduct ξ ((B.matN k).mulVec (C.mulVec ξ))) *
        dotProduct ξ ((B.matN k).mulVec m) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have h1 : (∑ k : κ, ((dotProduct ξ ((B.matN k).mulVec m)) ^ 2 +
          dotProduct ((B.matN k).mulVec ξ) (C.mulVec ((B.matN k).mulVec ξ)) -
          (dotProduct ξ ((B.matN k).mulVec (C.mulVec ξ))) ^ 2)) =
        ∑ k : κ, dotProduct ((B.matN k).mulVec ξ) (C.mulVec ((B.matN k).mulVec ξ)) -
        ∑ k : κ, ((-dotProduct ξ ((B.matN k).mulVec (C.mulVec ξ))) ^ 2 -
          (dotProduct ξ ((B.matN k).mulVec m)) ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : (∑ k : κ, 2 * dotProduct ξ ((B.matN k).mulVec m) *
          dotProduct ξ ((B.matN k).mulVec (C.mulVec ξ)) * charFunRe ξ m C) =
        -(2 * charFunRe ξ m C * ∑ k : κ, (-dotProduct ξ ((B.matN k).mulVec (C.mulVec ξ))) *
          dotProduct ξ ((B.matN k).mulVec m)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, h2]; ring
  rw [hsum_split]; ring

end CharFunAndBridge

/-! ### Section 2: Fourier Uniqueness and Gaussian Mixture Convolution Identity -/

section FourierUniquenessAndConvolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **Fourier uniqueness for continuous integrable functions on `ι → ℝ`**: if `g` is continuous,
Lebesgue-integrable, and has vanishing cosine and sine Fourier transforms at every frequency `ξ`,
then `g = 0` everywhere. -/
theorem eq_zero_of_continuous_integrable_charFun_zero {g : (ι → ℝ) → ℝ}
    (hg_cont : Continuous g) (hg_int : Integrable g volume)
    (hcos : ∀ ξ : ι → ℝ, ∫ y, Real.cos (dotProduct ξ y) * g y = 0)
    (hsin : ∀ ξ : ι → ℝ, ∫ y, Real.sin (dotProduct ξ y) * g y = 0) :
    ∀ y : ι → ℝ, g y = 0 := by
  classical
  let gpos : (ι → ℝ) → ℝ := fun y ↦ max (g y) 0
  let gneg : (ι → ℝ) → ℝ := fun y ↦ max (-g y) 0
  have hgpos_nn (y : ι → ℝ) : 0 ≤ gpos y := le_max_right _ _
  have hgneg_nn (y : ι → ℝ) : 0 ≤ gneg y := le_max_right _ _
  have hg_split (y : ι → ℝ) : gpos y - gneg y = g y := by
    dsimp only [gpos, gneg]
    rcases le_total 0 (g y) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hgpos_cont : Continuous gpos := hg_cont.max continuous_const
  have hgneg_cont : Continuous gneg := hg_cont.neg.max continuous_const
  have hgpos_int : Integrable gpos volume :=
    hg_int.norm.mono' hgpos_cont.aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hgpos_nn y), Real.norm_eq_abs]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have hgneg_int : Integrable gneg volume :=
    hg_int.norm.mono' hgneg_cont.aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hgneg_nn y), Real.norm_eq_abs]
      exact max_le (neg_le_abs _) (abs_nonneg _))
  let μpos : Measure (ι → ℝ) := volume.withDensity (fun y ↦ ENNReal.ofReal (gpos y))
  let μneg : Measure (ι → ℝ) := volume.withDensity (fun y ↦ ENNReal.ofReal (gneg y))
  have hfin_pos : IsFiniteMeasure μpos := ⟨by
    change (volume.withDensity (fun y ↦ ENNReal.ofReal (gpos y))) Set.univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hgpos_nn)).mp hgpos_int.hasFiniteIntegral⟩
  have hfin_neg : IsFiniteMeasure μneg := ⟨by
    change (volume.withDensity (fun y ↦ ENNReal.ofReal (gneg y))) Set.univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hgneg_nn)).mp hgneg_int.hasFiniteIntegral⟩
  have hcf_eq : charFunDual μpos = charFunDual μneg := by
    ext L
    let ξ : ι → ℝ := fun i ↦ L (Pi.single i (1 : ℝ))
    have hL (y : ι → ℝ) : L y = dotProduct ξ y := by
      have hy : y = ∑ i : ι, y i • Pi.single i (1 : ℝ) := by
        ext j; simp [Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct, ξ]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hchar_pos : charFunDual μpos L =
        ∫ y, (gpos y : ℂ) * Complex.exp (((dotProduct ξ y : ℝ) : ℂ) * Complex.I) := by
      rw [charFunDual_apply, integral_withDensity_eq_integral_toReal_smul
        hgpos_cont.measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hgpos_nn y), Complex.real_smul, hL y]
    have hchar_neg : charFunDual μneg L =
        ∫ y, (gneg y : ℂ) * Complex.exp (((dotProduct ξ y : ℝ) : ℂ) * Complex.I) := by
      rw [charFunDual_apply, integral_withDensity_eq_integral_toReal_smul
        hgneg_cont.measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hgneg_nn y), Complex.real_smul, hL y]
    have hi_pos : Integrable (fun y ↦ (gpos y : ℂ) *
        Complex.exp (((dotProduct ξ y : ℝ) : ℂ) * Complex.I)) volume :=
      hgpos_int.mono'
        (by have hc : Continuous (fun y : ι → ℝ ↦ (gpos y : ℂ) *
              Complex.exp (((dotProduct ξ y : ℝ) : ℂ) * Complex.I)) := by
              refine (Complex.continuous_ofReal.comp hgpos_cont).mul ?_
              simp only [dotProduct]; fun_prop
            exact hc.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
            Real.norm_eq_abs, abs_of_nonneg (hgpos_nn y)])
    have hi_neg : Integrable (fun y ↦ (gneg y : ℂ) *
        Complex.exp (((dotProduct ξ y : ℝ) : ℂ) * Complex.I)) volume :=
      hgneg_int.mono'
        (by have hc : Continuous (fun y : ι → ℝ ↦ (gneg y : ℂ) *
              Complex.exp (((dotProduct ξ y : ℝ) : ℂ) * Complex.I)) := by
              refine (Complex.continuous_ofReal.comp hgneg_cont).mul ?_
              simp only [dotProduct]; fun_prop
            exact hc.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
            Real.norm_eq_abs, abs_of_nonneg (hgneg_nn y)])
    have hdiff : charFunDual μpos L - charFunDual μneg L = 0 := by
      rw [hchar_pos, hchar_neg, ← integral_sub hi_pos hi_neg]
      have hsub_eq : (fun y ↦ (gpos y : ℂ) * Complex.exp (((dotProduct ξ y : ℝ) : ℂ) * Complex.I) -
            (gneg y : ℂ) * Complex.exp (((dotProduct ξ y : ℝ) : ℂ) * Complex.I)) =
          fun y ↦ (g y : ℂ) * Complex.exp (((dotProduct ξ y : ℝ) : ℂ) * Complex.I) :=
        funext fun y ↦ by rw [← sub_mul, ← Complex.ofReal_sub, hg_split y]
      rw [hsub_eq]
      have hi_g : Integrable (fun y ↦ (g y : ℂ) *
          Complex.exp (((dotProduct ξ y : ℝ) : ℂ) * Complex.I)) volume := by
        rw [← hsub_eq]; exact hi_pos.sub hi_neg
      apply Complex.ext
      · have hcomm := Complex.reCLM.integral_comp_comm hi_g
        simp only [Complex.reCLM_apply] at hcomm
        rw [← hcomm, Complex.zero_re]
        have hre : (fun y ↦ ((g y : ℂ) *
              Complex.exp (((dotProduct ξ y : ℝ) : ℂ) * Complex.I)).re) =
            fun y ↦ Real.cos (dotProduct ξ y) * g y := funext fun y ↦ by
          rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, mul_comm]
        rw [hre]; exact hcos ξ
      · have hcomm := Complex.imCLM.integral_comp_comm hi_g
        simp only [Complex.imCLM_apply] at hcomm
        rw [← hcomm, Complex.zero_im]
        have him : (fun y ↦ ((g y : ℂ) *
              Complex.exp (((dotProduct ξ y : ℝ) : ℂ) * Complex.I)).im) =
            fun y ↦ Real.sin (dotProduct ξ y) * g y := funext fun y ↦ by
          rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, mul_comm]
        rw [him]; exact hsin ξ
    exact sub_eq_zero.mp hdiff
  have hmeas_eq : μpos = μneg := Measure.ext_of_charFunDual hcf_eq
  intro y₀
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `g y₀ < 0`: on a small ball around `y₀`, `g y < g y₀ / 2 < 0`
    have hopen : IsOpen {y : ι → ℝ | g y < g y₀ / 2} :=
      isOpen_lt hg_cont continuous_const
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hopen y₀ (show g y₀ < g y₀ / 2 by linarith)
    have hpos_zero : μpos (Metric.ball y₀ r) = 0 := by
      rw [withDensity_apply _ Metric.isOpen_ball.measurableSet]
      refine setLIntegral_eq_zero Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
      have hgy : g y < g y₀ / 2 := hball hy
      have hgy0 : g y < 0 := by linarith
      simp [gpos, max_eq_right hgy0.le]
    have hneg_pos : 0 < μneg (Metric.ball y₀ r) := by
      rw [withDensity_apply _ Metric.isOpen_ball.measurableSet]
      have hle : ENNReal.ofReal (-g y₀ / 2) * volume (Metric.ball y₀ r) ≤
          ∫⁻ y in Metric.ball y₀ r, ENNReal.ofReal (gneg y) := by
        calc ENNReal.ofReal (-g y₀ / 2) * volume (Metric.ball y₀ r)
            = ∫⁻ _y in Metric.ball y₀ r, ENNReal.ofReal (-g y₀ / 2) := by
              rw [setLIntegral_const]
          _ ≤ ∫⁻ y in Metric.ball y₀ r, ENNReal.ofReal (gneg y) := by
              refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
              refine ENNReal.ofReal_le_ofReal ?_
              have hgy : g y < g y₀ / 2 := hball hy
              exact le_max_of_le_left (by linarith)
      exact lt_of_lt_of_le
        (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
          (Metric.measure_ball_pos volume y₀ hr_pos).ne') hle
    rw [hmeas_eq] at hpos_zero
    exact hneg_pos.ne' hpos_zero
  · -- `g y₀ > 0`: on a small ball around `y₀`, `g y > g y₀ / 2 > 0`
    have hopen : IsOpen {y : ι → ℝ | g y₀ / 2 < g y} :=
      isOpen_lt continuous_const hg_cont
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hopen y₀ (show g y₀ / 2 < g y₀ by linarith)
    have hneg_zero : μneg (Metric.ball y₀ r) = 0 := by
      rw [withDensity_apply _ Metric.isOpen_ball.measurableSet]
      refine setLIntegral_eq_zero Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
      have hgy : g y₀ / 2 < g y := hball hy
      have hgy0 : 0 < g y := by linarith
      simp [gneg, max_eq_right (by linarith : -g y ≤ 0)]
    have hpos_pos : 0 < μpos (Metric.ball y₀ r) := by
      rw [withDensity_apply _ Metric.isOpen_ball.measurableSet]
      have hle : ENNReal.ofReal (g y₀ / 2) * volume (Metric.ball y₀ r) ≤
          ∫⁻ y in Metric.ball y₀ r, ENNReal.ofReal (gpos y) := by
        calc ENNReal.ofReal (g y₀ / 2) * volume (Metric.ball y₀ r)
            = ∫⁻ _y in Metric.ball y₀ r, ENNReal.ofReal (g y₀ / 2) := by
              rw [setLIntegral_const]
          _ ≤ ∫⁻ y in Metric.ball y₀ r, ENNReal.ofReal (gpos y) := by
              refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
              refine ENNReal.ofReal_le_ofReal ?_
              have hgy : g y₀ / 2 < g y := hball hy
              exact le_max_of_le_left (by linarith)
      exact lt_of_lt_of_le
        (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
          (Metric.measure_ball_pos volume y₀ hr_pos).ne') hle
    rw [← hmeas_eq] at hneg_zero
    exact hpos_pos.ne' hneg_zero

omit [DecidableEq ι] in
lemma posDef_smul_mul_transpose_add (T : ℝ≥0) (Φ : Matrix ι ι ℝ) {C : Matrix ι ι ℝ}
    (hC : C.PosDef) :
    ((T : ℝ) • (Φ * Φᵀ) + C).PosDef := by
  have h1 : ((T : ℝ) • (Φ * Φᵀ)).PosSemidef := by
    have hbase : (Φ * Φᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose Φ
    exact hbase.smul T.coe_nonneg
  exact Matrix.PosDef.posSemidef_add h1 hC

/-- **Gaussian mixture convolution identity**: pushing `gaussianRefMeasure ι T` forward through the
Gaussian transition kernel `x ↦ N(Φ x + b, C)` yields `N(b, T Φ Φᵀ + C)`. -/
theorem integral_gaussDensity_gaussianRefMeasure_eq (T : ℝ≥0) (Φ : Matrix ι ι ℝ) (b : ι → ℝ)
    {C : Matrix ι ι ℝ} (hC : C.PosDef) (y : ι → ℝ) :
    ∫ x, gaussDensity (Φ.mulVec x + b) C y ∂(gaussianRefMeasure ι T) =
      gaussDensity b ((T : ℝ) • (Φ * Φᵀ) + C) y := by
  let S := (T : ℝ) • (Φ * Φᵀ) + C
  have hS : S.PosDef := posDef_smul_mul_transpose_add T Φ hC
  let lhs : (ι → ℝ) → ℝ := fun z ↦
    ∫ x, gaussDensity (Φ.mulVec x + b) C z ∂(gaussianRefMeasure ι T)
  let rhs : (ι → ℝ) → ℝ := gaussDensity b S
  have hgauss_le (x z : ι → ℝ) : gaussDensity (Φ.mulVec x + b) C z ≤
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (Real.sqrt C.det)⁻¹ := by
    rw [gaussDensity_apply]
    have hq_nn : 0 ≤ dotProduct (z - (Φ.mulVec x + b)) (C⁻¹.mulVec (z - (Φ.mulVec x + b))) := by
      have := hC.inv.posSemidef.dotProduct_mulVec_nonneg (z - (Φ.mulVec x + b))
      simpa [star_trivial] using this
    have hexp : Real.exp (-(1 / 2 : ℝ) *
        dotProduct (z - (Φ.mulVec x + b)) (C⁻¹.mulVec (z - (Φ.mulVec x + b)))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    exact mul_le_of_le_one_right (by have := hC.det_pos; positivity) hexp
  have hjoint_cont : Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦
      gaussDensity (Φ.mulVec p.2 + b) C p.1) := by
    have hshift : (fun p : (ι → ℝ) × (ι → ℝ) ↦ gaussDensity (Φ.mulVec p.2 + b) C p.1) =
        fun p ↦ gaussDensity 0 C (p.1 - (Matrix.mulVecLin Φ).toContinuousLinearMap p.2 - b) := by
      ext ⟨z, x⟩
      simp only [gaussDensity_apply, sub_zero, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply, sub_add_eq_sub_sub]
    rw [hshift]
    exact (contDiff_gaussDensity 0 C).continuous.comp
      ((continuous_fst.sub ((Matrix.mulVecLin Φ).toContinuousLinearMap.continuous.comp
        continuous_snd)).sub continuous_const)
  have hlhs_cont : Continuous lhs := by
    refine continuous_of_dominated
      (bound := fun _ : ι → ℝ ↦ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (Real.sqrt C.det)⁻¹)
      (fun z ↦ (hjoint_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun z ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (gaussDensity_nonneg hC z)]
        exact hgauss_le x z)
      (integrable_const _)
      (ae_of_all _ fun x ↦ hjoint_cont.comp (continuous_id.prodMk continuous_const))
  have hrhs_cont : Continuous rhs := (contDiff_gaussDensity b S).continuous
  have hprod_int : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦
      gaussDensity (Φ.mulVec p.2 + b) C p.1) (volume.prod (gaussianRefMeasure ι T)) := by
    refine (integrable_prod_iff' hjoint_cont.aestronglyMeasurable).mpr ?_
    refine ⟨ae_of_all _ fun x ↦ integrable_gaussDensity (m := Φ.mulVec x + b) hC, ?_⟩
    have heq : (fun x : ι → ℝ ↦ ∫ z, ‖gaussDensity (Φ.mulVec x + b) C z‖) = fun _ ↦ 1 :=
      funext fun x ↦ by
        simp_rw [Real.norm_eq_abs, abs_of_nonneg (gaussDensity_nonneg hC _)]
        exact integral_gaussDensity hC
    rw [heq]; exact integrable_const (1 : ℝ)
  have hlhs_int : Integrable lhs volume := hprod_int.integral_prod_left
  have hrhs_int : Integrable rhs volume := integrable_gaussDensity hS
  have hquad_S (ξ : ι → ℝ) : dotProduct ξ (S.mulVec ξ) =
      (T : ℝ) * dotProduct (Φᵀ.mulVec ξ) (Φᵀ.mulVec ξ) + dotProduct ξ (C.mulVec ξ) := by
    dsimp only [S]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hcos_eq (ξ : ι → ℝ) : ∫ z, Real.cos (dotProduct ξ z) * (lhs z - rhs z) = 0 := by
    have hdot_cont : Continuous (fun z : ι → ℝ ↦ dotProduct ξ z) := (dualDotCLM ξ).continuous
    have hprod_c : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦
        Real.cos (dotProduct ξ p.1) * gaussDensity (Φ.mulVec p.2 + b) C p.1)
        (volume.prod (gaussianRefMeasure ι T)) :=
      hprod_int.mono'
        (((Real.continuous_cos.comp (hdot_cont.comp continuous_fst)).mul
          hjoint_cont).aestronglyMeasurable)
        (ae_of_all _ fun p ↦ by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (gaussDensity_nonneg hC p.1)]
          exact mul_le_of_le_one_left (gaussDensity_nonneg hC p.1) (Real.abs_cos_le_one _))
    have hlhs_c : Integrable (fun z ↦ Real.cos (dotProduct ξ z) * lhs z) volume :=
      hlhs_int.norm.mono'
        (((Real.continuous_cos.comp hdot_cont).mul hlhs_cont).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by
          rw [norm_mul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _)
            (Real.abs_cos_le_one _))
    have hrhs_c : Integrable (fun z ↦ Real.cos (dotProduct ξ z) * rhs z) volume :=
      hrhs_int.norm.mono'
        (((Real.continuous_cos.comp hdot_cont).mul hrhs_cont).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by
          rw [norm_mul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _)
            (Real.abs_cos_le_one _))
    have hsub : (fun z ↦ Real.cos (dotProduct ξ z) * (lhs z - rhs z)) =
        fun z ↦ Real.cos (dotProduct ξ z) * lhs z - Real.cos (dotProduct ξ z) * rhs z :=
      funext fun z ↦ mul_sub _ _ _
    rw [hsub, integral_sub hlhs_c hrhs_c, integral_cos_dotProduct_mul_gaussDensity hS ξ]
    have hfub : ∫ z, Real.cos (dotProduct ξ z) * lhs z =
        ∫ x, (∫ z, Real.cos (dotProduct ξ z) * gaussDensity (Φ.mulVec x + b) C z)
          ∂(gaussianRefMeasure ι T) := by
      have h1 : (fun z ↦ Real.cos (dotProduct ξ z) * lhs z) =
          fun z ↦ ∫ x, Real.cos (dotProduct ξ z) * gaussDensity (Φ.mulVec x + b) C z
            ∂(gaussianRefMeasure ι T) := funext fun z ↦ (integral_const_mul _ _).symm
      rw [h1, ← integral_prod _ hprod_c, integral_prod_symm _ hprod_c]
    rw [hfub]
    simp_rw [integral_cos_dotProduct_mul_gaussDensity hC ξ, charFunRe_apply]
    rw [integral_const_mul]
    set v : ι → ℝ := Φᵀ.mulVec ξ
    have hv_cont : Continuous (fun x : ι → ℝ ↦ dotProduct v x) := (dualDotCLM v).continuous
    have hcos_x : (fun x ↦ Real.cos (dotProduct ξ (Φ.mulVec x + b))) =
        fun x ↦ Real.cos (dotProduct ξ b) * Real.cos (dotProduct v x) -
          Real.sin (dotProduct ξ b) * Real.sin (dotProduct v x) := funext fun x ↦ by
      have hd : dotProduct ξ (Φ.mulVec x + b) = dotProduct ξ b + dotProduct v x := by
        rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, add_comm]
      rw [hd, Real.cos_add]
    rw [hcos_x, integral_sub
      (integrable_gaussianRefMeasure_of_hasPolynomialGrowth T
        (F := fun x ↦ Real.cos (dotProduct ξ b) * Real.cos (dotProduct v x))
        (continuous_const.mul (Real.continuous_cos.comp hv_cont))
        ((hasPolynomialGrowth_cos_dotProduct v).const_mul _))
      (integrable_gaussianRefMeasure_of_hasPolynomialGrowth T
        (F := fun x ↦ Real.sin (dotProduct ξ b) * Real.sin (dotProduct v x))
        (continuous_const.mul (Real.continuous_sin.comp hv_cont))
        ((hasPolynomialGrowth_sin_dotProduct v).const_mul _)),
      integral_const_mul, integral_const_mul,
      integral_cos_dotProduct_gaussianRefMeasure, integral_sin_dotProduct_gaussianRefMeasure]
    simp only [mul_zero, sub_zero, hquad_S]
    have hexp : Real.exp (-(1 / 2 : ℝ) * dotProduct ξ (C.mulVec ξ)) *
          (Real.cos (dotProduct ξ b) * Real.exp (-(1 / 2 : ℝ) * (T : ℝ) * dotProduct v v)) =
        Real.exp (-(1 / 2 : ℝ) * ((T : ℝ) * dotProduct v v + dotProduct ξ (C.mulVec ξ))) *
          Real.cos (dotProduct ξ b) := by
      calc Real.exp (-(1 / 2 : ℝ) * dotProduct ξ (C.mulVec ξ)) *
              (Real.cos (dotProduct ξ b) * Real.exp (-(1 / 2 : ℝ) * (T : ℝ) * dotProduct v v))
          = (Real.exp (-(1 / 2 : ℝ) * dotProduct ξ (C.mulVec ξ)) *
              Real.exp (-(1 / 2 : ℝ) * (T : ℝ) * dotProduct v v)) * Real.cos (dotProduct ξ b) := by
            ring
        _ = Real.exp (-(1 / 2 : ℝ) * ((T : ℝ) * dotProduct v v + dotProduct ξ (C.mulVec ξ))) *
              Real.cos (dotProduct ξ b) := by
            rw [← Real.exp_add]; congr 2; ring
    rw [hexp, sub_self]
  have hsin_eq (ξ : ι → ℝ) : ∫ z, Real.sin (dotProduct ξ z) * (lhs z - rhs z) = 0 := by
    have hdot_cont : Continuous (fun z : ι → ℝ ↦ dotProduct ξ z) := (dualDotCLM ξ).continuous
    have hprod_s : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦
        Real.sin (dotProduct ξ p.1) * gaussDensity (Φ.mulVec p.2 + b) C p.1)
        (volume.prod (gaussianRefMeasure ι T)) :=
      hprod_int.mono'
        (((Real.continuous_sin.comp (hdot_cont.comp continuous_fst)).mul
          hjoint_cont).aestronglyMeasurable)
        (ae_of_all _ fun p ↦ by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (gaussDensity_nonneg hC p.1)]
          exact mul_le_of_le_one_left (gaussDensity_nonneg hC p.1) (Real.abs_sin_le_one _))
    have hlhs_s : Integrable (fun z ↦ Real.sin (dotProduct ξ z) * lhs z) volume :=
      hlhs_int.norm.mono'
        (((Real.continuous_sin.comp hdot_cont).mul hlhs_cont).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by
          rw [norm_mul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _)
            (Real.abs_sin_le_one _))
    have hrhs_s : Integrable (fun z ↦ Real.sin (dotProduct ξ z) * rhs z) volume :=
      hrhs_int.norm.mono'
        (((Real.continuous_sin.comp hdot_cont).mul hrhs_cont).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by
          rw [norm_mul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _)
            (Real.abs_sin_le_one _))
    have hsub : (fun z ↦ Real.sin (dotProduct ξ z) * (lhs z - rhs z)) =
        fun z ↦ Real.sin (dotProduct ξ z) * lhs z - Real.sin (dotProduct ξ z) * rhs z :=
      funext fun z ↦ mul_sub _ _ _
    rw [hsub, integral_sub hlhs_s hrhs_s, integral_sin_dotProduct_mul_gaussDensity hS ξ]
    have hfub : ∫ z, Real.sin (dotProduct ξ z) * lhs z =
        ∫ x, (∫ z, Real.sin (dotProduct ξ z) * gaussDensity (Φ.mulVec x + b) C z)
          ∂(gaussianRefMeasure ι T) := by
      have h1 : (fun z ↦ Real.sin (dotProduct ξ z) * lhs z) =
          fun z ↦ ∫ x, Real.sin (dotProduct ξ z) * gaussDensity (Φ.mulVec x + b) C z
            ∂(gaussianRefMeasure ι T) := funext fun z ↦ (integral_const_mul _ _).symm
      rw [h1, ← integral_prod _ hprod_s, integral_prod_symm _ hprod_s]
    rw [hfub]
    simp_rw [integral_sin_dotProduct_mul_gaussDensity hC ξ, charFunIm_apply]
    rw [integral_const_mul]
    set v : ι → ℝ := Φᵀ.mulVec ξ
    have hv_cont : Continuous (fun x : ι → ℝ ↦ dotProduct v x) := (dualDotCLM v).continuous
    have hsin_x : (fun x ↦ Real.sin (dotProduct ξ (Φ.mulVec x + b))) =
        fun x ↦ Real.sin (dotProduct ξ b) * Real.cos (dotProduct v x) +
          Real.cos (dotProduct ξ b) * Real.sin (dotProduct v x) := funext fun x ↦ by
      have hd : dotProduct ξ (Φ.mulVec x + b) = dotProduct ξ b + dotProduct v x := by
        rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, add_comm]
      rw [hd, Real.sin_add]
    rw [hsin_x, integral_add
      (integrable_gaussianRefMeasure_of_hasPolynomialGrowth T
        (F := fun x ↦ Real.sin (dotProduct ξ b) * Real.cos (dotProduct v x))
        (continuous_const.mul (Real.continuous_cos.comp hv_cont))
        ((hasPolynomialGrowth_cos_dotProduct v).const_mul _))
      (integrable_gaussianRefMeasure_of_hasPolynomialGrowth T
        (F := fun x ↦ Real.cos (dotProduct ξ b) * Real.sin (dotProduct v x))
        (continuous_const.mul (Real.continuous_sin.comp hv_cont))
        ((hasPolynomialGrowth_sin_dotProduct v).const_mul _)),
      integral_const_mul, integral_const_mul,
      integral_cos_dotProduct_gaussianRefMeasure, integral_sin_dotProduct_gaussianRefMeasure]
    simp only [mul_zero, add_zero, hquad_S]
    have hexp : Real.exp (-(1 / 2 : ℝ) * dotProduct ξ (C.mulVec ξ)) *
          (Real.sin (dotProduct ξ b) * Real.exp (-(1 / 2 : ℝ) * (T : ℝ) * dotProduct v v)) =
        Real.exp (-(1 / 2 : ℝ) * ((T : ℝ) * dotProduct v v + dotProduct ξ (C.mulVec ξ))) *
          Real.sin (dotProduct ξ b) := by
      calc Real.exp (-(1 / 2 : ℝ) * dotProduct ξ (C.mulVec ξ)) *
              (Real.sin (dotProduct ξ b) * Real.exp (-(1 / 2 : ℝ) * (T : ℝ) * dotProduct v v))
          = (Real.exp (-(1 / 2 : ℝ) * dotProduct ξ (C.mulVec ξ)) *
              Real.exp (-(1 / 2 : ℝ) * (T : ℝ) * dotProduct v v)) * Real.sin (dotProduct ξ b) := by
            ring
        _ = Real.exp (-(1 / 2 : ℝ) * ((T : ℝ) * dotProduct v v + dotProduct ξ (C.mulVec ξ))) *
              Real.sin (dotProduct ξ b) := by
            rw [← Real.exp_add]; congr 2; ring
    rw [hexp, sub_self]
  have hzero := eq_zero_of_continuous_integrable_charFun_zero
    (hlhs_cont.sub hrhs_cont) (hlhs_int.sub hrhs_int) hcos_eq hsin_eq y
  exact sub_eq_zero.mp hzero

end FourierUniquenessAndConvolution

end ProbabilityTheory
