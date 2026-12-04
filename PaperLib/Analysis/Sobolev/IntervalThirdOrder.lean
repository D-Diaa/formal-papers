module

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Interval

import PaperLib.Analysis.Sobolev.IntervalDirichletCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Third-Order One-Dimensional Interval Sobolev Calculus

This module develops the third-order Hilbert Sobolev calculus on bounded open intervals `(a, b)`
(`a < b`) in `IntervalH3 a b = TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 3`:

1. **Bounded linear derivative operators on `H³(a, b)`**: the first-derivative projection
   `firstDerivW22L : H³(a, b) →L[ℝ] H²(a, b)`, second-derivative projection
   `secondDerivW1pL : H³(a, b) →L[ℝ] H¹(a, b)`, and third-derivative projection
   `thirdDerivLpL : H³(a, b) →L[ℝ] L²(a, b)`, together with almost-everywhere identities and the
   exact norm identification `‖Wkp.iteratedGradient 2 u‖ = ‖thirdDerivLpL a b u‖`.
2. **Continuous representatives up to second order**: continuous linear maps
   `valRepH3L`, `derivRepH3L`, `secondDerivRepH3L : H³(a, b) →L[ℝ] C([a, b], ℝ)` agreeing almost
   everywhere on `(a, b)` with `u`, `u'`, and `u''`, together with boundary vanishing of
   `valRepH3L` on `H³(a, b) ∩ H¹₀(a, b)`.
3. **Threefold integration by parts, Morawetz identity, and graph-norm control**: general and
   self-pairing threefold integration by parts, the affine-weight Morawetz multiplier identity on
   `H³(a, b) ∩ H¹₀(a, b)`, and Ehrling control of the `H³(a, b)` norm by
   `‖u‖_{L²} + ‖u'''‖_{L²}`.
4. **Rosier four-boundary-condition spectral vanishing theorem**: if `(u, v) ∈ H³(a, b)²` is a
   complex eigenpair of `c ∂ₓ³` (`c ≠ 0`) with `u, v ∈ H¹₀(a, b)` and
   `u'(a) = u'(b) = v'(a) = v'(b) = 0`, then `u = 0` and `v = 0`.

## Main declarations

* `IntervalSobolev.IntervalH3`, `IntervalSobolev.secondDerivW1pL`,
  `IntervalSobolev.firstDerivW22L`, `IntervalSobolev.thirdDerivLpL`: third-order Sobolev space
  and derivative operators on `(a, b)`.
* `IntervalSobolev.valRepH3L`, `IntervalSobolev.derivRepH3L`,
  `IntervalSobolev.secondDerivRepH3L`: continuous boundary-trace representatives on `[a, b]`.
* `IntervalSobolev.setIntegral_thirdDerivLpL_mul_value`,
  `IntervalSobolev.setIntegral_thirdDerivLpL_mul_value_self_of_mem_w1p0`: threefold integration by
  parts on `H³(a, b)`.
* `IntervalSobolev.setIntegral_affine_mul_value_mul_thirdDerivLpL_of_mem_w1p0`: affine-weighted
  Morawetz identity on `H³(a, b) ∩ H¹₀(a, b)`.
* `IntervalSobolev.exists_norm_intervalH3_le_add_norm_thirdDerivLpL`: graph-norm bound by
  `‖u‖_{L²} + ‖u'''‖_{L²}`.
* `IntervalSobolev.eq_zero_of_thirdDeriv_complex_eigenpair_of_four_bc`: Rosier four-boundary
  condition complex-eigenpair vanishing theorem.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal Gradient InnerProductSpace Interval Real Topology
open TauCeti

namespace IntervalSobolev

/-! ### Third-Order 1D Sobolev Space `IntervalH3` and Derivative Operators -/

section ThirdOrderOperators

/-- The third-order Hilbert Sobolev space `H³(a, b) = W^{3,2}(a, b)` on the open interval
`(a, b) ⊂ ℝ`. -/
abbrev IntervalH3 (a b : ℝ) : Type :=
  Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 3

private def evalOneCLM : IteratedGradient ℝ 1 →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)

private lemma evalOneCLM_apply (A : IteratedGradient ℝ 1) : evalOneCLM A = A 1 := (rfl)

private def evalOuterOneCLM : IteratedGradient ℝ 2 →L[ℝ] IteratedGradient ℝ 1 :=
  ContinuousLinearMap.apply ℝ (IteratedGradient ℝ 1) (1 : ℝ)

private lemma evalOuterOneCLM_apply (B : IteratedGradient ℝ 2) :
    evalOuterOneCLM B = B 1 := (rfl)

private def evalOneTwiceCLM : IteratedGradient ℝ 2 →L[ℝ] ℝ :=
  evalOneCLM.comp evalOuterOneCLM

private lemma evalOneTwiceCLM_apply (B : IteratedGradient ℝ 2) :
    evalOneTwiceCLM B = B 1 1 := (rfl)

private lemma norm_evalOneCLM_le : ‖evalOneCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
  rw [one_mul, evalOneCLM_apply]
  simpa only [Real.norm_eq_abs, norm_one, mul_one] using A.le_opNorm (1 : ℝ)

private lemma norm_evalOuterOneCLM_le : ‖evalOuterOneCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦ ?_
  rw [one_mul, evalOuterOneCLM_apply]
  simpa only [norm_one, mul_one] using B.le_opNorm (1 : ℝ)

private lemma norm_evalOneTwiceCLM_le : ‖evalOneTwiceCLM‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  nlinarith [norm_evalOneCLM_le, norm_evalOuterOneCLM_le, norm_nonneg evalOuterOneCLM]

/-- Helper constructing the weak second derivative `u'' ∈ W^{1,2}(a, b)` of
`u ∈ H³(a, b)`. -/
private def secondDerivW1pFun {a b : ℝ} (u : IntervalH3 a b) :
    W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
  let g : Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    W1p.gradient (Wkp.derivW1pL a b 2 (Wkp.lowerOrder 2 u))
  let h : Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    evalOneTwiceCLM.compLpL 2 (volume.restrict (Ioo a b)) (Wkp.iteratedGradient 2 u)
  have hweak : HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g (fun x ↦ innerSL ℝ (h x)) := by
    have hH := (Wkp.hasWeakFDerivOn_iteratedGradient 1 u).clm_comp evalOneCLM
    refine (hH.congr_ae ?_).congr_ae_deriv ?_
    · exact (Wkp.gradient_derivW1pL_ae (Wkp.lowerOrder 2 u)).symm
    · filter_upwards [evalOneTwiceCLM.coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := 2)
        (Wkp.iteratedGradient 2 u)] with x hx
      refine ContinuousLinearMap.ext fun v ↦ ?_
      rw [ContinuousLinearMap.comp_apply, hx, evalOneTwiceCLM_apply, innerSL_apply_apply,
        real_inner_eq_re_inner, RCLike.re_to_real]
      have hv : Wkp.iteratedGradient 2 u x v = v • Wkp.iteratedGradient 2 u x 1 := by
        simpa only [smul_eq_mul, mul_one] using map_smul (Wkp.iteratedGradient 2 u x) v (1 : ℝ)
      rw [evalOneCLM_apply, hv, smul_apply, smul_eq_mul]
      simp only [RCLike.inner_apply, conj_trivial]
  W1p.mk g h hweak

private lemma value_secondDerivW1pFun {a b : ℝ} (u : IntervalH3 a b) :
    W1p.value (secondDerivW1pFun u) =
      W1p.gradient (Wkp.derivW1pL a b 2 (Wkp.lowerOrder 2 u)) :=
  W1p.value_mk _ _ _

private lemma gradient_secondDerivW1pFun {a b : ℝ} (u : IntervalH3 a b) :
    W1p.gradient (secondDerivW1pFun u) =
      evalOneTwiceCLM.compLpL 2 (volume.restrict (Ioo a b)) (Wkp.iteratedGradient 2 u) :=
  W1p.gradient_mk _ _ _

/-- **Bounded linear second-derivative operator `H³(a, b) →L[ℝ] H¹(a, b)`.**
Sends `u ∈ IntervalH3 a b` to `u'' ∈ W^{1,2}(a, b)`, with value `x ↦ u''(x)(1)` and weak
gradient `x ↦ u'''(x)(1)(1)`. -/
def secondDerivW1pL (a b : ℝ) : IntervalH3 a b →L[ℝ] W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
  LinearMap.mkContinuous
    { toFun := secondDerivW1pFun
      map_add' := fun u v ↦ by
        apply W1p.ext_value
        rw [value_secondDerivW1pFun (u + v), ← W1p.valueL_apply (secondDerivW1pFun u + _),
          map_add, W1p.valueL_apply, W1p.valueL_apply, value_secondDerivW1pFun u,
          value_secondDerivW1pFun v, ← Wkp.lowerOrderL_apply 2 (u + v), map_add, map_add,
          W1p.gradient_add, Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply]
      map_smul' := fun c u ↦ by
        apply W1p.ext_value
        rw [RingHom.id_apply, value_secondDerivW1pFun (c • u),
          ← W1p.valueL_apply (c • secondDerivW1pFun u), map_smul, W1p.valueL_apply,
          value_secondDerivW1pFun u, ← Wkp.lowerOrderL_apply 2 (c • u), map_smul, map_smul,
          ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply, Wkp.lowerOrderL_apply] }
    3 fun u ↦ by
      have hv : ‖W1p.value (secondDerivW1pFun u)‖ ≤ 2 * ‖u‖ := by
        rw [value_secondDerivW1pFun]
        calc ‖W1p.gradient (Wkp.derivW1pL a b 2 (Wkp.lowerOrder 2 u))‖
            ≤ ‖Wkp.derivW1pL a b 2 (Wkp.lowerOrder 2 u)‖ := W1p.norm_gradient_le _
          _ ≤ ‖Wkp.derivW1pL a b 2‖ * ‖Wkp.lowerOrder 2 u‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ 2 * ‖Wkp.lowerOrder 2 u‖ :=
              mul_le_mul_of_nonneg_right Wkp.norm_derivW1pL_le (norm_nonneg _)
          _ ≤ 2 * ‖u‖ := mul_le_mul_of_nonneg_left (Wkp.norm_lowerOrder_le 2 u) zero_le_two
      have hg : ‖W1p.gradient (secondDerivW1pFun u)‖ ≤ ‖u‖ := by
        rw [gradient_secondDerivW1pFun]
        have hcomp : ‖evalOneTwiceCLM.compLpL 2 (volume.restrict (Ioo a b))‖ ≤ 1 :=
          (ContinuousLinearMap.norm_compLpL_le (p := 2) (μ := volume.restrict (Ioo a b))
            (L := evalOneTwiceCLM)).trans norm_evalOneTwiceCLM_le
        calc ‖evalOneTwiceCLM.compLpL 2 (volume.restrict (Ioo a b))
                (Wkp.iteratedGradient 2 u)‖
            ≤ ‖evalOneTwiceCLM.compLpL 2 (volume.restrict (Ioo a b))‖ *
                ‖Wkp.iteratedGradient 2 u‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖Wkp.iteratedGradient 2 u‖ :=
              mul_le_mul_of_nonneg_right hcomp (norm_nonneg _)
          _ ≤ ‖u‖ := by rw [one_mul]; exact Wkp.norm_iteratedGradient_le 2 u
      change ‖secondDerivW1pFun u‖ ≤ 3 * ‖u‖
      linarith [W1p.norm_le_norm_value_add_norm_gradient (secondDerivW1pFun u)]

/-- Helper constructing the weak first derivative `u' ∈ W^{2,2}(a, b)` of
`u ∈ H³(a, b)`. -/
private def firstDerivW22Fun {a b : ℝ} (u : IntervalH3 a b) :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 :=
  let w₁ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 1 := Wkp.derivW1pL a b 2 (Wkp.lowerOrder 2 u)
  let D : Lp (IteratedGradient ℝ 1) 2 (volume.restrict (Ioo a b)) :=
    evalOuterOneCLM.compLpL 2 (volume.restrict (Ioo a b)) (Wkp.iteratedGradient 2 u)
  have hD : HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (Wkp.iteratedGradient 0 w₁) D := by
    rw [Wkp.iteratedGradient_zero w₁]
    have hH := (Wkp.hasWeakFDerivOn_iteratedGradient 1 u).clm_comp evalOneCLM
    refine (hH.congr_ae (Wkp.gradient_derivW1pL_ae (Wkp.lowerOrder 2 u)).symm).congr_ae_deriv ?_
    filter_upwards [evalOuterOneCLM.coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := 2)
      (Wkp.iteratedGradient 2 u)] with x hx
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [hx, evalOuterOneCLM_apply, ContinuousLinearMap.comp_apply, evalOneCLM_apply]
    have hv : Wkp.iteratedGradient 2 u x v = v • Wkp.iteratedGradient 2 u x 1 := by
      simpa only [smul_eq_mul, mul_one] using map_smul (Wkp.iteratedGradient 2 u x) v (1 : ℝ)
    have hv' : Wkp.iteratedGradient 2 u x 1 v = v • Wkp.iteratedGradient 2 u x 1 1 := by
      simpa only [smul_eq_mul, mul_one] using map_smul (Wkp.iteratedGradient 2 u x 1) v (1 : ℝ)
    rw [hv, hv', smul_apply]
  Wkp.mk 0 w₁ D hD

private lemma lowerOrder_firstDerivW22Fun {a b : ℝ} (u : IntervalH3 a b) :
    Wkp.lowerOrder 1 (firstDerivW22Fun u) = Wkp.derivW1pL a b 2 (Wkp.lowerOrder 2 u) :=
  Wkp.lowerOrder_mk 0 _ _ _

private lemma iteratedGradient_firstDerivW22Fun {a b : ℝ} (u : IntervalH3 a b) :
    Wkp.iteratedGradient 1 (firstDerivW22Fun u) =
      evalOuterOneCLM.compLpL 2 (volume.restrict (Ioo a b)) (Wkp.iteratedGradient 2 u) :=
  Wkp.iteratedGradient_mk 0 _ _ _

private lemma value_firstDerivW22Fun {a b : ℝ} (u : IntervalH3 a b) :
    Wkp.value 2 (firstDerivW22Fun u) =
      W1p.value (Wkp.derivW1pL a b 2 (Wkp.lowerOrder 2 u)) := by
  rw [← Wkp.value_lowerOrder_one, lowerOrder_firstDerivW22Fun]

/-- **Bounded linear first-derivative operator `H³(a, b) →L[ℝ] H²(a, b)`.**
Sends `u ∈ IntervalH3 a b` to `u' ∈ W^{2,2}(a, b)`. -/
def firstDerivW22L (a b : ℝ) : IntervalH3 a b →L[ℝ] Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 :=
  LinearMap.mkContinuous
    { toFun := firstDerivW22Fun
      map_add' := fun u v ↦ by
        apply Wkp.ext 2
        rw [Wkp.value_add, value_firstDerivW22Fun (u + v), value_firstDerivW22Fun u,
          value_firstDerivW22Fun v, ← Wkp.lowerOrderL_apply 2 (u + v), map_add, map_add,
          ← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply,
          Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply]
      map_smul' := fun c u ↦ by
        apply Wkp.ext 2
        rw [RingHom.id_apply, Wkp.value_smul, value_firstDerivW22Fun (c • u),
          value_firstDerivW22Fun u, ← Wkp.lowerOrderL_apply 2 (c • u), map_smul, map_smul,
          ← W1p.valueL_apply, map_smul, W1p.valueL_apply, Wkp.lowerOrderL_apply] }
    3 fun u ↦ by
      have h1 : ‖Wkp.lowerOrder 1 (firstDerivW22Fun u)‖ ≤ 2 * ‖u‖ := by
        rw [lowerOrder_firstDerivW22Fun]
        calc ‖Wkp.derivW1pL a b 2 (Wkp.lowerOrder 2 u)‖
            ≤ ‖Wkp.derivW1pL a b 2‖ * ‖Wkp.lowerOrder 2 u‖ :=
                ContinuousLinearMap.le_opNorm _ _
          _ ≤ 2 * ‖Wkp.lowerOrder 2 u‖ :=
              mul_le_mul_of_nonneg_right Wkp.norm_derivW1pL_le (norm_nonneg _)
          _ ≤ 2 * ‖u‖ := mul_le_mul_of_nonneg_left (Wkp.norm_lowerOrder_le 2 u) zero_le_two
      have h2 : ‖Wkp.iteratedGradient 1 (firstDerivW22Fun u)‖ ≤ ‖u‖ := by
        rw [iteratedGradient_firstDerivW22Fun]
        have hcomp : ‖evalOuterOneCLM.compLpL 2 (volume.restrict (Ioo a b))‖ ≤ 1 :=
          (ContinuousLinearMap.norm_compLpL_le (p := 2) (μ := volume.restrict (Ioo a b))
            (L := evalOuterOneCLM)).trans norm_evalOuterOneCLM_le
        calc ‖evalOuterOneCLM.compLpL 2 (volume.restrict (Ioo a b))
                (Wkp.iteratedGradient 2 u)‖
            ≤ ‖evalOuterOneCLM.compLpL 2 (volume.restrict (Ioo a b))‖ *
                ‖Wkp.iteratedGradient 2 u‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖Wkp.iteratedGradient 2 u‖ :=
              mul_le_mul_of_nonneg_right hcomp (norm_nonneg _)
          _ ≤ ‖u‖ := by rw [one_mul]; exact Wkp.norm_iteratedGradient_le 2 u
      change ‖firstDerivW22Fun u‖ ≤ 3 * ‖u‖
      linarith [Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 (firstDerivW22Fun u)]

/-- **Bounded linear third-derivative operator `H³(a, b) →L[ℝ] L²(a, b)`.**
Sends `u ∈ IntervalH3 a b` to `u''' = W1p.gradient (secondDerivW1pL a b u)`. -/
def thirdDerivLpL (a b : ℝ) : IntervalH3 a b →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
  (W1p.gradientL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2)).comp
    (secondDerivW1pL a b)

section ThirdOrderAPI

variable {a b : ℝ}

local instance instIsFiniteMeasureIooIntervalThirdOrder :
    IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-- Definitional formula for `thirdDerivLpL`. -/
@[simp]
theorem thirdDerivLpL_def (a b : ℝ) :
    thirdDerivLpL a b =
      (W1p.gradientL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2)).comp
        (secondDerivW1pL a b) := (rfl)

/-- The weak gradient of `secondDerivW1pL a b u` is `thirdDerivLpL a b u`. -/
theorem gradient_secondDerivW1pL (u : IntervalH3 a b) :
    W1p.gradient (secondDerivW1pL a b u) = thirdDerivLpL a b u := by
  rw [thirdDerivLpL_def, ContinuousLinearMap.comp_apply, W1p.gradientL_apply]

/-- The `L²` value of `secondDerivW1pL a b u` is the weak gradient of `u'`. -/
theorem value_secondDerivW1pL (u : IntervalH3 a b) :
    W1p.value (secondDerivW1pL a b u) =
      W1p.gradient (Wkp.derivW1pL a b 2 (Wkp.lowerOrder 2 u)) :=
  value_secondDerivW1pFun u

/-- Almost everywhere on `(a, b)`, `W1p.value (secondDerivW1pL a b u)` equals
`x ↦ Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 u) x 1`. -/
theorem value_secondDerivW1pL_ae (u : IntervalH3 a b) :
    (W1p.value (secondDerivW1pL a b u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 u) x 1 := by
  rw [value_secondDerivW1pL]
  exact Wkp.gradient_derivW1pL_ae (Wkp.lowerOrder 2 u)

/-- Almost everywhere on `(a, b)`, `thirdDerivLpL a b u` equals
`x ↦ Wkp.iteratedGradient 2 u x 1 1`. -/
theorem thirdDerivLpL_ae (u : IntervalH3 a b) :
    (thirdDerivLpL a b u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ Wkp.iteratedGradient 2 u x 1 1 := by
  rw [← gradient_secondDerivW1pL]
  change (W1p.gradient (secondDerivW1pFun u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] _
  rw [gradient_secondDerivW1pFun]
  exact evalOneTwiceCLM.coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := 2)
    (Wkp.iteratedGradient 2 u)

/-- In 1D, the operator norm `‖Wkp.iteratedGradient 2 u‖` equals `‖thirdDerivLpL a b u‖`. -/
theorem norm_iteratedGradient_two_eq_norm_thirdDerivLpL (u : IntervalH3 a b) :
    ‖Wkp.iteratedGradient 2 u‖ = ‖thirdDerivLpL a b u‖ := by
  have hpt : ∀ B : IteratedGradient ℝ 2, ‖B‖ = |B 1 1| := fun B ↦ by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (abs_nonneg _) (norm_nonneg _)) fun w ↦ ?_
      have hv : B v w = v * (w * (B 1 1)) := by
        have h1 : B v = v • B 1 := by
          simpa only [smul_eq_mul, mul_one] using map_smul B v (1 : ℝ)
        have h2 : B 1 w = w • B 1 1 := by
          simpa only [smul_eq_mul, mul_one] using map_smul (B 1) w (1 : ℝ)
        rw [h1, smul_apply, h2, smul_eq_mul, smul_eq_mul]
      rw [hv, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
      ring_nf
      exact le_rfl
    · calc |B 1 1| = ‖B 1 1‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖B 1‖ * ‖(1 : ℝ)‖ := (B 1).le_opNorm 1
        _ ≤ (‖B‖ * ‖(1 : ℝ)‖) * ‖(1 : ℝ)‖ :=
            mul_le_mul_of_nonneg_right (B.le_opNorm 1) (norm_nonneg _)
        _ = ‖B‖ := by simp only [norm_one, mul_one]
  have hsq : ‖Wkp.iteratedGradient 2 u‖ ^ 2 = ‖thirdDerivLpL a b u‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (Wkp.iteratedGradient 2 u),
      ← Lp.integral_norm_sq_eq_norm_sq (thirdDerivLpL a b u)]
    refine integral_congr_ae ?_
    filter_upwards [thirdDerivLpL_ae u] with x hx
    rw [hpt (Wkp.iteratedGradient 2 u x), hx, Real.norm_eq_abs]
  nlinarith [norm_nonneg (Wkp.iteratedGradient 2 u), norm_nonneg (thirdDerivLpL a b u)]

/-- Similarly, in 1D `‖Wkp.iteratedGradient 1 w‖ = ‖W1p.gradient (Wkp.derivW1pL a b 2 w)‖` for
`w ∈ H²(a, b)`. -/
private lemma norm_iteratedGradient_one_eq_norm_gradient_derivW1pL
    (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    ‖Wkp.iteratedGradient 1 w‖ = ‖W1p.gradient (Wkp.derivW1pL a b 2 w)‖ := by
  have hpt : ∀ A : IteratedGradient ℝ 1, ‖A‖ = |A 1| := fun A ↦ by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_
      have hv : A v = v * A 1 := by
        simpa only [smul_eq_mul, mul_one] using map_smul A v (1 : ℝ)
      rw [hv, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
    · simpa only [Real.norm_eq_abs, norm_one, mul_one] using A.le_opNorm (1 : ℝ)
  have hsq : ‖Wkp.iteratedGradient 1 w‖ ^ 2 = ‖W1p.gradient (Wkp.derivW1pL a b 2 w)‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (Wkp.iteratedGradient 1 w),
      ← Lp.integral_norm_sq_eq_norm_sq (W1p.gradient (Wkp.derivW1pL a b 2 w))]
    refine integral_congr_ae ?_
    filter_upwards [Wkp.gradient_derivW1pL_ae w] with x hx
    rw [hpt (Wkp.iteratedGradient 1 w x), hx, Real.norm_eq_abs]
  nlinarith [norm_nonneg (Wkp.iteratedGradient 1 w),
    norm_nonneg (W1p.gradient (Wkp.derivW1pL a b 2 w))]

/-- The `W^{1,2}` lower-order projection of `firstDerivW22L a b u` is
`Wkp.derivW1pL a b 2 (Wkp.lowerOrder 2 u)`. -/
theorem lowerOrder_one_firstDerivW22L (u : IntervalH3 a b) :
    Wkp.lowerOrder 1 (firstDerivW22L a b u) = Wkp.derivW1pL a b 2 (Wkp.lowerOrder 2 u) :=
  lowerOrder_firstDerivW22Fun u

/-- The `L²` value of `firstDerivW22L a b u` is `W1p.gradient (Wkp.firstOrder 2 u)`. -/
theorem value_firstDerivW22L (u : IntervalH3 a b) :
    Wkp.value 2 (firstDerivW22L a b u) = W1p.gradient (Wkp.firstOrder 2 u) := by
  rw [← Wkp.value_lowerOrder_one, lowerOrder_one_firstDerivW22L, Wkp.value_derivW1pL,
    Wkp.firstOrder_succ, Wkp.firstOrder_one]

/-- Differentiating `firstDerivW22L a b u` recovers `secondDerivW1pL a b u`. -/
theorem derivW1pL_firstDerivW22L (u : IntervalH3 a b) :
    Wkp.derivW1pL a b 2 (firstDerivW22L a b u) = secondDerivW1pL a b u := by
  apply W1p.ext_value
  rw [Wkp.value_derivW1pL, lowerOrder_one_firstDerivW22L, value_secondDerivW1pL]

/-- On `IntervalH3 a b`, `Wkp.firstOrder 2 u` coincides with
`Wkp.lowerOrder 1 (Wkp.lowerOrder 2 u)`. -/
theorem firstOrder_two_eq_lowerOrder (u : IntervalH3 a b) :
    Wkp.firstOrder 2 u = Wkp.lowerOrder 1 (Wkp.lowerOrder 2 u) := by
  rw [Wkp.firstOrder_succ, Wkp.firstOrder_one]

/-- **Continuous value representative `H³(a, b) →L[ℝ] C([a, b], ℝ)`.** -/
def valRepH3L (hab : a < b) : IntervalH3 a b →L[ℝ] C(Icc a b, ℝ) :=
  (W1p.intervalRepresentativeL (p := 2) hab).comp (Wkp.firstOrderL 2)

/-- **Continuous first-derivative representative `H³(a, b) →L[ℝ] C([a, b], ℝ)`.** -/
def derivRepH3L (hab : a < b) : IntervalH3 a b →L[ℝ] C(Icc a b, ℝ) :=
  (Wkp.derivIntervalRepresentativeL (p := 2) hab).comp (Wkp.lowerOrderL 2)

/-- **Continuous second-derivative representative `H³(a, b) →L[ℝ] C([a, b], ℝ)`.** -/
def secondDerivRepH3L (hab : a < b) : IntervalH3 a b →L[ℝ] C(Icc a b, ℝ) :=
  (W1p.intervalRepresentativeL (p := 2) hab).comp (secondDerivW1pL a b)

/-- Definitional formula for `valRepH3L`. -/
theorem valRepH3L_def (hab : a < b) (u : IntervalH3 a b) :
    valRepH3L hab u = W1p.intervalRepresentativeL hab (Wkp.firstOrder 2 u) := by
  dsimp only [valRepH3L]
  rw [ContinuousLinearMap.comp_apply, Wkp.firstOrderL_apply]

/-- Definitional formula for `derivRepH3L`. -/
theorem derivRepH3L_def (hab : a < b) (u : IntervalH3 a b) :
    derivRepH3L hab u =
      W1p.intervalRepresentativeL hab (Wkp.derivW1pL a b 2 (Wkp.lowerOrder 2 u)) := by
  dsimp only [derivRepH3L]
  rw [ContinuousLinearMap.comp_apply, Wkp.lowerOrderL_apply, Wkp.derivIntervalRepresentativeL_def]

/-- Definitional formula for `secondDerivRepH3L`. -/
theorem secondDerivRepH3L_def (hab : a < b) (u : IntervalH3 a b) :
    secondDerivRepH3L hab u = W1p.intervalRepresentativeL hab (secondDerivW1pL a b u) := (rfl)

/-- `valRepH3L hab u` agrees almost everywhere on `(a, b)` with `Wkp.value 3 u`. -/
theorem value_ae_eq_valRepH3L (hab : a < b) (u : IntervalH3 a b) :
    (Wkp.value 3 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ valRepH3L hab u (projIcc a b hab.le t) := by
  rw [← Wkp.value_firstOrder 2 u]
  filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.firstOrder 2 u)] with t ht
  rw [ht, valRepH3L_def]

/-- `derivRepH3L hab u` agrees almost everywhere on `(a, b)` with
`W1p.gradient (Wkp.firstOrder 2 u)`. -/
theorem gradient_firstOrder_ae_eq_derivRepH3L (hab : a < b) (u : IntervalH3 a b) :
    (W1p.gradient (Wkp.firstOrder 2 u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ derivRepH3L hab u (projIcc a b hab.le t) := by
  rw [firstOrder_two_eq_lowerOrder]
  filter_upwards [Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab
    (Wkp.lowerOrder 2 u)] with t ht
  rw [ht, derivRepH3L_def, ← Wkp.derivIntervalRepresentativeL_def]

/-- `secondDerivRepH3L hab u` agrees almost everywhere on `(a, b)` with
`W1p.value (secondDerivW1pL a b u)`. -/
theorem value_secondDerivW1pL_ae_eq_secondDerivRepH3L (hab : a < b) (u : IntervalH3 a b) :
    (W1p.value (secondDerivW1pL a b u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ secondDerivRepH3L hab u (projIcc a b hab.le t) :=
  W1p.value_ae_eq_intervalRepresentativeL hab (secondDerivW1pL a b u)

/-- Left-endpoint trace vanishing of `valRepH3L` for `u ∈ H³(a, b)` with
`Wkp.firstOrder 2 u ∈ w1p0Submodule`. -/
theorem valRepH3L_left_of_mem_w1p0 (hab : a < b) {u : IntervalH3 a b}
    (hu : Wkp.firstOrder 2 u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    valRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by
  rw [valRepH3L_def]
  exact intervalRepresentativeL_left_of_mem_w1p0Submodule hab hu

/-- Right-endpoint trace vanishing of `valRepH3L` for `u ∈ H³(a, b)` with
`Wkp.firstOrder 2 u ∈ w1p0Submodule`. -/
theorem valRepH3L_right_of_mem_w1p0 (hab : a < b) {u : IntervalH3 a b}
    (hu : Wkp.firstOrder 2 u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    valRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0 := by
  rw [valRepH3L_def]
  exact intervalRepresentativeL_right_of_mem_w1p0Submodule hab hu

/-! ### Threefold Integration by Parts, Morawetz Identity, and Graph-Norm Bound -/

/-- **General threefold integration by parts on `IntervalH3 a b`.**
For `a < b` and `u, v ∈ IntervalH3 a b`,
`∫ x in Ioo a b, thirdDerivLpL a b u x * Wkp.value 3 v x =
  [u''(x) v(x) - u'(x) v'(x) + u(x) v''(x)]_a^b -
  ∫ x in Ioo a b, Wkp.value 3 u x * thirdDerivLpL a b v x`. -/
theorem setIntegral_thirdDerivLpL_mul_value (hab : a < b) (u v : IntervalH3 a b) :
    ∫ x in Ioo a b, thirdDerivLpL a b u x * Wkp.value 3 v x =
      (secondDerivRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩ *
          valRepH3L hab v ⟨b, right_mem_Icc.2 hab.le⟩ -
        derivRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩ *
          derivRepH3L hab v ⟨b, right_mem_Icc.2 hab.le⟩ +
        valRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩ *
          secondDerivRepH3L hab v ⟨b, right_mem_Icc.2 hab.le⟩) -
      (secondDerivRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩ *
          valRepH3L hab v ⟨a, left_mem_Icc.2 hab.le⟩ -
        derivRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩ *
          derivRepH3L hab v ⟨a, left_mem_Icc.2 hab.le⟩ +
        valRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩ *
          secondDerivRepH3L hab v ⟨a, left_mem_Icc.2 hab.le⟩) -
      ∫ x in Ioo a b, Wkp.value 3 u x * thirdDerivLpL a b v x := by
  let u₀ := Wkp.firstOrder 2 u
  let u₁ := Wkp.derivW1pL a b 2 (Wkp.lowerOrder 2 u)
  let u₂ := secondDerivW1pL a b u
  let v₀ := Wkp.firstOrder 2 v
  let v₁ := Wkp.derivW1pL a b 2 (Wkp.lowerOrder 2 v)
  let v₂ := secondDerivW1pL a b v
  have hibp1 := setIntegral_value_mul_gradient_add_gradient_mul_value hab u₂ v₀
  have hibp2 := setIntegral_value_mul_gradient_add_gradient_mul_value hab u₁ v₁
  have hibp3 := setIntegral_value_mul_gradient_add_gradient_mul_value hab u₀ v₂
  have h1R : ∫ x in Ioo a b, W1p.gradient u₂ x * W1p.value v₀ x =
      ∫ x in Ioo a b, thirdDerivLpL a b u x * Wkp.value 3 v x := by
    dsimp only [v₀, u₂]
    rw [Wkp.value_firstOrder, gradient_secondDerivW1pL]
  have h1L : ∫ x in Ioo a b, W1p.value u₂ x * W1p.gradient v₀ x =
      ∫ x in Ioo a b, W1p.gradient u₁ x * W1p.value v₁ x := by
    dsimp only [v₀, u₂, u₁, v₁]
    rw [value_secondDerivW1pL, Wkp.value_derivW1pL, firstOrder_two_eq_lowerOrder]
  have h2L : ∫ x in Ioo a b, W1p.value u₁ x * W1p.gradient v₁ x =
      ∫ x in Ioo a b, W1p.gradient u₀ x * W1p.value v₂ x := by
    dsimp only [u₁, v₁, u₀, v₂]
    rw [Wkp.value_derivW1pL, value_secondDerivW1pL, firstOrder_two_eq_lowerOrder]
  have h3L : ∫ x in Ioo a b, W1p.value u₀ x * W1p.gradient v₂ x =
      ∫ x in Ioo a b, Wkp.value 3 u x * thirdDerivLpL a b v x := by
    dsimp only [u₀, v₂]
    rw [Wkp.value_firstOrder, gradient_secondDerivW1pL]
  rw [h1L, h1R] at hibp1
  rw [h2L] at hibp2
  rw [h3L] at hibp3
  dsimp only [u₀, u₁, u₂, v₀, v₁, v₂] at hibp1 hibp2 hibp3
  rw [valRepH3L_def, valRepH3L_def, derivRepH3L_def, derivRepH3L_def,
    secondDerivRepH3L_def, secondDerivRepH3L_def]
  linarith [hibp1, hibp2, hibp3]

/-- **Self-pairing threefold integration by parts on `H³(a, b) ∩ H¹₀(a, b)`.**
For `a < b` and `u ∈ IntervalH3 a b` with `Wkp.firstOrder 2 u ∈ w1p0Submodule`,
`∫ x in Ioo a b, thirdDerivLpL a b u x * Wkp.value 3 u x =
  -(1 / 2) * (u'(b) ^ 2 - u'(a) ^ 2)`. -/
theorem setIntegral_thirdDerivLpL_mul_value_self_of_mem_w1p0 (hab : a < b)
    {u : IntervalH3 a b}
    (hu : Wkp.firstOrder 2 u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ∫ x in Ioo a b, thirdDerivLpL a b u x * Wkp.value 3 u x =
      -(1 / 2 : ℝ) *
        ((derivRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩) ^ 2 -
          (derivRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩) ^ 2) := by
  have h := setIntegral_thirdDerivLpL_mul_value hab u u
  have hcomm : ∫ x in Ioo a b, Wkp.value 3 u x * thirdDerivLpL a b u x =
      ∫ x in Ioo a b, thirdDerivLpL a b u x * Wkp.value 3 u x :=
    integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  rw [valRepH3L_left_of_mem_w1p0 hab hu, valRepH3L_right_of_mem_w1p0 hab hu, hcomm] at h
  linarith [h, sq (derivRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩),
    sq (derivRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩)]

/-- **Affine-weight Morawetz identity on `H³(a, b) ∩ H¹₀(a, b)`.**
For `a < b`, `c₀ c₁ : ℝ`, and `u ∈ IntervalH3 a b` with `Wkp.firstOrder 2 u ∈ w1p0Submodule`,
`∫ x in Ioo a b, (c₀ + c₁ * x) * Wkp.value 3 u x * thirdDerivLpL a b u x =
  -(1 / 2) * ((c₀ + c₁ * b) * u'(b) ^ 2 - (c₀ + c₁ * a) * u'(a) ^ 2) +
  (3 / 2) * c₁ * ∫ x in Ioo a b, (W1p.gradient (Wkp.firstOrder 2 u) x) ^ 2`. -/
theorem setIntegral_affine_mul_value_mul_thirdDerivLpL_of_mem_w1p0 (hab : a < b) (c₀ c₁ : ℝ)
    {u : IntervalH3 a b}
    (hu : Wkp.firstOrder 2 u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ∫ x in Ioo a b, (c₀ + c₁ * x) * Wkp.value 3 u x * thirdDerivLpL a b u x =
      -(1 / 2 : ℝ) *
          ((c₀ + c₁ * b) * (derivRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩) ^ 2 -
            (c₀ + c₁ * a) * (derivRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩) ^ 2) +
        (3 / 2 : ℝ) * c₁ * ∫ x in Ioo a b, (W1p.gradient (Wkp.firstOrder 2 u) x) ^ 2 := by
  set w₀ : ℝ → ℝ := fun t ↦ valRepH3L hab u (projIcc a b hab.le t)
  set w₁ : ℝ → ℝ := fun t ↦ derivRepH3L hab u (projIcc a b hab.le t)
  set w₂ : ℝ → ℝ := fun t ↦ secondDerivRepH3L hab u (projIcc a b hab.le t)
  have hw₀_eq : w₀ = fun t ↦
      W1p.intervalRepresentativeL hab (Wkp.firstOrder 2 u) (projIcc a b hab.le t) := by
    funext t
    rw [show w₀ t = valRepH3L hab u (projIcc a b hab.le t) from rfl, valRepH3L_def]
  have hw₁_eq : w₁ = fun t ↦
      W1p.intervalRepresentativeL hab
        (Wkp.derivW1pL a b 2 (Wkp.lowerOrder 2 u)) (projIcc a b hab.le t) := by
    funext t
    rw [show w₁ t = derivRepH3L hab u (projIcc a b hab.le t) from rfl, derivRepH3L_def]
  have hw₀_ac : AbsolutelyContinuousOnInterval w₀ a b := by
    rw [hw₀_eq]
    exact W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab (Wkp.firstOrder 2 u)
  have hw₁_ac : AbsolutelyContinuousOnInterval w₁ a b := by
    rw [hw₁_eq]
    exact W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab
      (Wkp.derivW1pL a b 2 (Wkp.lowerOrder 2 u))
  have hw₂_ac : AbsolutelyContinuousOnInterval w₂ a b :=
    W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab (secondDerivW1pL a b u)
  have hw₀_der : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt w₀ (w₁ t) t := by
    filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab (Wkp.firstOrder 2 u),
      (ae_restrict_iff' measurableSet_Ioo).1 (gradient_firstOrder_ae_eq_derivRepH3L hab u),
      volume.ae_ne b] with t ht h1 hne hmem
    have htIoo : t ∈ Ioo a b := by
      rw [uIoc_of_le hab.le] at hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
    rw [hw₀_eq, show w₁ t = derivRepH3L hab u (projIcc a b hab.le t) from rfl, ← h1 htIoo]
    exact ht hmem
  have hw₁_der : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt w₁ (w₂ t) t := by
    have h2ae : (W1p.gradient (Wkp.derivW1pL a b 2 (Wkp.lowerOrder 2 u)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo a b)] w₂ := by
      rw [← value_secondDerivW1pL]
      exact value_secondDerivW1pL_ae_eq_secondDerivRepH3L hab u
    filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab
      (Wkp.derivW1pL a b 2 (Wkp.lowerOrder 2 u)),
      (ae_restrict_iff' measurableSet_Ioo).1 h2ae, volume.ae_ne b] with t ht h2 hne hmem
    have htIoo : t ∈ Ioo a b := by
      rw [uIoc_of_le hab.le] at hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
    rw [hw₁_eq, ← h2 htIoo]
    exact ht hmem
  have hw₂_der : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt w₂ (thirdDerivLpL a b u t) t := by
    filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab (secondDerivW1pL a b u)]
      with t ht hmem
    rw [← gradient_secondDerivW1pL]
    exact ht hmem
  let Φ : ℝ → ℝ := fun t ↦
    (c₀ + c₁ * t) * w₀ t * w₂ t - (1 / 2 : ℝ) * (c₀ + c₁ * t) * w₁ t ^ 2 - c₁ * w₀ t * w₁ t
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ a b := by
    let P : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦
      (c₀ + c₁ * p.1.1) * p.1.2 * p.2.2 - (1 / 2 : ℝ) * (c₀ + c₁ * p.1.1) * p.2.1 ^ 2 -
        c₁ * p.1.2 * p.2.1
    have hP : ContDiff ℝ 1 P := by
      dsimp only [P]
      fun_prop
    have hid_ac : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t) a b :=
      LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
    exact ((hid_ac.prodMk hw₀_ac).prodMk (hw₁_ac.prodMk hw₂_ac)).comp_of_contDiffAt
      (φ := P) fun _ _ ↦ hP.contDiffAt
  have hΦ_der : ∀ᵐ t, t ∈ uIoc a b →
      HasDerivAt Φ ((c₀ + c₁ * t) * w₀ t * thirdDerivLpL a b u t -
        (3 / 2 : ℝ) * c₁ * w₁ t ^ 2) t := by
    filter_upwards [hw₀_der, hw₁_der, hw₂_der] with t h0 h1 h2 hmem
    have haff : HasDerivAt (fun s ↦ c₀ + c₁ * s) c₁ t := by
      simpa using ((hasDerivAt_id t).const_mul c₁).const_add c₀
    have hd1 : HasDerivAt (fun s ↦ (c₀ + c₁ * s) * w₀ s * w₂ s)
        ((c₁ * w₀ t + (c₀ + c₁ * t) * w₁ t) * w₂ t +
          (c₀ + c₁ * t) * w₀ t * thirdDerivLpL a b u t) t :=
      (haff.mul (h0 hmem)).mul (h2 hmem)
    have hd2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (c₀ + c₁ * s) * w₁ s ^ 2)
        ((1 / 2 : ℝ) * c₁ * w₁ t ^ 2 + (1 / 2 : ℝ) * (c₀ + c₁ * t) * (2 * w₁ t * w₂ t)) t := by
      have hsq : HasDerivAt (fun s ↦ w₁ s ^ 2) (2 * w₁ t * w₂ t) t := by
        convert (h1 hmem).pow 2 using 1
        push_cast
        ring
      exact (haff.const_mul (1 / 2 : ℝ)).mul hsq
    have hd3 : HasDerivAt (fun s ↦ c₁ * w₀ s * w₁ s)
        (c₁ * w₁ t * w₁ t + c₁ * w₀ t * w₂ t) t :=
      ((h0 hmem).const_mul c₁).mul (h1 hmem)
    convert (hd1.sub hd2).sub hd3 using 1
    ring
  have hftc := hΦ_ac.integral_eq_sub_of_ae_hasDerivAt hΦ_der
  have hw₀a : w₀ a = 0 := by
    simp only [w₀, projIcc_of_mem hab.le (left_mem_Icc.2 hab.le)]
    exact valRepH3L_left_of_mem_w1p0 hab hu
  have hw₀b : w₀ b = 0 := by
    simp only [w₀, projIcc_of_mem hab.le (right_mem_Icc.2 hab.le)]
    exact valRepH3L_right_of_mem_w1p0 hab hu
  have hw₁a : w₁ a = derivRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩ := by
    simp only [w₁, projIcc_of_mem hab.le (left_mem_Icc.2 hab.le)]
  have hw₁b : w₁ b = derivRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩ := by
    simp only [w₁, projIcc_of_mem hab.le (right_mem_Icc.2 hab.le)]
  have hΦ_eval : Φ b - Φ a =
      -(1 / 2 : ℝ) *
        ((c₀ + c₁ * b) * (derivRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩) ^ 2 -
          (c₀ + c₁ * a) * (derivRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩) ^ 2) := by
    dsimp only [Φ]
    rw [hw₀a, hw₀b, hw₁a, hw₁b]
    ring
  rw [hΦ_eval] at hftc
  have hw₀_cont : Continuous w₀ := (valRepH3L hab u).continuous.comp continuous_projIcc
  have hw₁_cont : Continuous w₁ := (derivRepH3L hab u).continuous.comp continuous_projIcc
  have hint1 : IntervalIntegrable
      (fun t ↦ (c₀ + c₁ * t) * w₀ t * thirdDerivLpL a b u t) volume a b := by
    have h3 : IntervalIntegrable (thirdDerivLpL a b u) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
        ((Lp.memLp (thirdDerivLpL a b u)).integrable (by simp only [one_le_two]))
    have hc : Continuous (fun t ↦ (c₀ + c₁ * t) * w₀ t) := by fun_prop
    exact h3.continuousOn_mul hc.continuousOn
  have hint2 : IntervalIntegrable (fun t ↦ (3 / 2 : ℝ) * c₁ * w₁ t ^ 2) volume a b :=
    (continuous_const.mul (hw₁_cont.pow 2)).intervalIntegrable a b
  rw [intervalIntegral.integral_sub hint1 hint2] at hftc
  have hI1 : ∫ t in a..b, (c₀ + c₁ * t) * w₀ t * thirdDerivLpL a b u t =
      ∫ x in Ioo a b, (c₀ + c₁ * x) * Wkp.value 3 u x * thirdDerivLpL a b u x := by
    rw [integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [value_ae_eq_valRepH3L hab u] with t ht
    rw [ht]
  have hI2 : ∫ t in a..b, (3 / 2 : ℝ) * c₁ * w₁ t ^ 2 =
      (3 / 2 : ℝ) * c₁ * ∫ x in Ioo a b, (W1p.gradient (Wkp.firstOrder 2 u) x) ^ 2 := by
    rw [integral_of_le hab.le, integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [gradient_firstOrder_ae_eq_derivRepH3L hab u] with t ht
    rw [ht]
  rw [hI1, hI2] at hftc
  linarith [hftc]

/-- **Graph-norm control of `IntervalH3 a b` by `‖u‖_{L²} + ‖u'''‖_{L²}`.**
For `a < b`, there exists `C > 0` such that every `u ∈ IntervalH3 a b` (without any boundary
condition) satisfies `‖u‖ ≤ C * (‖Wkp.value 3 u‖ + ‖thirdDerivLpL a b u‖)`. -/
theorem exists_norm_intervalH3_le_add_norm_thirdDerivLpL (hab : a < b) :
    ∃ C > 0, ∀ u : IntervalH3 a b,
      ‖u‖ ≤ C * (‖Wkp.value 3 u‖ + ‖thirdDerivLpL a b u‖) := by
  obtain ⟨C₁, hC₁, hb₁⟩ :=
    Wkp.exists_norm_lowerOrder_le_interval (a := a) (b := b) (p := 2) (by simp) hab
      (η := (1 / 4 : ℝ)) (by norm_num)
  obtain ⟨C₂, hC₂, hb₂⟩ :=
    Wkp.exists_norm_lowerOrder_le_interval (a := a) (b := b) (p := 2) (by simp) hab
      (η := 1 / (8 * (C₁ + 1))) (by positivity)
  refine ⟨4 * ((C₁ + 1) * C₂ + 2), by positivity, fun u ↦ ?_⟩
  let u₂ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 := Wkp.lowerOrder 2 u
  let u' : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 := firstDerivW22L a b u
  have h_u_le : ‖u‖ ≤ ‖u₂‖ + ‖thirdDerivLpL a b u‖ := by
    rw [← norm_iteratedGradient_two_eq_norm_thirdDerivLpL u]
    exact Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 2 u
  have h_u₂_le : ‖u₂‖ ≤ ‖Wkp.lowerOrder 1 u₂‖ + ‖Wkp.iteratedGradient 1 u₂‖ :=
    Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 u₂
  have h_ig1 : ‖Wkp.iteratedGradient 1 u₂‖ ≤ ‖Wkp.lowerOrder 1 u'‖ := by
    rw [norm_iteratedGradient_one_eq_norm_gradient_derivW1pL u₂]
    dsimp only [u', u₂]
    rw [lowerOrder_one_firstDerivW22L]
    exact W1p.norm_gradient_le _
  have h_u'_le : ‖u'‖ ≤ ‖Wkp.lowerOrder 1 u'‖ + ‖thirdDerivLpL a b u‖ := by
    have h1 := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 u'
    have h2 : ‖Wkp.iteratedGradient 1 u'‖ = ‖thirdDerivLpL a b u‖ := by
      rw [norm_iteratedGradient_one_eq_norm_gradient_derivW1pL u']
      dsimp only [u']
      rw [derivW1pL_firstDerivW22L, gradient_secondDerivW1pL]
    linarith
  have hehr1 : ‖Wkp.lowerOrder 1 u'‖ ≤ (1 / 4 : ℝ) * ‖u'‖ + C₁ * ‖Wkp.value 2 u'‖ := hb₁ u'
  have hval_u' : ‖Wkp.value 2 u'‖ ≤ ‖Wkp.lowerOrder 1 u₂‖ := by
    dsimp only [u', u₂]
    rw [value_firstDerivW22L, firstOrder_two_eq_lowerOrder]
    exact W1p.norm_gradient_le _
  have h_lo_u' : ‖Wkp.lowerOrder 1 u'‖ ≤
      (1 / 3 : ℝ) * ‖thirdDerivLpL a b u‖ + (4 / 3 : ℝ) * C₁ * ‖Wkp.lowerOrder 1 u₂‖ := by
    have hc : C₁ * ‖Wkp.value 2 u'‖ ≤ C₁ * ‖Wkp.lowerOrder 1 u₂‖ :=
      mul_le_mul_of_nonneg_left hval_u' hC₁
    linarith [hehr1, h_u'_le]
  have hehr2 : ‖Wkp.lowerOrder 1 u₂‖ ≤
      (1 / (8 * (C₁ + 1))) * ‖u₂‖ + C₂ * ‖Wkp.value 3 u‖ := by
    have h := hb₂ u₂
    rwa [show Wkp.value 2 u₂ = Wkp.value 3 u from (Wkp.value_succ 2 u).symm] at h
  have hmul2 : 2 * (C₁ + 1) * ‖Wkp.lowerOrder 1 u₂‖ ≤
      (1 / 4 : ℝ) * ‖u₂‖ + 2 * (C₁ + 1) * C₂ * ‖Wkp.value 3 u‖ := by
    have hc : 0 < C₁ + 1 := by positivity
    have hm := mul_le_mul_of_nonneg_left hehr2 (by positivity : 0 ≤ 2 * (C₁ + 1))
    have hid : 2 * (C₁ + 1) * ((1 / (8 * (C₁ + 1))) * ‖u₂‖ + C₂ * ‖Wkp.value 3 u‖) =
        (1 / 4 : ℝ) * ‖u₂‖ + 2 * (C₁ + 1) * C₂ * ‖Wkp.value 3 u‖ := by
      field_simp [hc.ne']
      ring
    linarith
  have h_coef_le : ‖Wkp.lowerOrder 1 u₂‖ + (4 / 3 : ℝ) * C₁ * ‖Wkp.lowerOrder 1 u₂‖ ≤
      2 * (C₁ + 1) * ‖Wkp.lowerOrder 1 u₂‖ := by
    have hnn := norm_nonneg (Wkp.lowerOrder 1 u₂)
    nlinarith [mul_nonneg hC₁ hnn]
  have h_u₂_closed : (3 / 4 : ℝ) * ‖u₂‖ ≤
      2 * (C₁ + 1) * C₂ * ‖Wkp.value 3 u‖ + (1 / 3 : ℝ) * ‖thirdDerivLpL a b u‖ := by
    linarith [h_u₂_le, h_ig1, h_lo_u', hmul2, h_coef_le]
  nlinarith [h_u_le, h_u₂_closed, norm_nonneg (Wkp.value 3 u),
    norm_nonneg (thirdDerivLpL a b u),
    mul_nonneg (by positivity : (0 : ℝ) ≤ (C₁ + 1) * C₂) (norm_nonneg (thirdDerivLpL a b u))]

end ThirdOrderAPI

end ThirdOrderOperators

/-! ### Rosier Four-Boundary-Condition Complex-Eigenpair Vanishing Theorem -/

section RosierSpectralUniqueness

private lemma intervalH3_eq_zero_of_value_eq_zero {a b : ℝ} {u : IntervalH3 a b}
    (h : Wkp.value 3 u = 0) : u = 0 :=
  Wkp.ext 3 (by rw [h, ← Wkp.valueL_apply, map_zero])

private lemma setIntegral_thirdDerivLpL_mul_value_eq_sub {a b : ℝ}
    (hab : a < b) (c σ τ : ℝ) {u v : IntervalH3 a b}
    (hu0 : Wkp.firstOrder 2 u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (huda : derivRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0)
    (hudb : derivRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0)
    (heq : c • thirdDerivLpL a b u = σ • Wkp.value 3 u - τ • Wkp.value 3 v) :
    σ * ‖Wkp.value 3 u‖ ^ 2 -
      τ * ∫ x in Ioo a b, Wkp.value 3 v x * Wkp.value 3 u x = 0 := by
  let μΩ : Measure ℝ := volume.restrict (Ioo a b)
  let u₀ := Wkp.value 3 u
  let v₀ := Wkp.value 3 v
  let u₃ := thirdDerivLpL a b u
  have hae : (fun x ↦ c * (u₃ x * u₀ x)) =ᵐ[μΩ]
      fun x ↦ σ * (u₀ x * u₀ x) - τ * (v₀ x * u₀ x) := by
    filter_upwards [Lp.coeFn_smul c u₃, Lp.coeFn_sub (σ • u₀) (τ • v₀),
      Lp.coeFn_smul σ u₀, Lp.coeFn_smul τ v₀] with x hc hsub hσ hτ
    have hpt : (c • thirdDerivLpL a b u : Lp ℝ 2 μΩ) x =
        (σ • Wkp.value 3 u - τ • Wkp.value 3 v : Lp ℝ 2 μΩ) x := by rw [heq]
    have hlin : c * u₃ x = σ * u₀ x - τ * v₀ x := by
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hc hsub hσ hτ
      linarith [hc, hpt, hsub, hσ, hτ]
    calc c * (u₃ x * u₀ x) = (c * u₃ x) * u₀ x := by ring
      _ = (σ * u₀ x - τ * v₀ x) * u₀ x := by rw [hlin]
      _ = σ * (u₀ x * u₀ x) - τ * (v₀ x * u₀ x) := by ring
  have hLHS : ∫ x in Ioo a b, c * (u₃ x * u₀ x) = 0 := by
    rw [MeasureTheory.integral_const_mul,
      setIntegral_thirdDerivLpL_mul_value_self_of_mem_w1p0 hab hu0, huda, hudb]
    ring
  have hu_int : Integrable (fun x ↦ u₀ x * u₀ x) μΩ :=
    (Lp.memLp u₀).integrable_mul (Lp.memLp u₀)
  have hvu_int : Integrable (fun x ↦ v₀ x * u₀ x) μΩ :=
    (Lp.memLp v₀).integrable_mul (Lp.memLp u₀)
  have hsq : ∫ x in Ioo a b, u₀ x * u₀ x = ‖u₀‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq u₀]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, sq_abs, sq]
  have hRHS : ∫ x in Ioo a b, (σ * (u₀ x * u₀ x) - τ * (v₀ x * u₀ x)) =
      σ * ‖u₀‖ ^ 2 - τ * ∫ x in Ioo a b, v₀ x * u₀ x := by
    rw [integral_sub (hu_int.const_mul σ) (hvu_int.const_mul τ),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hsq]
  have hInt := integral_congr_ae hae
  rw [hLHS, hRHS] at hInt
  exact hInt.symm

private lemma setIntegral_id_mul_thirdDerivLpL_mul_value_eq {a b : ℝ}
    (hab : a < b) (c τ : ℝ) {u v : IntervalH3 a b}
    (hu0 : Wkp.firstOrder 2 u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (huda : derivRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0)
    (hudb : derivRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0)
    (heq : c • thirdDerivLpL a b u = -(τ • Wkp.value 3 v)) :
    (3 / 2 : ℝ) * c * ‖W1p.gradient (Wkp.firstOrder 2 u)‖ ^ 2 =
      -(τ * ∫ x in Ioo a b, x * (Wkp.value 3 v x * Wkp.value 3 u x)) := by
  let μΩ : Measure ℝ := volume.restrict (Ioo a b)
  let u₀ := Wkp.value 3 u
  let v₀ := Wkp.value 3 v
  let u₃ := thirdDerivLpL a b u
  have hae : (fun x ↦ c * ((0 + 1 * x) * u₀ x * u₃ x)) =ᵐ[μΩ]
      fun x ↦ -(τ * (x * (v₀ x * u₀ x))) := by
    filter_upwards [Lp.coeFn_smul c u₃, Lp.coeFn_neg (τ • v₀),
      Lp.coeFn_smul τ v₀] with x hc hneg hτ
    have hpt : (c • thirdDerivLpL a b u : Lp ℝ 2 μΩ) x =
        (-(τ • Wkp.value 3 v) : Lp ℝ 2 μΩ) x := by rw [heq]
    have hlin : c * u₃ x = -(τ * v₀ x) := by
      simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hc hneg hτ
      linarith [hc, hpt, hneg, hτ]
    calc c * ((0 + 1 * x) * u₀ x * u₃ x)
        = (x * u₀ x) * (c * u₃ x) := by ring
      _ = (x * u₀ x) * (-(τ * v₀ x)) := by rw [hlin]
      _ = -(τ * (x * (v₀ x * u₀ x))) := by ring
  have hgrad_sq : ∫ x in Ioo a b, (W1p.gradient (Wkp.firstOrder 2 u) x) ^ 2 =
      ‖W1p.gradient (Wkp.firstOrder 2 u)‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.gradient (Wkp.firstOrder 2 u))]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, sq_abs]
  have hLHS : ∫ x in Ioo a b, c * ((0 + 1 * x) * u₀ x * u₃ x) =
      (3 / 2 : ℝ) * c * ‖W1p.gradient (Wkp.firstOrder 2 u)‖ ^ 2 := by
    rw [MeasureTheory.integral_const_mul,
      setIntegral_affine_mul_value_mul_thirdDerivLpL_of_mem_w1p0 hab 0 1 hu0,
      huda, hudb, hgrad_sq]
    ring
  have hRHS : ∫ x in Ioo a b, -(τ * (x * (v₀ x * u₀ x))) =
      -(τ * ∫ x in Ioo a b, x * (v₀ x * u₀ x)) := by
    rw [MeasureTheory.integral_neg, MeasureTheory.integral_const_mul]
  have hInt := integral_congr_ae hae
  rwa [hLHS, hRHS] at hInt

/-- **Rosier four-boundary-condition Morawetz complex-eigenpair vanishing theorem.**
Let `a < b`, `c ≠ 0`, and `σ, τ ∈ ℝ`. If `u, v ∈ H³(a, b)` satisfy the four homogeneous
endpoint conditions `u(a) = u(b) = u'(a) = u'(b) = 0` and `v(a) = v(b) = v'(a) = v'(b) = 0`,
and form a complex eigenpair of `c ∂ₓ³`:
`c • u''' = σ • u - τ • v` and `c • v''' = τ • u + σ • v`,
then `u = 0` and `v = 0`. -/
theorem eq_zero_of_thirdDeriv_complex_eigenpair_of_four_bc
    {a b c : ℝ} (hab : a < b) (hc : c ≠ 0) (σ τ : ℝ) {u v : IntervalH3 a b}
    (hu0 : Wkp.firstOrder 2 u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hv0 : Wkp.firstOrder 2 v ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (huda : derivRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0)
    (hudb : derivRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0)
    (hvda : derivRepH3L hab v ⟨a, left_mem_Icc.2 hab.le⟩ = 0)
    (hvdb : derivRepH3L hab v ⟨b, right_mem_Icc.2 hab.le⟩ = 0)
    (heq1 : c • thirdDerivLpL a b u = σ • Wkp.value 3 u - τ • Wkp.value 3 v)
    (heq2 : c • thirdDerivLpL a b v = τ • Wkp.value 3 u + σ • Wkp.value 3 v) :
    u = 0 ∧ v = 0 := by
  have heq2' : c • thirdDerivLpL a b v = σ • Wkp.value 3 v - (-τ) • Wkp.value 3 u := by
    rw [heq2, neg_smul, sub_neg_eq_add, add_comm]
  have h1 := setIntegral_thirdDerivLpL_mul_value_eq_sub hab c σ τ hu0 huda hudb heq1
  have h2 := setIntegral_thirdDerivLpL_mul_value_eq_sub hab c σ (-τ) hv0 hvda hvdb heq2'
  have hcomm1 : ∫ x in Ioo a b, Wkp.value 3 u x * Wkp.value 3 v x =
      ∫ x in Ioo a b, Wkp.value 3 v x * Wkp.value 3 u x :=
    integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  rw [hcomm1] at h2
  have hσ_mul : σ * (‖Wkp.value 3 u‖ ^ 2 + ‖Wkp.value 3 v‖ ^ 2) = 0 := by
    linarith [h1, h2]
  rcases mul_eq_zero.mp hσ_mul with rfl | hnorm_sum
  · rw [zero_smul, zero_sub] at heq1
    rw [zero_smul, add_zero] at heq2
    have heq2'' : c • thirdDerivLpL a b v = -((-τ) • Wkp.value 3 u) := by
      rw [heq2, neg_smul, neg_neg]
    have hm1 := setIntegral_id_mul_thirdDerivLpL_mul_value_eq hab c τ hu0 huda hudb heq1
    have hm2 := setIntegral_id_mul_thirdDerivLpL_mul_value_eq hab c (-τ) hv0 hvda hvdb heq2''
    have hcomm2 : ∫ x in Ioo a b, x * (Wkp.value 3 u x * Wkp.value 3 v x) =
        ∫ x in Ioo a b, x * (Wkp.value 3 v x * Wkp.value 3 u x) :=
      integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    rw [hcomm2] at hm2
    have hgrad_mul :
        (3 / 2 : ℝ) * c *
          (‖W1p.gradient (Wkp.firstOrder 2 u)‖ ^ 2 +
            ‖W1p.gradient (Wkp.firstOrder 2 v)‖ ^ 2) = 0 := by
      linarith [hm1, hm2]
    have hc3 : (3 / 2 : ℝ) * c ≠ 0 := mul_ne_zero (by norm_num) hc
    have hgrad_sum :
        ‖W1p.gradient (Wkp.firstOrder 2 u)‖ ^ 2 +
          ‖W1p.gradient (Wkp.firstOrder 2 v)‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hgrad_mul).resolve_left hc3
    have hgu0 : W1p.gradient (Wkp.firstOrder 2 u) = 0 := by
      have hsq0 : ‖W1p.gradient (Wkp.firstOrder 2 u)‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖W1p.gradient (Wkp.firstOrder 2 u)‖,
          sq_nonneg ‖W1p.gradient (Wkp.firstOrder 2 v)‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hgv0 : W1p.gradient (Wkp.firstOrder 2 v) = 0 := by
      have hsq0 : ‖W1p.gradient (Wkp.firstOrder 2 v)‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖W1p.gradient (Wkp.firstOrder 2 u)‖,
          sq_nonneg ‖W1p.gradient (Wkp.firstOrder 2 v)‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hpu := norm_value_sq_le_sub_div_pi_sq_mul_norm_gradient_sq hab hu0
    have hpv := norm_value_sq_le_sub_div_pi_sq_mul_norm_gradient_sq hab hv0
    rw [hgu0, norm_zero, zero_pow two_ne_zero, mul_zero] at hpu
    rw [hgv0, norm_zero, zero_pow two_ne_zero, mul_zero] at hpv
    have hvu : Wkp.value 3 u = 0 := by
      rw [← Wkp.value_firstOrder 2 u]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hpu (sq_nonneg _)))
    have hvv : Wkp.value 3 v = 0 := by
      rw [← Wkp.value_firstOrder 2 v]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hpv (sq_nonneg _)))
    exact ⟨intervalH3_eq_zero_of_value_eq_zero hvu, intervalH3_eq_zero_of_value_eq_zero hvv⟩
  · have hu_val : Wkp.value 3 u = 0 := by
      have hsq0 : ‖Wkp.value 3 u‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖Wkp.value 3 u‖, sq_nonneg ‖Wkp.value 3 v‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hv_val : Wkp.value 3 v = 0 := by
      have hsq0 : ‖Wkp.value 3 v‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖Wkp.value 3 u‖, sq_nonneg ‖Wkp.value 3 v‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    exact ⟨intervalH3_eq_zero_of_value_eq_zero hu_val, intervalH3_eq_zero_of_value_eq_zero hv_val⟩

end RosierSpectralUniqueness

end IntervalSobolev

end
