/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_4P1.OneParamSubgroup
public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_4P1.SchwartzBruhat
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import all PaperLib.NumberTheory.AdelicTheta.Sec2_2_4P1.OneParamSubgroup
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Directional Derivative Operators on Global Schwartz–Bruhat Space

This module constructs the directional derivative operator along a continuous one-parameter
subgroup $\gamma : \mathbb{R}_{>0} \to \mathbb{I}_K$ on both the archimedean Schwartz space
$\mathcal{S}(\mathbb{R}^{r_1} \times \mathbb{C}^{r_2}, \mathbb{C})$ and the global
Schwartz–Bruhat space $\mathcal{S}(\mathbb{A}_K)$, and establishes uniform rapid-decay estimates
and Schwartz-topology continuity for the associated difference-quotient error family.

1. **Archimedean multiplicative pullbacks**: We prove submultiplicativity of the sup norm on
   `NumberField.mixedEmbedding.mixedSpace K`, build the continuous linear equivalences
   `archMulCLE` and `mixedOneParamCLE` of multiplication by invertible archimedean elements, and
   define the continuous pullback action `archPullbackCLM γ t` on $\mathcal{S}(E, \mathbb{C})$.
2. **Archimedean directional derivative**: Using the standard basis `mixedEmbedding.stdBasis K`
   and the infinitesimal generator $c_\gamma$ of $\gamma$, we construct the continuous linear
   operator `archDirectionalDerivCLM γ` satisfying
   $(D_\gamma f_\infty)(x) = (D f_\infty)_x(c_\gamma x)$, prove the one-parameter differentiation
   formula $\frac{d}{dt} f_\infty(\gamma_\infty(t) x) =
   t^{-1} (D_\gamma f_\infty)(\gamma_\infty(t) x)$, and show commutation with archimedean
   multiplicative pullbacks.
3. **Global directional derivative on $\mathcal{S}(\mathbb{A}_K)$**: Lifting via
   `SchwartzBruhat.liftArchCLM` yields the continuous $\mathbb{C}$-linear operator
   `directionalDerivCLM γ` vanishing at $0$, commuting with `SchwartzBruhat.idelePullbackCLM`,
   and realizing the smooth one-parameter derivative and difference-quotient limit of
   $t \mapsto f(\gamma(t) x)$ on $\mathbb{R}_{>0}$.
4. **Difference-quotient error family and Schwartz continuity**: We define the remainder family
   `archDiffQuotError γ fInf t` measuring the deviation of $(t - 1)^{-1} (P_t f_\infty - f_\infty)$
   from $D_\gamma f_\infty$, prove its fundamental-theorem-of-calculus integral representation,
   derive uniform $O(|t - 1|)$ polynomial-weighted rapid-decay bounds on compact subintervals
   $[a, b] \subset (0, \infty)$ containing $1$, and deduce continuity of both
   $t \mapsto P_t f_\infty$ and $t \mapsto \mathrm{archDiffQuotError}\,\gamma\,f_\infty\,t$ into
   the Schwartz topology.

## Main declarations

* `NumberField.AdelicTheta.norm_mul_le_mixedSpace`,
  `NumberField.AdelicTheta.archMulCLE`,
  `NumberField.AdelicTheta.mixedOneParamCLE`,
  `NumberField.AdelicTheta.archPullbackCLM`
* `NumberField.AdelicTheta.archDirectionalDerivCLM`,
  `NumberField.AdelicTheta.archDirectionalDerivCLM_apply`,
  `NumberField.AdelicTheta.archDirectionalDerivCLM_apply_zero`,
  `NumberField.AdelicTheta.hasDerivAt_archPullback`,
  `NumberField.AdelicTheta.hasDerivAt_archPullback_one`,
  `NumberField.AdelicTheta.archDirectionalDerivCLM_comp_archMulCLE`
* `NumberField.AdelicTheta.directionalDerivCLM`,
  `NumberField.AdelicTheta.directionalDerivCLM_pureTensor`,
  `NumberField.AdelicTheta.directionalDerivCLM_apply_zero`,
  `NumberField.AdelicTheta.directionalDerivCLM_comm_idelePullback`,
  `NumberField.AdelicTheta.hasDerivAt_schwartzBruhat_oneParam`,
  `NumberField.AdelicTheta.tendsto_directionalDeriv_diffQuot`,
  `NumberField.AdelicTheta.contDiffOn_schwartzBruhat_oneParam`
* `NumberField.AdelicTheta.archDiffQuotError`,
  `NumberField.AdelicTheta.archDiffQuotError_eq_integral`,
  `NumberField.AdelicTheta.exists_uniform_norm_pow_mul_archDiffQuotError_le`,
  `NumberField.AdelicTheta.exists_uniform_rpow_archDiffQuotError_le`,
  `NumberField.AdelicTheta.continuous_archPullbackCLM_apply`,
  `NumberField.AdelicTheta.continuous_archDiffQuotError`
-/

public section

noncomputable section

open Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding Set TauCeti.GlobalNumberFields Topology
open scoped ContDiff LineDeriv NNReal SchwartzMap

namespace NumberField.AdelicTheta

attribute [local instance] Classical.propDecidable

/-! ### Submultiplicativity of the sup norm and archimedean multiplicative pullbacks -/

section ArchPullback

section GeneralField

variable {K : Type*} [Field K]

/-- Right multiplication by a fixed element of `mixedSpace K` as a continuous `ℝ`-linear map. -/
private def mulRightCLM (x : mixedSpace K) : mixedSpace K →L[ℝ] mixedSpace K where
  toFun y := y * x
  map_add' y z := add_mul y z x
  map_smul' r y := smul_mul_assoc r y x
  cont := continuous_id.mul continuous_const

/-- Multiplication by an invertible archimedean element `a` (with inverse `b`) as a continuous
`ℝ`-linear equivalence on `mixedSpace K`. -/
def archMulCLE (a b : mixedSpace K) (hab : a * b = 1) : mixedSpace K ≃L[ℝ] mixedSpace K where
  toFun x := a * x
  invFun x := b * x
  map_add' x y := mul_add a x y
  map_smul' r x := mul_smul_comm r a x
  left_inv x := by
    dsimp
    rw [← mul_assoc, mul_comm b a, hab, one_mul]
  right_inv x := by
    dsimp
    rw [← mul_assoc, hab, one_mul]
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

@[simp]
theorem archMulCLE_apply (a b : mixedSpace K) (hab : a * b = 1) (x : mixedSpace K) :
    archMulCLE a b hab x = a * x := by
  rfl

@[simp]
theorem archMulCLE_symm_apply (a b : mixedSpace K) (hab : a * b = 1) (x : mixedSpace K) :
    (archMulCLE a b hab).symm x = b * x := by
  rfl

end GeneralField

variable {K : Type*} [Field K] [NumberField K]

/-- Definitional bridge exposing `mixedOneParam` in terms of `ringEquiv_mixedSpace`. -/
private lemma mixedOneParam_eq (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (t : ℝ≥0ˣ) :
    mixedOneParam γ t = InfiniteAdeleRing.ringEquiv_mixedSpace K (γ t : AdeleRing (𝓞 K) K).1 := by
  rfl

/-- Submultiplicativity of the sup norm on `mixedSpace K`. -/
theorem norm_mul_le_mixedSpace (x y : mixedSpace K) : ‖x * y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [mixedEmbedding.norm_eq_sup'_normAtPlace (x * y),
    mixedEmbedding.norm_eq_sup'_normAtPlace x,
    mixedEmbedding.norm_eq_sup'_normAtPlace y]
  refine Finset.sup'_le _ _ fun w hw ↦ ?_
  rw [map_mul]
  exact mul_le_mul (Finset.le_sup' (f := fun v ↦ normAtPlace v x) hw)
    (Finset.le_sup' (f := fun v ↦ normAtPlace v y) hw)
    (normAtPlace_nonneg w y)
    ((normAtPlace_nonneg w x).trans (Finset.le_sup' (f := fun v ↦ normAtPlace v x) hw))

/-- Multiplication by `mixedOneParam γ t` as a continuous `ℝ`-linear equivalence on
`mixedSpace K`. -/
def mixedOneParamCLE (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (t : ℝ≥0ˣ) :
    mixedSpace K ≃L[ℝ] mixedSpace K :=
  archMulCLE (mixedOneParam γ t) (mixedOneParam γ t⁻¹) <| by
    rw [← mixedOneParam_mul, mul_inv_cancel, mixedOneParam_one]

@[simp]
theorem mixedOneParamCLE_apply (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (t : ℝ≥0ˣ) (x : mixedSpace K) :
    mixedOneParamCLE γ t x = mixedOneParam γ t * x := by
  rfl

/-- Pullback of an archimedean Schwartz function by the one-parameter subgroup `γ` at `t : ℝ≥0ˣ`:
`(archPullbackCLM γ t fInf) x = fInf (mixedOneParam γ t * x)`. -/
def archPullbackCLM (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (t : ℝ≥0ˣ) :
    𝓢(mixedSpace K, ℂ) →L[ℂ] 𝓢(mixedSpace K, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (mixedOneParamCLE γ t)

@[simp]
theorem archPullbackCLM_apply (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (t : ℝ≥0ˣ)
    (fInf : 𝓢(mixedSpace K, ℂ)) (x : mixedSpace K) :
    archPullbackCLM γ t fInf x = fInf (mixedOneParam γ t * x) := by
  rfl

@[simp]
theorem archPullbackCLM_one (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (fInf : 𝓢(mixedSpace K, ℂ)) :
    archPullbackCLM γ 1 fInf = fInf := by
  ext x
  simp

/-- Composition law for `archPullbackCLM`: multiplying parameters composes pullbacks. -/
theorem archPullbackCLM_mul (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (s t : ℝ≥0ˣ)
    (fInf : 𝓢(mixedSpace K, ℂ)) :
    archPullbackCLM γ (s * t) fInf = archPullbackCLM γ s (archPullbackCLM γ t fInf) := by
  ext x
  simp only [archPullbackCLM_apply, mixedOneParam_mul]
  congr 1
  ring

end ArchPullback

/-! ### Archimedean directional derivative operator -/

section ArchDirectionalDeriv

variable {K : Type*} [Field K] [NumberField K]

/-- The `i`-th real coordinate functional in `mixedEmbedding.stdBasis K`, valued in `ℂ`. -/
private def stdBasisCoordCLM (i : mixedEmbedding.index K) : mixedSpace K →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((mixedEmbedding.stdBasis K).coord i).toContinuousLinearMap

private lemma stdBasisCoord_hasTemperateGrowth (i : mixedEmbedding.index K) :
    Function.HasTemperateGrowth
      (fun x : mixedSpace K ↦ ((mixedEmbedding.stdBasis K).repr x i : ℂ)) :=
  (stdBasisCoordCLM (K := K) i).hasTemperateGrowth

/-- Standard-basis expansion of `fderiv ℝ gInf x (infinitesimalGenerator γ * y)`. -/
private lemma sum_stdBasisCoord_mul_lineDerivOp (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (gInf : 𝓢(mixedSpace K, ℂ)) (x y : mixedSpace K) :
    ∑ i : mixedEmbedding.index K,
        ((mixedEmbedding.stdBasis K).repr y i : ℂ) *
          (∂_{infinitesimalGenerator γ * mixedEmbedding.stdBasis K i} gInf) x =
      fderiv ℝ gInf x (infinitesimalGenerator γ * y) := by
  let b := mixedEmbedding.stdBasis K
  have hterm (i : mixedEmbedding.index K) :
      (b.repr y i : ℂ) * (∂_{infinitesimalGenerator γ * b i} gInf) x =
        fderiv ℝ gInf x ((b.repr y i) • (infinitesimalGenerator γ * b i)) := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, map_smul, Complex.real_smul]
  have hsum : ∑ i : mixedEmbedding.index K,
        (b.repr y i : ℂ) * (∂_{infinitesimalGenerator γ * b i} gInf) x =
      ∑ i : mixedEmbedding.index K,
        fderiv ℝ gInf x ((b.repr y i) • (infinitesimalGenerator γ * b i)) :=
    Finset.sum_congr rfl fun i _ ↦ hterm i
  rw [hsum, ← map_sum]
  congr 1
  calc
    ∑ i : mixedEmbedding.index K, (b.repr y i) • (infinitesimalGenerator γ * b i) =
        ∑ i : mixedEmbedding.index K, infinitesimalGenerator γ * ((b.repr y i) • b i) :=
      Finset.sum_congr rfl fun i _ ↦ (mul_smul_comm _ _ _).symm
    _ = infinitesimalGenerator γ * ∑ i : mixedEmbedding.index K, (b.repr y i) • b i :=
      (Finset.mul_sum _ _ _).symm
    _ = infinitesimalGenerator γ * y := by rw [b.sum_repr y]

/-- The directional derivative operator `D_γ` on archimedean Schwartz space `𝓢(mixedSpace K, ℂ)`,
sending `fInf` to `x ↦ fderiv ℝ fInf x (infinitesimalGenerator γ * x)`. -/
def archDirectionalDerivCLM (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) :
    𝓢(mixedSpace K, ℂ) →L[ℂ] 𝓢(mixedSpace K, ℂ) :=
  let b := mixedEmbedding.stdBasis K
  ∑ i : mixedEmbedding.index K,
    SchwartzMap.smulLeftCLM ℂ (fun x : mixedSpace K ↦ (b.repr x i : ℂ)) ∘L
      LineDeriv.lineDerivOpCLM ℂ 𝓢(mixedSpace K, ℂ) (infinitesimalGenerator γ * b i)

/-- Pointwise evaluation formula for `archDirectionalDerivCLM`:
`archDirectionalDerivCLM γ fInf x = fderiv ℝ fInf x (infinitesimalGenerator γ * x)`. -/
theorem archDirectionalDerivCLM_apply (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (fInf : 𝓢(mixedSpace K, ℂ)) (x : mixedSpace K) :
    archDirectionalDerivCLM γ fInf x = fderiv ℝ fInf x (infinitesimalGenerator γ * x) := by
  rw [← sum_stdBasisCoord_mul_lineDerivOp γ fInf x x, archDirectionalDerivCLM, sum_apply,
    _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply,
    SchwartzMap.smulLeftCLM_apply_apply (stdBasisCoord_hasTemperateGrowth (K := K) i),
    LineDeriv.lineDerivOpCLM_apply, smul_eq_mul]

/-- `archDirectionalDerivCLM γ fInf` always vanishes at `0`. -/
@[simp]
theorem archDirectionalDerivCLM_apply_zero (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (fInf : 𝓢(mixedSpace K, ℂ)) :
    archDirectionalDerivCLM γ fInf 0 = 0 := by
  rw [archDirectionalDerivCLM_apply, mul_zero, map_zero]

/-- Differentiation along the archimedean one-parameter flow: for `t > 0`,
`d/dt fInf (γ_∞(t) * x) = t⁻¹ * (archDirectionalDerivCLM γ fInf) (γ_∞(t) * x)`. -/
theorem hasDerivAt_archPullback (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (fInf : 𝓢(mixedSpace K, ℂ)) (x : mixedSpace K) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ fInf (mixedOneParamReal γ s * x))
      ((t⁻¹ : ℂ) * archDirectionalDerivCLM γ fInf (mixedOneParamReal γ t * x)) t := by
  have hγ : HasDerivAt (fun s : ℝ ↦ mixedOneParamReal γ s * x)
      (t⁻¹ • (infinitesimalGenerator γ * (mixedOneParamReal γ t * x))) t := by
    have h1 := (mulRightCLM x).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_mixedOneParamReal γ ht)
    have hval : (mulRightCLM x) (t⁻¹ • (infinitesimalGenerator γ * mixedOneParamReal γ t)) =
        t⁻¹ • (infinitesimalGenerator γ * (mixedOneParamReal γ t * x)) := by
      change (t⁻¹ • (infinitesimalGenerator γ * mixedOneParamReal γ t)) * x = _
      rw [smul_mul_assoc, mul_assoc]
    exact hval ▸ h1
  have hcomp := (fInf.hasFDerivAt (mixedOneParamReal γ t * x)).comp_hasDerivAt t hγ
  have hderiv : fderiv ℝ fInf (mixedOneParamReal γ t * x)
      (t⁻¹ • (infinitesimalGenerator γ * (mixedOneParamReal γ t * x))) =
      (t⁻¹ : ℂ) * archDirectionalDerivCLM γ fInf (mixedOneParamReal γ t * x) := by
    rw [map_smul, Complex.real_smul, Complex.ofReal_inv, archDirectionalDerivCLM_apply]
  exact hderiv ▸ hcomp

/-- Derivative of the archimedean one-parameter flow at `t = 1`. -/
theorem hasDerivAt_archPullback_one (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (fInf : 𝓢(mixedSpace K, ℂ)) (x : mixedSpace K) :
    HasDerivAt (fun s : ℝ ↦ fInf (mixedOneParamReal γ s * x))
      (archDirectionalDerivCLM γ fInf x) 1 := by
  simpa [mixedOneParamReal_one] using hasDerivAt_archPullback γ fInf x zero_lt_one

/-- `archDirectionalDerivCLM γ` commutes with multiplicative pullback `archMulCLE a b hab`. -/
theorem archDirectionalDerivCLM_comp_archMulCLE (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (a b : mixedSpace K) (hab : a * b = 1) (fInf : 𝓢(mixedSpace K, ℂ)) :
    archDirectionalDerivCLM γ
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (archMulCLE a b hab) fInf) =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (archMulCLE a b hab)
        (archDirectionalDerivCLM γ fInf) := by
  ext x
  rw [archDirectionalDerivCLM_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    archDirectionalDerivCLM_apply, archMulCLE_apply]
  have hf : HasFDerivAt (⇑fInf ∘ ⇑(archMulCLE a b hab))
      ((fderiv ℝ fInf (a * x)).comp (archMulCLE a b hab).toContinuousLinearMap) x :=
    (fInf.hasFDerivAt (a * x)).comp x (archMulCLE a b hab).hasFDerivAt
  rw [hf.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ fInf (a * x) (a * (infinitesimalGenerator γ * x)) =
    fderiv ℝ fInf (a * x) (infinitesimalGenerator γ * (a * x))
  congr 1; ring

/-- `archDirectionalDerivCLM γ` commutes with the one-parameter pullback `archPullbackCLM γ t`. -/
theorem archDirectionalDerivCLM_comp_archPullbackCLM (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (t : ℝ≥0ˣ) (fInf : 𝓢(mixedSpace K, ℂ)) :
    archDirectionalDerivCLM γ (archPullbackCLM γ t fInf) =
      archPullbackCLM γ t (archDirectionalDerivCLM γ fInf) :=
  archDirectionalDerivCLM_comp_archMulCLE γ (mixedOneParam γ t) (mixedOneParam γ t⁻¹)
    (by rw [← mixedOneParam_mul, mul_inv_cancel, mixedOneParam_one]) fInf

end ArchDirectionalDeriv

/-! ### Global directional derivative operator on `SchwartzBruhat K` -/

section GlobalDirectionalDeriv

variable {K : Type*} [Field K] [NumberField K]

/-- The global directional derivative operator `D_γ` on `SchwartzBruhat K`, obtained by lifting
`archDirectionalDerivCLM γ` via `SchwartzBruhat.liftArchCLM`. -/
def directionalDerivCLM (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) :
    SchwartzBruhat K →L[ℂ] SchwartzBruhat K :=
  SchwartzBruhat.liftArchCLM (archDirectionalDerivCLM γ)

@[simp]
theorem directionalDerivCLM_pureTensor (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (fInf : 𝓢(mixedSpace K, ℂ)) (φ : FiniteSchwartzBruhat K) :
    directionalDerivCLM γ (SchwartzBruhat.pureTensor fInf φ) =
      SchwartzBruhat.pureTensor (archDirectionalDerivCLM γ fInf) φ := by
  exact SchwartzBruhat.liftArchCLM_pureTensor (archDirectionalDerivCLM γ) fInf φ

/-- Evaluation of `directionalDerivCLM γ f` at `0 : AdeleRing (𝓞 K) K` vanishes. -/
theorem directionalDerivCLM_apply_zero (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (f : SchwartzBruhat K) :
    directionalDerivCLM γ f 0 = 0 := by
  induction f using SchwartzBruhat.induction_on with
  | hpure fInf φ =>
    rw [directionalDerivCLM_pureTensor, SchwartzBruhat.pureTensor_apply]
    change archDirectionalDerivCLM γ fInf (InfiniteAdeleRing.ringEquiv_mixedSpace K 0) * φ 0 = 0
    rw [map_zero, archDirectionalDerivCLM_apply_zero, zero_mul]
  | hzero => simp
  | hadd f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | hsmul c f₁ ih₁ => simp [map_smul, ih₁]

/-- `directionalDerivCLM γ` commutes with right-multiplicative pullback by any idele `g`. -/
theorem directionalDerivCLM_comm_idelePullback (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (g : IdeleGroup (𝓞 K) K) (f : SchwartzBruhat K) :
    directionalDerivCLM γ (SchwartzBruhat.idelePullbackCLM g f) =
      SchwartzBruhat.idelePullbackCLM g (directionalDerivCLM γ f) := by
  let a : mixedSpace K := InfiniteAdeleRing.ringEquiv_mixedSpace K (g : AdeleRing (𝓞 K) K).1
  let b : mixedSpace K :=
    InfiniteAdeleRing.ringEquiv_mixedSpace K ((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).1
  have hab : a * b = 1 := by
    rw [← map_mul, ← AdeleRing.fst_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Prod.fst_one, map_one]
  let gFin : (FiniteAdeleRing (𝓞 K) K)ˣ := IdeleGroup.toFiniteIdele (𝓞 K) K g
  induction f using SchwartzBruhat.induction_on with
  | hpure fInf φ =>
    have hpull (hInf : 𝓢(mixedSpace K, ℂ)) :
        SchwartzBruhat.idelePullbackCLM g (SchwartzBruhat.pureTensor hInf φ) =
          SchwartzBruhat.pureTensor
            (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (archMulCLE a b hab) hInf)
            (FiniteSchwartzBruhat.mulPullback gFin φ) := by
      ext x
      rw [SchwartzBruhat.idelePullbackCLM_apply, SchwartzBruhat.pureTensor_apply,
        SchwartzBruhat.pureTensor_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
        Function.comp_apply, archMulCLE_apply, FiniteSchwartzBruhat.mulPullback_apply,
        AdeleRing.fst_mul, map_mul, mul_comm a, IdeleGroup.coe_toFiniteIdele]
      rfl
    rw [hpull fInf, directionalDerivCLM_pureTensor, directionalDerivCLM_pureTensor,
      hpull (archDirectionalDerivCLM γ fInf), archDirectionalDerivCLM_comp_archMulCLE]
  | hzero => simp
  | hadd f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | hsmul c f₁ ih₁ => simp [map_smul, ih₁]

private lemma pureTensor_oneParam_eq (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (fInf : 𝓢(mixedSpace K, ℂ)) (φ : FiniteSchwartzBruhat K) (x : AdeleRing (𝓞 K) K)
    {s : ℝ} (hs : 0 < s) :
    SchwartzBruhat.pureTensor fInf φ ((γ (posNNRealUnits s hs) : AdeleRing (𝓞 K) K) * x) =
      fInf (mixedOneParamReal γ s * InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) * φ x.2 := by
  rw [SchwartzBruhat.pureTensor_apply, AdeleRing.fst_mul, map_mul,
    ← mixedOneParam_eq, ← mixedOneParamReal_eq_mixedOneParam γ hs]
  have hsnd : ((γ (posNNRealUnits s hs) : AdeleRing (𝓞 K) K) * x).2 = x.2 := by
    change ((γ (posNNRealUnits s hs) : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) * x.2 = x.2
    rw [coe_snd_oneParamSubgroup_eq_one, one_mul]
  rw [hsnd]

/-- Differentiation along a continuous one-parameter subgroup `γ` for any global Schwartz–Bruhat
function `f : SchwartzBruhat K` and `x : AdeleRing (𝓞 K) K`. -/
theorem hasDerivAt_schwartzBruhat_oneParam (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (f : SchwartzBruhat K) (x : AdeleRing (𝓞 K) K) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ ↦ if hs : 0 < s then f ((γ (posNNRealUnits s hs) : AdeleRing (𝓞 K) K) * x) else 0)
      ((t⁻¹ : ℂ) * directionalDerivCLM γ f
        ((γ (posNNRealUnits t ht) : AdeleRing (𝓞 K) K) * x)) t := by
  induction f using SchwartzBruhat.induction_on with
  | hpure fInf φ =>
    set xInf : mixedSpace K := InfiniteAdeleRing.ringEquiv_mixedSpace K x.1
    have hev : (fun s : ℝ ↦ if hs : 0 < s then
          SchwartzBruhat.pureTensor fInf φ ((γ (posNNRealUnits s hs) : AdeleRing (𝓞 K) K) * x)
        else 0) =ᶠ[𝓝 t] fun s : ℝ ↦ fInf (mixedOneParamReal γ s * xInf) * φ x.2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hs' : 0 < s := hs
      rw [dite_eq_left_of_eq_true (eq_true hs'), pureTensor_oneParam_eq γ fInf φ x hs']
    have hval : (t⁻¹ : ℂ) * archDirectionalDerivCLM γ fInf (mixedOneParamReal γ t * xInf) * φ x.2 =
        (t⁻¹ : ℂ) * directionalDerivCLM γ (SchwartzBruhat.pureTensor fInf φ)
          ((γ (posNNRealUnits t ht) : AdeleRing (𝓞 K) K) * x) := by
      rw [directionalDerivCLM_pureTensor, pureTensor_oneParam_eq γ _ φ x ht, mul_assoc]
    exact (hval ▸ (hasDerivAt_archPullback γ fInf xInf ht).mul_const (φ x.2)).congr_of_eventuallyEq
      hev
  | hzero =>
    have heq : (fun s : ℝ ↦ if hs : 0 < s then
          (0 : SchwartzBruhat K) ((γ (posNNRealUnits s hs) : AdeleRing (𝓞 K) K) * x) else 0) =
        fun _ ↦ (0 : ℂ) := funext fun s ↦ by split_ifs <;> simp
    rw [heq, map_zero, SchwartzBruhat.zero_apply, mul_zero]; exact hasDerivAt_const t (0 : ℂ)
  | hadd f₁ f₂ ih₁ ih₂ =>
    have heq : (fun s : ℝ ↦ if hs : 0 < s then
          (f₁ + f₂) ((γ (posNNRealUnits s hs) : AdeleRing (𝓞 K) K) * x) else 0) =
        (fun s : ℝ ↦ if hs : 0 < s then
          f₁ ((γ (posNNRealUnits s hs) : AdeleRing (𝓞 K) K) * x) else 0) +
        (fun s : ℝ ↦ if hs : 0 < s then
          f₂ ((γ (posNNRealUnits s hs) : AdeleRing (𝓞 K) K) * x) else 0) :=
      funext fun s ↦ by simp only [Pi.add_apply]; split_ifs <;> simp
    rw [heq, map_add, SchwartzBruhat.add_apply, mul_add]; exact ih₁.add ih₂
  | hsmul c f₁ ih₁ =>
    have heq : (fun s : ℝ ↦ if hs : 0 < s then
          (c • f₁) ((γ (posNNRealUnits s hs) : AdeleRing (𝓞 K) K) * x) else 0) =
        fun s : ℝ ↦ c * (if hs : 0 < s then
          f₁ ((γ (posNNRealUnits s hs) : AdeleRing (𝓞 K) K) * x) else 0) :=
      funext fun s ↦ by split_ifs <;> simp
    rw [heq, map_smul, SchwartzBruhat.smul_apply]
    have hval : c * ((t⁻¹ : ℂ) * directionalDerivCLM γ f₁
        ((γ (posNNRealUnits t ht) : AdeleRing (𝓞 K) K) * x)) =
        (t⁻¹ : ℂ) * (c * directionalDerivCLM γ f₁
          ((γ (posNNRealUnits t ht) : AdeleRing (𝓞 K) K) * x)) := by ring
    exact hval ▸ ih₁.const_mul c

/-- Difference-quotient convergence to the directional derivative on `SchwartzBruhat K` as
`t → 1` in `ℝ≥0ˣ`. -/
theorem tendsto_directionalDeriv_diffQuot (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (f : SchwartzBruhat K) (x : AdeleRing (𝓞 K) K) :
    Tendsto
      (fun t : ℝ≥0ˣ ↦
        ((((t : ℝ≥0) : ℝ) - 1 : ℂ))⁻¹ * (f ((γ t : AdeleRing (𝓞 K) K) * x) - f x))
      (𝓝[≠] (1 : ℝ≥0ˣ)) (𝓝 (directionalDerivCLM γ f x)) := by
  let g : ℝ → ℂ := fun s ↦
    if hs : 0 < s then f ((γ (posNNRealUnits s hs) : AdeleRing (𝓞 K) K) * x) else 0
  have hg1 : g 1 = f x := by simp [g, zero_lt_one]
  have hderiv : HasDerivAt g (directionalDerivCLM γ f x) 1 := by
    simpa [g] using hasDerivAt_schwartzBruhat_oneParam γ f x zero_lt_one
  have hcoe_cont : Continuous (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.comp Units.continuous_val
  have hcoe_tendsto : Tendsto (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ))
      (𝓝[≠] (1 : ℝ≥0ˣ)) (𝓝[≠] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h1 : ContinuousAt (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) 1 := hcoe_cont.continuousAt
      simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht hEq
      exact ht (Units.ext (NNReal.eq hEq))
  refine ((hasDerivAt_iff_tendsto_slope.mp hderiv).comp hcoe_tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  change slope g 1 ((t : ℝ≥0) : ℝ) = _
  rw [slope, vsub_eq_sub, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_sub,
    Complex.ofReal_one, hg1]
  have ht_pos : 0 < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr t.ne_zero.bot_lt
  simp only [g, dite_eq_left_of_eq_true (eq_true ht_pos), posNNRealUnits_coe]

/-- Smoothness (`C^∞`) of the one-parameter flow `s ↦ f (γ(s) * x)` on `(0, ∞)` for every
global Schwartz–Bruhat function `f`. -/
theorem contDiffOn_schwartzBruhat_oneParam (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (f : SchwartzBruhat K) (x : AdeleRing (𝓞 K) K) :
    ContDiffOn ℝ ∞
      (fun s : ℝ ↦ if hs : 0 < s then f ((γ (posNNRealUnits s hs) : AdeleRing (𝓞 K) K) * x) else 0)
      (Set.Ioi (0 : ℝ)) := by
  induction f using SchwartzBruhat.induction_on with
  | hpure fInf φ =>
    set xInf : mixedSpace K := InfiniteAdeleRing.ringEquiv_mixedSpace K x.1
    have hmul : ContDiffOn ℝ ∞ (fun s : ℝ ↦ mixedOneParamReal γ s * xInf) (Set.Ioi (0 : ℝ)) :=
      ((mulRightCLM xInf).contDiff.comp_contDiffOn (contDiffOn_mixedOneParamReal γ)).of_le (by simp)
    exact (((fInf.smooth ⊤).comp_contDiffOn hmul).mul (contDiffOn_const (c := φ x.2))).congr
      fun s hs ↦ by
        have hs' : 0 < s := hs
        rw [dite_eq_left_of_eq_true (eq_true hs'), pureTensor_oneParam_eq γ fInf φ x hs']; rfl
  | hzero =>
    exact (contDiffOn_const (c := (0 : ℂ))).congr fun s hs ↦ by have hs' : 0 < s := hs; simp [hs']
  | hadd f₁ f₂ ih₁ ih₂ =>
    exact (ih₁.add ih₂).congr fun s hs ↦ by have hs' : 0 < s := hs; simp [hs']
  | hsmul c f₁ ih₁ =>
    exact ((contDiffOn_const (c := c)).mul ih₁).congr fun s hs ↦ by
      have hs' : 0 < s := hs; simp [hs']

end GlobalDirectionalDeriv

/-! ### Difference-quotient Schwartz family, uniform rapid decay, and Schwartz continuity -/

section DiffQuotAndContinuity

variable {K : Type*} [Field K] [NumberField K]

/-- Difference-quotient error family in `𝓢(mixedSpace K, ℂ)`:
`(t - 1)⁻¹ • (archPullbackCLM γ t fInf - fInf) - archDirectionalDerivCLM γ fInf` for `t ≠ 1`,
and `0` at `t = 1`. -/
def archDiffQuotError (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (fInf : 𝓢(mixedSpace K, ℂ)) (t : ℝ≥0ˣ) : 𝓢(mixedSpace K, ℂ) :=
  if t = 1 then 0
  else ((((t : ℝ≥0) : ℝ) - 1 : ℂ))⁻¹ • (archPullbackCLM γ t fInf - fInf) -
    archDirectionalDerivCLM γ fInf

@[simp]
theorem archDiffQuotError_one (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (fInf : 𝓢(mixedSpace K, ℂ)) :
    archDiffQuotError γ fInf 1 = 0 := by
  simp [archDiffQuotError]

/-- Evaluation formula for `archDiffQuotError` when `t ≠ 1`. -/
theorem archDiffQuotError_apply_of_ne_one (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (fInf : 𝓢(mixedSpace K, ℂ)) {t : ℝ≥0ˣ} (ht : t ≠ 1) (x : mixedSpace K) :
    archDiffQuotError γ fInf t x =
      ((((t : ℝ≥0) : ℝ) - 1 : ℂ))⁻¹ * (fInf (mixedOneParam γ t * x) - fInf x) -
        archDirectionalDerivCLM γ fInf x := by
  simp [archDiffQuotError, ht, smul_eq_mul]

private lemma one_add_mul_sub_one_pos {t θ : ℝ} (ht : 0 < t) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    0 < 1 + θ * (t - 1) := by
  rw [show 1 + θ * (t - 1) = (1 - θ) * 1 + θ * t by ring]
  by_cases hθ : θ = 0
  · subst hθ; norm_num
  · linarith [mul_nonneg (sub_nonneg.mpr hθ1) zero_le_one,
      mul_pos (lt_of_le_of_ne hθ0 (Ne.symm hθ)) ht]

/-- Fundamental-theorem-of-calculus integral representation of `archDiffQuotError`. -/
theorem archDiffQuotError_eq_integral (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (fInf : 𝓢(mixedSpace K, ℂ)) (t : ℝ≥0ˣ) (x : mixedSpace K) :
    archDiffQuotError γ fInf t x =
      ∫ θ in (0 : ℝ)..1,
        (((1 + θ * (((t : ℝ≥0) : ℝ) - 1) : ℝ) : ℂ)⁻¹ *
            archDirectionalDerivCLM γ fInf
              (mixedOneParamReal γ (1 + θ * (((t : ℝ≥0) : ℝ) - 1)) * x) -
          archDirectionalDerivCLM γ fInf x) := by
  by_cases ht1 : t = 1
  · subst ht1; simp [mixedOneParamReal_one]
  · set u : ℝ := ((t : ℝ≥0) : ℝ)
    have hu_pos : 0 < u := NNReal.coe_pos.mpr t.ne_zero.bot_lt
    have hu_subC_ne : ((u - 1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ ht1 (Units.ext (NNReal.eq h)))
    let s : ℝ → ℝ := fun θ ↦ 1 + θ * (u - 1)
    have hs_pos : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, 0 < s θ := fun θ hθ ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hθ; exact one_add_mul_sub_one_pos hu_pos hθ.1 hθ.2
    let F : ℝ → ℂ := fun θ ↦ fInf (mixedOneParamReal γ (s θ) * x)
    let G : ℝ → ℂ := fun θ ↦
      ((s θ : ℂ))⁻¹ * archDirectionalDerivCLM γ fInf (mixedOneParamReal γ (s θ) * x)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (((u - 1 : ℝ) : ℂ) * G θ) θ := by
      intro θ hθ
      have hs_deriv : HasDerivAt s (u - 1) θ := by
        simpa [s] using (hasDerivAt_id θ).mul_const (u - 1) |>.const_add 1
      have hval : (u - 1) • (((s θ : ℂ))⁻¹ *
          archDirectionalDerivCLM γ fInf (mixedOneParamReal γ (s θ) * x)) =
          ((u - 1 : ℝ) : ℂ) * G θ := Complex.real_smul
      exact hval ▸ (hasDerivAt_archPullback γ fInf x (hs_pos θ hθ)).scomp θ hs_deriv
    have hG_int : IntervalIntegrable G MeasureTheory.volume 0 1 := by
      have hs_cont : Continuous s := continuous_const.add (continuous_id.mul continuous_const)
      have hinv_cont : ContinuousOn (fun θ ↦ ((s θ : ℂ))⁻¹) (Set.uIcc (0 : ℝ) 1) :=
        (Complex.continuous_ofReal.comp hs_cont).continuousOn.inv₀ fun θ hθ ↦
          Complex.ofReal_ne_zero.mpr (hs_pos θ hθ).ne'
      have hmix_cont : ContinuousOn (fun θ ↦ mixedOneParamReal γ (s θ) * x) (Set.uIcc (0 : ℝ) 1) :=
        ((contDiffOn_mixedOneParamReal γ).continuousOn.comp hs_cont.continuousOn
          fun θ hθ ↦ hs_pos θ hθ).mul continuousOn_const
      exact (hinv_cont.mul ((archDirectionalDerivCLM γ fInf).continuous.comp_continuousOn
        hmix_cont)).intervalIntegrable
    have hftc : ((u - 1 : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..1, G θ =
        fInf (mixedOneParam γ t * x) - fInf x := by
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hG_int.const_mul _)]
      simp [F, s, u, mixedOneParamReal_one]
    have hdiv : ∫ θ in (0 : ℝ)..1, G θ =
        ((u - 1 : ℝ) : ℂ)⁻¹ * (fInf (mixedOneParam γ t * x) - fInf x) := by
      rw [← hftc, ← mul_assoc, inv_mul_cancel₀ hu_subC_ne, one_mul]
    rw [archDiffQuotError_apply_of_ne_one γ fInf ht1 x]
    have hcast : (((t : ℝ≥0) : ℝ) - 1 : ℂ) = ((u - 1 : ℝ) : ℂ) := by simp [u]
    rw [hcast, ← hdiv, intervalIntegral.integral_sub hG_int intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul]

private lemma exists_norm_mixedOneParamReal_inv_le (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ M : ℝ, 0 < M ∧ ∀ s ∈ Set.Icc a b, ‖mixedOneParamReal γ s⁻¹‖ ≤ M := by
  have hinv_cont : ContinuousOn (fun s : ℝ ↦ mixedOneParamReal γ s⁻¹) (Set.Icc a b) :=
    (contDiffOn_mixedOneParamReal γ).continuousOn.comp
      (continuousOn_inv₀.mono fun s hs ↦ (lt_of_lt_of_le ha hs.1).ne')
      fun s hs ↦ inv_pos.mpr (lt_of_lt_of_le ha hs.1)
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hinv_cont.norm
  exact ⟨‖mixedOneParamReal γ s₀⁻¹‖ + 1, by positivity,
    fun s hs ↦ (hs₀ hs).trans (le_add_of_nonneg_right zero_le_one)⟩

/-- Uniform `O(|t - 1|)` polynomial-weighted rapid-decay estimate for `archDiffQuotError` on any
compact interval `[a, b] ⊂ (0, ∞)` containing `1`. -/
theorem exists_uniform_norm_pow_mul_archDiffQuotError_le
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (fInf : 𝓢(mixedSpace K, ℂ))
    {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb1 : 1 ≤ b) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ≥0ˣ, a ≤ ((t : ℝ≥0) : ℝ) → ((t : ℝ≥0) : ℝ) ≤ b →
        ∀ x : mixedSpace K,
          ‖x‖ ^ N * ‖archDiffQuotError γ fInf t x‖ ≤ C * |((t : ℝ≥0) : ℝ) - 1| := by
  set g : 𝓢(mixedSpace K, ℂ) := archDirectionalDerivCLM γ fInf
  set h : 𝓢(mixedSpace K, ℂ) := archDirectionalDerivCLM γ g
  obtain ⟨M, hM_pos, hM⟩ := exists_norm_mixedOneParamReal_inv_le γ ha (ha1.trans hb1)
  set S₁ : ℝ := SchwartzMap.seminorm ℝ N 0 g
  set S₂ : ℝ := SchwartzMap.seminorm ℝ N 0 h
  have hS₁ : 0 ≤ S₁ := apply_nonneg _ _
  have hS₂ : 0 ≤ S₂ := apply_nonneg _ _
  set C : ℝ := M ^ N * (a⁻¹ ^ 2 * (S₁ + S₂))
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun t hta htb x ↦ ?_⟩
  set u : ℝ := ((t : ℝ≥0) : ℝ)
  have hdiff_bound : ∀ r ∈ Set.Icc a b,
      ‖x‖ ^ N * ‖((r : ℂ))⁻¹ * g (mixedOneParamReal γ r * x) - g x‖ ≤ C * |r - 1| := by
    intro r hr
    by_cases hxN0 : ‖x‖ ^ N = 0
    · rw [hxN0, zero_mul]; exact mul_nonneg hC (abs_nonneg _)
    have hxN_pos : 0 < ‖x‖ ^ N := lt_of_le_of_ne (pow_nonneg (norm_nonneg x) N) (Ne.symm hxN0)
    let Φ : ℝ → ℂ := fun ρ ↦ ((ρ : ℂ))⁻¹ * g (mixedOneParamReal γ ρ * x)
    let Φ' : ℝ → ℂ := fun ρ ↦
      -(((ρ : ℂ) ^ 2)⁻¹ * g (mixedOneParamReal γ ρ * x)) +
        ((ρ : ℂ) ^ 2)⁻¹ * h (mixedOneParamReal γ ρ * x)
    have hsub : Set.uIcc (1 : ℝ) r ⊆ Set.Icc a b := Set.uIcc_subset_Icc ⟨ha1, hb1⟩ hr
    have hΦ_deriv : ∀ ρ ∈ Set.uIcc (1 : ℝ) r, HasDerivAt Φ (Φ' ρ) ρ := by
      intro ρ hρ
      have hρ_pos : 0 < ρ := lt_of_lt_of_le ha (hsub hρ).1
      have hinv : HasDerivAt (fun τ : ℝ ↦ ((τ : ℂ))⁻¹) (-(((ρ : ℂ) ^ 2)⁻¹)) ρ := by
        have h0 := (Complex.ofRealCLM.hasDerivAt (x := ρ)).inv
          (Complex.ofReal_ne_zero.mpr hρ_pos.ne')
        have hfun : ((Complex.ofRealCLM : ℝ → ℂ)⁻¹) = fun τ : ℝ ↦ ((τ : ℂ))⁻¹ := rfl
        have hval : -Complex.ofRealCLM 1 / Complex.ofRealCLM ρ ^ 2 = -(((ρ : ℂ) ^ 2)⁻¹) := by
          simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]; ring
        rw [hfun, hval] at h0; exact h0
      have hg_deriv : HasDerivAt (fun τ : ℝ ↦ g (mixedOneParamReal γ τ * x))
          (((ρ : ℂ))⁻¹ * h (mixedOneParamReal γ ρ * x)) ρ := by
        simpa [Complex.ofReal_inv] using hasDerivAt_archPullback γ g x hρ_pos
      have hval : -(((ρ : ℂ) ^ 2)⁻¹) * g (mixedOneParamReal γ ρ * x) +
          ((ρ : ℂ))⁻¹ * (((ρ : ℂ))⁻¹ * h (mixedOneParamReal γ ρ * x)) = Φ' ρ := by
        simp only [Φ', sq, mul_inv]; ring
      exact hval ▸ hinv.mul hg_deriv
    have hΦ'_cont : ContinuousOn Φ' (Set.uIcc (1 : ℝ) r) := by
      have hsq : ContinuousOn (fun ρ : ℝ ↦ ((ρ : ℂ) ^ 2)⁻¹) (Set.uIcc (1 : ℝ) r) :=
        ((Complex.continuous_ofReal.pow 2).continuousOn).inv₀ fun ρ hρ ↦
          pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le ha (hsub hρ).1).ne')
      have hmix : ContinuousOn (fun ρ ↦ mixedOneParamReal γ ρ * x) (Set.uIcc (1 : ℝ) r) :=
        ((contDiffOn_mixedOneParamReal γ).continuousOn.mono
          fun ρ hρ ↦ lt_of_lt_of_le ha (hsub hρ).1).mul continuousOn_const
      exact (hsq.mul (g.continuous.comp_continuousOn hmix)).neg.add
        (hsq.mul (h.continuous.comp_continuousOn hmix))
    have hftc : ∫ ρ in (1 : ℝ)..r, Φ' ρ = Φ r - g x := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv hΦ'_cont.intervalIntegrable]
      simp [Φ, mixedOneParamReal_one]
    have hbound : ∀ ρ ∈ Set.uIoc (1 : ℝ) r, ‖x‖ ^ N * ‖Φ' ρ‖ ≤ C := by
      intro ρ hρ
      have hρ_mem : ρ ∈ Set.Icc a b := hsub (Set.uIoc_subset_uIcc hρ)
      have hρ_pos : 0 < ρ := lt_of_lt_of_le ha hρ_mem.1
      set y : mixedSpace K := mixedOneParamReal γ ρ * x
      have hx_le : ‖x‖ ≤ M * ‖y‖ := by
        have hx_eq : x = mixedOneParamReal γ ρ⁻¹ * y := by
          simp only [y, ← mul_assoc, ← mixedOneParamReal_mul γ (inv_pos.mpr hρ_pos) hρ_pos,
            inv_mul_cancel₀ hρ_pos.ne', mixedOneParamReal_one, one_mul]
        rw [hx_eq]
        exact (norm_mul_le_mixedSpace _ _).trans
          (mul_le_mul_of_nonneg_right (hM ρ hρ_mem) (norm_nonneg y))
      have hxN : ‖x‖ ^ N ≤ M ^ N * ‖y‖ ^ N :=
        (pow_le_pow_left₀ (norm_nonneg x) hx_le N).trans_eq (mul_pow M ‖y‖ N)
      have hinv2 : ‖((ρ : ℂ) ^ 2)⁻¹‖ ≤ a⁻¹ ^ 2 := by
        rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos, ← inv_pow]
        exact pow_le_pow_left₀ (inv_nonneg.mpr hρ_pos.le) (inv_anti₀ ha hρ_mem.1) 2
      have hΦ'_le : ‖Φ' ρ‖ ≤ a⁻¹ ^ 2 * (‖g y‖ + ‖h y‖) :=
        (norm_add_le _ _).trans <| by
          rw [norm_neg, norm_mul, norm_mul, ← mul_add]
          exact mul_le_mul_of_nonneg_right hinv2 (by positivity)
      have hgy := SchwartzMap.norm_pow_mul_le_seminorm ℝ g N y
      have hhy := SchwartzMap.norm_pow_mul_le_seminorm ℝ h N y
      calc
        ‖x‖ ^ N * ‖Φ' ρ‖ ≤ (M ^ N * ‖y‖ ^ N) * (a⁻¹ ^ 2 * (‖g y‖ + ‖h y‖)) :=
          mul_le_mul hxN hΦ'_le (norm_nonneg _) (by positivity)
        _ = M ^ N * (a⁻¹ ^ 2 * (‖y‖ ^ N * ‖g y‖ + ‖y‖ ^ N * ‖h y‖)) := by ring
        _ ≤ C := by dsimp [C]; gcongr
    have hint_le : ‖Φ r - g x‖ ≤ (C / ‖x‖ ^ N) * |r - 1| := by
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun ρ hρ ↦
        (le_div_iff₀' hxN_pos).mpr (hbound ρ hρ)
    calc
      ‖x‖ ^ N * ‖Φ r - g x‖ ≤ ‖x‖ ^ N * (C / ‖x‖ ^ N * |r - 1|) :=
        mul_le_mul_of_nonneg_left hint_le (pow_nonneg (norm_nonneg x) N)
      _ = C * |r - 1| := by field_simp [hxN0]
  rw [archDiffQuotError_eq_integral]
  by_cases hxN0 : ‖x‖ ^ N = 0
  · rw [hxN0, zero_mul]; exact mul_nonneg hC (abs_nonneg _)
  · have hxN_pos : 0 < ‖x‖ ^ N := lt_of_le_of_ne (pow_nonneg (norm_nonneg x) N) (Ne.symm hxN0)
    have hint : ‖∫ θ in (0 : ℝ)..1,
        (((1 + θ * (u - 1) : ℝ) : ℂ)⁻¹ *
            g (mixedOneParamReal γ (1 + θ * (u - 1)) * x) - g x)‖ ≤
        (C * |u - 1| / ‖x‖ ^ N) * |(1 : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at hθ
      have hr_mem : 1 + θ * (u - 1) ∈ Set.Icc a b := by
        rw [show 1 + θ * (u - 1) = (1 - θ) * 1 + θ * u by ring]
        constructor <;> nlinarith [hθ.1, hθ.2]
      have hr_sub : |(1 + θ * (u - 1)) - 1| ≤ |u - 1| := by
        rw [show (1 + θ * (u - 1)) - 1 = θ * (u - 1) by ring, abs_mul, abs_of_nonneg hθ.1.le]
        exact mul_le_of_le_one_left (abs_nonneg _) hθ.2
      exact (le_div_iff₀' hxN_pos).mpr
        ((hdiff_bound _ hr_mem).trans (mul_le_mul_of_nonneg_left hr_sub hC))
    rw [sub_zero, abs_one, mul_one] at hint
    calc
      ‖x‖ ^ N * ‖∫ θ in (0 : ℝ)..1,
          (((1 + θ * (u - 1) : ℝ) : ℂ)⁻¹ *
              g (mixedOneParamReal γ (1 + θ * (u - 1)) * x) - g x)‖ ≤
          ‖x‖ ^ N * (C * |u - 1| / ‖x‖ ^ N) :=
        mul_le_mul_of_nonneg_left hint (pow_nonneg (norm_nonneg x) N)
      _ = C * |u - 1| := by field_simp [hxN0]

/-- Uniform rapid-decay bound on any compact subinterval `[a, b] ⊂ (0, ∞)` containing `1` for
`archDiffQuotError`. -/
theorem exists_uniform_rpow_archDiffQuotError_le
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (fInf : 𝓢(mixedSpace K, ℂ))
    {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb1 : 1 ≤ b) (N : ℕ) :
    ∃ r : ℝ, 0 ≤ r ∧
      ∀ t : ℝ≥0ˣ, a ≤ ((t : ℝ≥0) : ℝ) → ((t : ℝ≥0) : ℝ) ≤ b →
        ∀ x : mixedSpace K, ‖x‖ ^ N * ‖archDiffQuotError γ fInf t x‖ ≤ r := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_uniform_norm_pow_mul_archDiffQuotError_le γ fInf ha ha1 hb1 N
  refine ⟨C * (b - a), mul_nonneg hC (by linarith), fun t hta htb x ↦ ?_⟩
  exact (hbound t hta htb x).trans
    (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) hC)

private lemma schwartzSeminorm_sum_le {ι : Type*} (k n : ℕ)
    (s : Finset ι) (f : ι → 𝓢(mixedSpace K, ℂ)) :
    SchwartzMap.seminorm ℝ k n (∑ i ∈ s, f i) ≤ ∑ i ∈ s, SchwartzMap.seminorm ℝ k n (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add (SchwartzMap.seminorm ℝ k n) _ _).trans (add_le_add_right ih _)

private lemma iteratedLineDerivOp_compCLMOfContinuousLinearEquiv
    {n : ℕ} (m : Fin n → mixedSpace K) (g : mixedSpace K ≃L[ℝ] mixedSpace K)
    (fInf : 𝓢(mixedSpace K, ℂ)) :
    ∂^{m} (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ g fInf) =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ g (∂^{g ∘ m} fInf) := by
  induction n with
  | zero => simp [LineDeriv.iteratedLineDerivOp_fin_zero]
  | succ n ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, ih (Fin.tail m),
      SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv,
      LineDeriv.iteratedLineDerivOp_succ_left]
    rfl

private lemma continuousMultilinearMap_apply_eq_sum_stdBasis {n : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ mixedSpace K) ℂ) (v : Fin n → mixedSpace K) :
    L v = ∑ ι : Fin n → mixedEmbedding.index K,
      (∏ j : Fin n, (mixedEmbedding.stdBasis K).repr (v j) (ι j)) •
        L (fun j ↦ mixedEmbedding.stdBasis K (ι j)) := by
  let b := mixedEmbedding.stdBasis K
  have hv : v = fun j ↦ ∑ i : mixedEmbedding.index K, (b.repr (v j) i) • b i :=
    funext fun j ↦ (b.sum_repr (v j)).symm
  conv_lhs => rw [hv]
  rw [ContinuousMultilinearMap.map_sum_finset]
  exact Finset.sum_congr rfl fun ι _ ↦ L.map_smul_univ (fun j ↦ b.repr (v j) (ι j)) _

private lemma abs_stdBasis_repr_le_norm (x : mixedSpace K) (i : mixedEmbedding.index K) :
    |(mixedEmbedding.stdBasis K).repr x i| ≤ ‖x‖ := by
  rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
  rcases i with w | ⟨w, j⟩
  · rw [mixedEmbedding.stdBasis_apply_isReal, ← Real.norm_eq_abs, ← normAtPlace_apply_of_isReal w.2]
    exact Finset.le_sup' (f := fun v ↦ normAtPlace v x) (Finset.mem_univ w.1)
  · fin_cases j
    · change |((mixedEmbedding.stdBasis K).repr x) (Sum.inr (w, 0))| ≤ _
      rw [mixedEmbedding.stdBasis_apply_isComplex_fst]
      exact (Complex.abs_re_le_norm (x.2 w)).trans <|
        (normAtPlace_apply_of_isComplex w.2 x).symm ▸
          Finset.le_sup' (f := fun v ↦ normAtPlace v x) (Finset.mem_univ w.1)
    · change |((mixedEmbedding.stdBasis K).repr x) (Sum.inr (w, 1))| ≤ _
      rw [mixedEmbedding.stdBasis_apply_isComplex_snd]
      exact (Complex.abs_im_le_norm (x.2 w)).trans <|
        (normAtPlace_apply_of_isComplex w.2 x).symm ▸
          Finset.le_sup' (f := fun v ↦ normAtPlace v x) (Finset.mem_univ w.1)

private lemma schwartzSeminorm_le_sum_iteratedLineDerivOp
    (k n : ℕ) (fInf : 𝓢(mixedSpace K, ℂ)) :
    SchwartzMap.seminorm ℝ k n fInf ≤
      ∑ ι : Fin n → mixedEmbedding.index K,
        SchwartzMap.seminorm ℝ k 0 (∂^{fun j ↦ mixedEmbedding.stdBasis K (ι j)} fInf) := by
  refine SchwartzMap.seminorm_le_bound ℝ k n fInf
    (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _) fun x ↦ ?_
  have hop : ‖iteratedFDeriv ℝ n fInf x‖ ≤ ∑ ι : Fin n → mixedEmbedding.index K,
      ‖iteratedFDeriv ℝ n fInf x (fun j ↦ mixedEmbedding.stdBasis K (ι j))‖ := by
    refine ContinuousMultilinearMap.opNorm_le_bound
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
    rw [continuousMultilinearMap_apply_eq_sum_stdBasis _ v, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ι _ ↦ ?_)
    rw [_root_.norm_smul, Real.norm_eq_abs, Finset.abs_prod, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ abs_stdBasis_repr_le_norm (v j) _)
      (norm_nonneg _)
  calc
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n fInf x‖ ≤
        ‖x‖ ^ k * ∑ ι : Fin n → mixedEmbedding.index K,
          ‖iteratedFDeriv ℝ n fInf x (fun j ↦ mixedEmbedding.stdBasis K (ι j))‖ :=
      mul_le_mul_of_nonneg_left hop (by positivity)
    _ = ∑ ι : Fin n → mixedEmbedding.index K,
          ‖x‖ ^ k * ‖(∂^{fun j ↦ mixedEmbedding.stdBasis K (ι j)} fInf) x‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    _ ≤ ∑ ι : Fin n → mixedEmbedding.index K,
          SchwartzMap.seminorm ℝ k 0 (∂^{fun j ↦ mixedEmbedding.stdBasis K (ι j)} fInf) :=
      Finset.sum_le_sum fun _ _ ↦ SchwartzMap.norm_pow_mul_le_seminorm ℝ _ k x

private lemma tendsto_seminorm_zero_archDiffQuotError
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (fInf : 𝓢(mixedSpace K, ℂ)) (k : ℕ) :
    Tendsto (fun t : ℝ≥0ˣ ↦ SchwartzMap.seminorm ℝ k 0 (archDiffQuotError γ fInf t))
      (𝓝 (1 : ℝ≥0ˣ)) (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_norm_pow_mul_archDiffQuotError_le γ fInf
    (a := 1 / 2) (b := 2) (by norm_num) (by norm_num) (by norm_num) k
  have hcoe_cont : Continuous (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.comp Units.continuous_val
  have hmem : {t : ℝ≥0ˣ | (1 / 2 : ℝ) < ((t : ℝ≥0) : ℝ) ∧ ((t : ℝ≥0) : ℝ) < 2} ∈ 𝓝 (1 : ℝ≥0ˣ) :=
    ((isOpen_Ioi.preimage hcoe_cont).inter (isOpen_Iio.preimage hcoe_cont)).mem_nhds (by norm_num)
  have hle : ∀ᶠ t : ℝ≥0ˣ in 𝓝 (1 : ℝ≥0ˣ),
      SchwartzMap.seminorm ℝ k 0 (archDiffQuotError γ fInf t) ≤ C * |((t : ℝ≥0) : ℝ) - 1| := by
    filter_upwards [hmem] with t ⟨ht1, ht2⟩
    refine SchwartzMap.seminorm_le_bound ℝ k 0 _ (mul_nonneg hC (abs_nonneg _)) fun x ↦ ?_
    rw [norm_iteratedFDeriv_zero]; exact hbound t ht1.le ht2.le x
  have hsub0 : Tendsto (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ) - 1) (𝓝 (1 : ℝ≥0ˣ)) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ) - 1) := hcoe_cont.sub continuous_const
    simpa using (hcont.continuousAt (x := (1 : ℝ≥0ˣ))).tendsto
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ apply_nonneg _ _) hle
    (by simpa using hsub0.abs.const_mul C)

private lemma iteratedLineDerivOp_mul_eq_sum_stdBasis {n : ℕ}
    (a : mixedSpace K) (m : Fin n → mixedSpace K) (fInf : 𝓢(mixedSpace K, ℂ)) :
    ∂^{fun j ↦ a * m j} fInf =
      ∑ ι : Fin n → mixedEmbedding.index K,
        (∏ j : Fin n, (mixedEmbedding.stdBasis K).repr (a * m j) (ι j)) •
          ∂^{fun j ↦ mixedEmbedding.stdBasis K (ι j)} fInf := by
  ext x
  rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv, _root_.sum_apply,
    continuousMultilinearMap_apply_eq_sum_stdBasis (iteratedFDeriv ℝ n fInf x)]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [_root_.smul_apply, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]

private lemma lineDerivOp_archDirectionalDerivCLM (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (v : mixedSpace K) (fInf : 𝓢(mixedSpace K, ℂ)) :
    ∂_{v} (archDirectionalDerivCLM γ fInf) =
      archDirectionalDerivCLM γ (∂_{v} fInf) + ∂_{infinitesimalGenerator γ * v} fInf := by
  let b := mixedEmbedding.stdBasis K
  have hlhs : ∂_{v} (archDirectionalDerivCLM γ fInf) =
      ∑ i : mixedEmbedding.index K,
        ∂_{v} (SchwartzMap.smulLeftCLM ℂ (fun x : mixedSpace K ↦ (b.repr x i : ℂ))
          (∂_{infinitesimalGenerator γ * b i} fInf)) := by
    rw [archDirectionalDerivCLM, sum_apply,
      ← LineDeriv.lineDerivOpCLM_apply (R := ℂ) (E := 𝓢(mixedSpace K, ℂ)) v, map_sum]
    rfl
  ext x
  rw [hlhs, _root_.sum_apply, _root_.add_apply]
  have hterm (i : mixedEmbedding.index K) :
      (∂_{v} (SchwartzMap.smulLeftCLM ℂ (fun y : mixedSpace K ↦ (b.repr y i : ℂ))
        (∂_{infinitesimalGenerator γ * b i} fInf))) x =
        (b.repr v i : ℂ) * (∂_{infinitesimalGenerator γ * b i} fInf) x +
          (b.repr x i : ℂ) * (∂_{v} (∂_{infinitesimalGenerator γ * b i} fInf)) x := by
    set g_i : 𝓢(mixedSpace K, ℂ) := ∂_{infinitesimalGenerator γ * b i} fInf
    have hfun : (SchwartzMap.smulLeftCLM ℂ (fun y : mixedSpace K ↦ (b.repr y i : ℂ)) g_i :
        mixedSpace K → ℂ) = fun y ↦ stdBasisCoordCLM i y * g_i y :=
      funext fun y ↦
        SchwartzMap.smulLeftCLM_apply_apply (stdBasisCoord_hasTemperateGrowth (K := K) i) g_i y
    have h1 : HasFDerivAt (fun y : mixedSpace K ↦ stdBasisCoordCLM i y * g_i y)
        (stdBasisCoordCLM i x • fderiv ℝ g_i x + g_i x • stdBasisCoordCLM i) x :=
      (stdBasisCoordCLM i).hasFDerivAt.mul (g_i.hasFDerivAt x)
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfun, h1.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change (b.repr x i : ℂ) * fderiv ℝ g_i x v + g_i x * (b.repr v i : ℂ) =
      (b.repr v i : ℂ) * g_i x + (b.repr x i : ℂ) * fderiv ℝ g_i x v
    ring
  have hdiff_fderiv : DifferentiableAt ℝ (fderiv ℝ fInf) x :=
    ((fInf.smooth ⊤).fderiv_right (m := 1) (by simp)).differentiable (by simp) x
  have hline2 (u w : mixedSpace K) : (∂_{u} (∂_{w} fInf)) x = fderiv ℝ (fderiv ℝ fInf) x u w := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hf : HasFDerivAt (fun y ↦ fderiv ℝ fInf y w)
        ((ContinuousLinearMap.apply ℝ ℂ w).comp (fderiv ℝ (fderiv ℝ fInf) x)) x :=
      (ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp x hdiff_fderiv.hasFDerivAt
    have hfun : (⇑(∂_{w} fInf : 𝓢(mixedSpace K, ℂ)) : mixedSpace K → ℂ) =
        fun y ↦ fderiv ℝ fInf y w := rfl
    rw [hfun, hf.fderiv]; rfl
  have hsymm (i : mixedEmbedding.index K) :
      (∂_{v} (∂_{infinitesimalGenerator γ * b i} fInf)) x =
        (∂_{infinitesimalGenerator γ * b i} (∂_{v} fInf)) x := by
    rw [hline2, hline2]
    exact ((fInf.smooth ⊤).contDiffAt (x := x)).isSymmSndFDerivAt (by simp) v _
  simp_rw [hterm, Finset.sum_add_distrib, hsymm]
  rw [sum_stdBasisCoord_mul_lineDerivOp γ fInf x v,
    sum_stdBasisCoord_mul_lineDerivOp γ (∂_{v} fInf) x x,
    archDirectionalDerivCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, add_comm]

private lemma iteratedLineDerivOp_archDirectionalDerivCLM (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    {n : ℕ} (m : Fin n → mixedSpace K) (fInf : 𝓢(mixedSpace K, ℂ)) :
    ∂^{m} (archDirectionalDerivCLM γ fInf) =
      archDirectionalDerivCLM γ (∂^{m} fInf) +
        ∑ j : Fin n, ∂^{Function.update m j (infinitesimalGenerator γ * m j)} fInf := by
  induction n with
  | zero => simp [LineDeriv.iteratedLineDerivOp_fin_zero]
  | succ n ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, ih (Fin.tail m), LineDeriv.lineDerivOp_add,
      lineDerivOp_archDirectionalDerivCLM,
      ← LineDeriv.lineDerivOpCLM_apply (R := ℂ) (E := 𝓢(mixedSpace K, ℂ)) (m 0)
        (∑ j : Fin n, _), map_sum, Fin.sum_univ_succ, add_assoc]
    have hfirst : archDirectionalDerivCLM γ (∂_{m 0} (∂^{Fin.tail m} fInf)) =
        archDirectionalDerivCLM γ (∂^{m} fInf) := by rw [LineDeriv.iteratedLineDerivOp_succ_left]
    have hzero : ∂_{infinitesimalGenerator γ * m 0} (∂^{Fin.tail m} fInf) =
        ∂^{Function.update m 0 (infinitesimalGenerator γ * m 0)} fInf := by
      rw [LineDeriv.iteratedLineDerivOp_succ_left, Function.update_self]
      have htail : Fin.tail (Function.update m 0 (infinitesimalGenerator γ * m 0)) = Fin.tail m :=
        funext fun j ↦ by simp [Fin.tail]
      rw [htail]
    have hrest :
        (∑ i : Fin n, (LineDeriv.lineDerivOpCLM ℂ 𝓢(mixedSpace K, ℂ) (m 0))
          (∂^{Function.update (Fin.tail m) i (infinitesimalGenerator γ * Fin.tail m i)} fInf)) =
          ∑ i : Fin n, ∂^{Function.update m i.succ (infinitesimalGenerator γ * m i.succ)} fInf := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LineDeriv.lineDerivOpCLM_apply, LineDeriv.iteratedLineDerivOp_succ_left,
        Function.update_of_ne (Fin.succ_ne_zero i).symm]
      have htail : Fin.tail (Function.update m i.succ (infinitesimalGenerator γ * m i.succ)) =
          Function.update (Fin.tail m) i (infinitesimalGenerator γ * Fin.tail m i) := by
        refine funext fun j ↦ ?_
        by_cases hji : j = i
        · subst hji; simp [Fin.tail]
        · have hne : j.succ ≠ i.succ := fun h ↦ hji (Fin.succ_injective _ h)
          simp [Fin.tail, Function.update_of_ne hji, Function.update_of_ne hne]
      rw [htail]
    rw [hfirst, hzero, hrest]

private lemma tendsto_seminorm_zero_iteratedLineDerivOp_archDiffQuotError
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K) (fInf : 𝓢(mixedSpace K, ℂ))
    (k : ℕ) {n : ℕ} (m : Fin n → mixedSpace K) :
    Tendsto (fun t : ℝ≥0ˣ ↦ SchwartzMap.seminorm ℝ k 0 (∂^{m} (archDiffQuotError γ fInf t)))
      (𝓝 (1 : ℝ≥0ˣ)) (𝓝 0) := by
  let b := mixedEmbedding.stdBasis K
  let c (σ : Fin n → mixedEmbedding.index K) (s : ℝ) : ℝ :=
    ∏ j : Fin n, b.repr (mixedOneParamReal γ s * m j) (σ j)
  let c' (σ : Fin n → mixedEmbedding.index K) : ℝ :=
    ∑ j : Fin n, b.repr (infinitesimalGenerator γ * m j) (σ j) *
      ∏ l ∈ Finset.univ.erase j, b.repr (m l) (σ l)
  have hc_deriv (σ : Fin n → mixedEmbedding.index K) : HasDerivAt (c σ) (c' σ) 1 := by
    have hprod := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin n))) fun j _ ↦
      ((b.coord (σ j)).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt 1
        ((mulRightCLM (m j)).hasFDerivAt.comp_hasDerivAt 1 (hasDerivAt_mixedOneParamReal_one γ))
    have hval : ∑ j : Fin n,
        (∏ l ∈ Finset.univ.erase j, b.repr (mixedOneParamReal γ 1 * m l) (σ l)) •
          b.repr (infinitesimalGenerator γ * m j) (σ j) = c' σ :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [smul_eq_mul, mul_comm, mixedOneParamReal_one]; simp only [one_mul]
    exact hval ▸ hprod
  have hsum_c' :
      (∑ σ : Fin n → mixedEmbedding.index K, c' σ • ∂^{fun j ↦ b (σ j)} fInf) =
        ∑ j : Fin n, ∂^{Function.update m j (infinitesimalGenerator γ * m j)} fInf := by
    ext x
    rw [_root_.sum_apply, _root_.sum_apply]
    simp_rw [_root_.smul_apply, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    have hrhs (j : Fin n) := continuousMultilinearMap_apply_eq_sum_stdBasis
      (iteratedFDeriv ℝ n fInf x) (Function.update m j (infinitesimalGenerator γ * m j))
    simp_rw [hrhs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun l hl ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  have hsum_c1 :
      ∂^{m} fInf = ∑ σ : Fin n → mixedEmbedding.index K, c σ 1 • ∂^{fun j ↦ b (σ j)} fInf := by
    simpa [c, mixedOneParamReal_one, one_mul] using
      iteratedLineDerivOp_mul_eq_sum_stdBasis (1 : mixedSpace K) m fInf
  have hdecomp (t : ℝ≥0ˣ) (ht : t ≠ 1) :
      ∂^{m} (archDiffQuotError γ fInf t) =
        ∑ σ : Fin n → mixedEmbedding.index K,
          (c σ ((t : ℝ≥0) : ℝ) • archDiffQuotError γ (∂^{fun j ↦ b (σ j)} fInf) t +
            (c σ ((t : ℝ≥0) : ℝ) - c σ 1) •
              archDirectionalDerivCLM γ (∂^{fun j ↦ b (σ j)} fInf) +
            (((((t : ℝ≥0) : ℝ) - 1)⁻¹ * (c σ ((t : ℝ≥0) : ℝ) - c σ 1)) - c' σ) •
              ∂^{fun j ↦ b (σ j)} fInf) := by
    set u : ℝ := ((t : ℝ≥0) : ℝ)
    have hdiffC_ne : ((u - 1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ ht (Units.ext (NNReal.eq h)))
    have hcast : (((t : ℝ≥0) : ℝ) - 1 : ℂ) = ((u - 1 : ℝ) : ℂ) := by simp [u]
    have hlhs : ∂^{m} (archDiffQuotError γ fInf t) =
        (((u - 1 : ℝ) : ℂ))⁻¹ • (∂^{m} (archPullbackCLM γ t fInf) - ∂^{m} fInf) -
          ∂^{m} (archDirectionalDerivCLM γ fInf) := by
      have hdef : archDiffQuotError γ fInf t =
          (((u - 1 : ℝ) : ℂ))⁻¹ • (archPullbackCLM γ t fInf + (-fInf)) +
            (-archDirectionalDerivCLM γ fInf) := by
        simp only [archDiffQuotError, ht, ↓reduceIte, hcast, sub_eq_add_neg]
      rw [hdef, LineDeriv.iteratedLineDerivOp_add, LineDeriv.iteratedLineDerivOp_neg,
        LineDeriv.iteratedLineDerivOp_smul, LineDeriv.iteratedLineDerivOp_add,
        LineDeriv.iteratedLineDerivOp_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]
    have hpull_deriv : ∂^{m} (archPullbackCLM γ t fInf) =
        archPullbackCLM γ t (∂^{fun j ↦ mixedOneParam γ t * m j} fInf) :=
      iteratedLineDerivOp_compCLMOfContinuousLinearEquiv m (mixedOneParamCLE γ t) fInf
    rw [hlhs, hpull_deriv, iteratedLineDerivOp_mul_eq_sum_stdBasis,
      iteratedLineDerivOp_archDirectionalDerivCLM, ← hsum_c', hsum_c1, map_sum, map_sum,
      ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    set gσ : 𝓢(mixedSpace K, ℂ) := ∂^{fun j ↦ b (σ j)} fInf
    have hc_eq : (∏ j : Fin n, b.repr (mixedOneParam γ t * m j) (σ j)) = c σ u := by simp [c, u]
    rw [hc_eq, (archPullbackCLM γ t).map_smul_of_tower,
      (archDirectionalDerivCLM γ).map_smul_of_tower]
    ext x
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply,
      archDiffQuotError_apply_of_ne_one γ gσ ht x, archPullbackCLM_apply,
      Complex.real_smul, smul_eq_mul, hcast]
    push_cast; field_simp [hdiffC_ne]; ring
  have hcoe_cont : Continuous (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.comp Units.continuous_val
  have hcoe_tendsto : Tendsto (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) (𝓝 (1 : ℝ≥0ˣ)) (𝓝 1) := by
    simpa using (hcoe_cont.continuousAt (x := (1 : ℝ≥0ˣ))).tendsto
  have hcoe_tendsto_ne : Tendsto (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ))
      (𝓝[≠] (1 : ℝ≥0ˣ)) (𝓝[≠] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcoe_tendsto.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with t ht hEq; exact ht (Units.ext (NNReal.eq hEq))⟩
  let piece (σ : Fin n → mixedEmbedding.index K) (t : ℝ≥0ˣ) : ℝ :=
    |c σ ((t : ℝ≥0) : ℝ)| *
        SchwartzMap.seminorm ℝ k 0 (archDiffQuotError γ (∂^{fun j ↦ b (σ j)} fInf) t) +
      |c σ ((t : ℝ≥0) : ℝ) - c σ 1| *
        SchwartzMap.seminorm ℝ k 0 (archDirectionalDerivCLM γ (∂^{fun j ↦ b (σ j)} fInf)) +
      |((((t : ℝ≥0) : ℝ) - 1)⁻¹ * (c σ ((t : ℝ≥0) : ℝ) - c σ 1)) - c' σ| *
        SchwartzMap.seminorm ℝ k 0 (∂^{fun j ↦ b (σ j)} fInf)
  have hpiece_tendsto (σ : Fin n → mixedEmbedding.index K) :
      Tendsto (piece σ) (𝓝[≠] (1 : ℝ≥0ˣ)) (𝓝 0) := by
    set gσ : 𝓢(mixedSpace K, ℂ) := ∂^{fun j ↦ b (σ j)} fInf
    have hc_tend : Tendsto (fun t : ℝ≥0ˣ ↦ c σ ((t : ℝ≥0) : ℝ))
        (𝓝[≠] (1 : ℝ≥0ˣ)) (𝓝 (c σ 1)) :=
      (hc_deriv σ).continuousAt.tendsto.comp (hcoe_tendsto.mono_left nhdsWithin_le_nhds)
    have herr_tend : Tendsto
        (fun t : ℝ≥0ˣ ↦ SchwartzMap.seminorm ℝ k 0 (archDiffQuotError γ gσ t))
        (𝓝[≠] (1 : ℝ≥0ˣ)) (𝓝 0) :=
      (tendsto_seminorm_zero_archDiffQuotError γ gσ k).mono_left nhdsWithin_le_nhds
    have hslope_tend : Tendsto (fun t : ℝ≥0ˣ ↦
        ((((t : ℝ≥0) : ℝ) - 1)⁻¹ * (c σ ((t : ℝ≥0) : ℝ) - c σ 1)) - c' σ)
        (𝓝[≠] (1 : ℝ≥0ˣ)) (𝓝 0) := by
      have hs : Tendsto (fun t : ℝ≥0ˣ ↦ (((t : ℝ≥0) : ℝ) - 1)⁻¹ * (c σ ((t : ℝ≥0) : ℝ) - c σ 1))
          (𝓝[≠] (1 : ℝ≥0ˣ)) (𝓝 (c' σ)) :=
        ((hasDerivAt_iff_tendsto_slope.mp (hc_deriv σ)).comp hcoe_tendsto_ne).congr fun t ↦ by
          simp [slope, vsub_eq_sub, smul_eq_mul]
      simpa using hs.sub (tendsto_const_nhds (x := c' σ))
    simpa [piece] using ((hc_tend.abs.mul herr_tend).add
      ((hc_tend.sub (tendsto_const_nhds (x := c σ 1))).abs.mul
        (tendsto_const_nhds (x := SchwartzMap.seminorm ℝ k 0 (archDirectionalDerivCLM γ gσ))))).add
      (hslope_tend.abs.mul (tendsto_const_nhds (x := SchwartzMap.seminorm ℝ k 0 gσ)))
  have hpunc : Tendsto
      (fun t : ℝ≥0ˣ ↦ SchwartzMap.seminorm ℝ k 0 (∂^{m} (archDiffQuotError γ fInf t)))
      (𝓝[≠] (1 : ℝ≥0ˣ)) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ apply_nonneg _ _) ?_
      (by simpa using tendsto_finsetSum Finset.univ fun σ _ ↦ hpiece_tendsto σ)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hdecomp t ht]
    refine (schwartzSeminorm_sum_le k 0 _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
    refine (map_add_le_add (SchwartzMap.seminorm ℝ k 0) _ _).trans
      (add_le_add ((map_add_le_add (SchwartzMap.seminorm ℝ k 0) _ _).trans ?_) ?_)
    · rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    · rw [map_smul_eq_mul, Real.norm_eq_abs]
  have hval1 : SchwartzMap.seminorm ℝ k 0 (∂^{m} (archDiffQuotError γ fInf 1)) = 0 := by
    simp [archDiffQuotError_one, LineDeriv.iteratedLineDerivOp_zero]
  rw [← nhdsNE_sup_pure (1 : ℝ≥0ˣ)]
  exact hpunc.sup (hval1 ▸ tendsto_pure_nhds _ (1 : ℝ≥0ˣ))

private lemma continuousAt_archDiffQuotError_one (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (fInf : 𝓢(mixedSpace K, ℂ)) :
    ContinuousAt (fun t : ℝ≥0ˣ ↦ archDiffQuotError γ fInf t) 1 := by
  rw [ContinuousAt, archDiffQuotError_one,
    (schwartz_withSeminorms ℝ (mixedSpace K) ℂ).tendsto_nhds]
  rintro ⟨k, n⟩ ε hε
  simp only [SchwartzMap.schwartzSeminormFamily_apply, sub_zero]
  suffices h : Tendsto (fun t : ℝ≥0ˣ ↦ SchwartzMap.seminorm ℝ k n (archDiffQuotError γ fInf t))
      (𝓝 (1 : ℝ≥0ˣ)) (𝓝 0) from h.eventually (gt_mem_nhds hε)
  exact squeeze_zero (fun _ ↦ apply_nonneg _ _)
    (fun t ↦ schwartzSeminorm_le_sum_iteratedLineDerivOp k n (archDiffQuotError γ fInf t))
    (by simpa using tendsto_finsetSum Finset.univ fun ι _ ↦
      tendsto_seminorm_zero_iteratedLineDerivOp_archDiffQuotError γ fInf k _)

/-- Continuity of the one-parameter pullback orbit `t ↦ archPullbackCLM γ t fInf` into the
Schwartz topology on `𝓢(mixedSpace K, ℂ)`. -/
theorem continuous_archPullbackCLM_apply (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (fInf : 𝓢(mixedSpace K, ℂ)) :
    Continuous (fun t : ℝ≥0ˣ ↦ archPullbackCLM γ t fInf) := by
  have h1 (gInf : 𝓢(mixedSpace K, ℂ)) :
      ContinuousAt (fun t : ℝ≥0ˣ ↦ archPullbackCLM γ t gInf) 1 := by
    have heq : (fun t : ℝ≥0ˣ ↦ archPullbackCLM γ t gInf) =
        fun t : ℝ≥0ˣ ↦ gInf + (((t : ℝ≥0) : ℝ) - 1 : ℂ) •
          (archDiffQuotError γ gInf t + archDirectionalDerivCLM γ gInf) := by
      ext t x
      by_cases ht : t = 1
      · subst ht; simp
      · have hu_ne : ((((t : ℝ≥0) : ℝ) - 1 : ℂ)) ≠ 0 := by
          have hr : ((t : ℝ≥0) : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ ht (Units.ext (NNReal.eq h))
          exact_mod_cast hr
        simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
          archDiffQuotError_apply_of_ne_one γ gInf ht x, archPullbackCLM_apply]
        rw [sub_add_cancel, ← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul, add_sub_cancel]
    rw [heq]
    have hscalar : ContinuousAt (fun t : ℝ≥0ˣ ↦ ((((t : ℝ≥0) : ℝ) - 1 : ℂ))) 1 :=
      ((Complex.continuous_ofReal.comp
        (NNReal.continuous_coe.comp Units.continuous_val)).sub continuous_const).continuousAt
    exact continuousAt_const.add
      (hscalar.smul ((continuousAt_archDiffQuotError_one γ gInf).add continuousAt_const))
  rw [continuous_iff_continuousAt]
  intro t₀
  have heq : (fun t : ℝ≥0ˣ ↦ archPullbackCLM γ t fInf) =
      (fun s : ℝ≥0ˣ ↦ archPullbackCLM γ s (archPullbackCLM γ t₀ fInf)) ∘
        (fun t : ℝ≥0ˣ ↦ t * t₀⁻¹) := by
    ext t x; simp only [Function.comp_apply]; rw [← archPullbackCLM_mul, inv_mul_cancel_right]
  rw [heq]
  have h1' : ContinuousAt (fun s : ℝ≥0ˣ ↦ archPullbackCLM γ s (archPullbackCLM γ t₀ fInf))
      ((fun t : ℝ≥0ˣ ↦ t * t₀⁻¹) t₀) := by
    dsimp only; rw [mul_inv_cancel]; exact h1 (archPullbackCLM γ t₀ fInf)
  exact ContinuousAt.comp
    (g := fun s : ℝ≥0ˣ ↦ archPullbackCLM γ s (archPullbackCLM γ t₀ fInf))
    (f := fun t : ℝ≥0ˣ ↦ t * t₀⁻¹) h1' (continuous_id.mul continuous_const).continuousAt

/-- Continuity of the difference-quotient error family `t ↦ archDiffQuotError γ fInf t` into the
Schwartz topology on `𝓢(mixedSpace K, ℂ)`. -/
theorem continuous_archDiffQuotError (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (fInf : 𝓢(mixedSpace K, ℂ)) :
    Continuous (fun t : ℝ≥0ˣ ↦ archDiffQuotError γ fInf t) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases ht₀ : t₀ = 1
  · subst ht₀; exact continuousAt_archDiffQuotError_one γ fInf
  · have hev : (fun t : ℝ≥0ˣ ↦ archDiffQuotError γ fInf t) =ᶠ[𝓝 t₀]
        fun t : ℝ≥0ˣ ↦ ((((t : ℝ≥0) : ℝ) - 1 : ℂ))⁻¹ • (archPullbackCLM γ t fInf - fInf) -
          archDirectionalDerivCLM γ fInf := by
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds ht₀] with t ht
      have ht' : t ≠ 1 := ht
      simp [archDiffQuotError, ht']
    refine ContinuousAt.congr ?_ hev.symm
    have hscalar : ContinuousAt (fun t : ℝ≥0ˣ ↦ ((((t : ℝ≥0) : ℝ) - 1 : ℂ))⁻¹) t₀ := by
      have hne : ((((t₀ : ℝ≥0) : ℝ) - 1 : ℂ)) ≠ 0 := by
        have hr : ((t₀ : ℝ≥0) : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ ht₀ (Units.ext (NNReal.eq h))
        exact_mod_cast hr
      exact (((Complex.continuous_ofReal.comp
        (NNReal.continuous_coe.comp Units.continuous_val)).sub continuous_const).continuousAt).inv₀
        hne
    exact (hscalar.smul
      (((continuous_archPullbackCLM_apply γ fInf).continuousAt).sub continuousAt_const)).sub
      continuousAt_const

end DiffQuotAndContinuity

end NumberField.AdelicTheta
