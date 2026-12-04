/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.AdelicCharacter
public import PaperLib.NumberTheory.AdelicTheta.OneParamSubgroup
public import PaperLib.NumberTheory.AdelicTheta.SchwartzBruhat
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact

/-!
# Global Adelic Fourier Transform, Poisson Summation, and One-Parameter Derivations

For a number field `K`, this module builds on `AdelicSchwartz K`, `adelicChar K`, and
`OneParamSubgroup K` to establish:

* The Archimedean Fourier transform `archFourierCLM K` on `𝓢(mixedSpace K, ℂ)` and its exact
  inversion `archFourierCLM_archFourierCLM`.
* The global adelic Fourier transform `adelicFourier` on `AdelicSchwartz K`, level duality
  `adelicFourier_hasLevel`, idele scaling `adelicFourier_mulAction`, LF-space boundedness
  `isBounded_adelicFourier_image`, and exact inversion `adelicFourier_adelicFourier`.
* Absolute summability `summable_adelicSchwartz_mul` and the global adelic Poisson summation
  formula `adelic_poisson_summation`.
* The infinitesimal derivation `oneParamDeriv γ` on `AdelicSchwartz K` along a continuous
  one-parameter subgroup `γ : OneParamSubgroup K`, its Fourier value at `0`
  `adelicFourier_oneParamDeriv_zero`, LF-space boundedness `isBounded_oneParamDeriv_image`, and
  commutation with idele scaling `oneParamDeriv_mulAction_comm`.
-/

public section
noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory Measure Module NumberField
  NumberField.InfinitePlace NumberField.mixedEmbedding Set Topology
  TauCeti.GlobalNumberFields TauCeti.NumberField.mixedEmbedding
open scoped ComplexConjugate ENNReal FourierTransform NNReal Pointwise Real RealInnerProductSpace
  SchwartzMap nonZeroDivisors NumberField.AdeleRing NumberField.AdelicTheta.Global

namespace NumberField.AdelicTheta.Global

/-- Classical `Fintype` instance on real infinite places of `K`. -/
noncomputable local instance instFintypeIsRealAF {K : Type*} [Field K] [NumberField K] :
    Fintype {w : InfinitePlace K // w.IsReal} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Classical `Fintype` instance on complex infinite places of `K`. -/
noncomputable local instance instFintypeIsComplexAF {K : Type*} [Field K] [NumberField K] :
    Fintype {w : InfinitePlace K // w.IsComplex} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

section Helpers

variable (K : Type*) [Field K] [NumberField K]

private abbrev idealSet (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Set (FiniteAdeleRing (𝓞 K) K) :=
  (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K))

private abbrev cosetSet (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (c : FiniteAdeleRing (𝓞 K) K) :
    Set (FiniteAdeleRing (𝓞 K) K) :=
  c +ᵥ idealSet K I

variable {K}

private lemma mem_cosetSet_iff (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (c x : FiniteAdeleRing (𝓞 K) K) :
    x ∈ cosetSet K I c ↔ x - c ∈ finiteIdealSubgroup K I :=
  ⟨fun ⟨z, hz, hzx⟩ ↦ by
      rw [← hzx]; simpa only [vadd_eq_add, add_sub_cancel_left] using SetLike.mem_coe.mp hz,
    fun hx ↦ ⟨x - c, SetLike.mem_coe.mpr hx, by simp [vadd_eq_add]⟩⟩

omit [NumberField K] in
private lemma ringEquiv_mixedSpace_homeomorph_symm (u : mixedSpace K) :
    InfiniteAdeleRing.ringEquiv_mixedSpace K
      ((InfiniteAdeleRing.homeomorphMixedSpace K).symm u) = u := by
  rw [InfiniteAdeleRing.homeomorphMixedSpace_symm_apply, RingEquiv.apply_symm_apply]

private lemma integral_adelicHaar_mul (f₁ : InfiniteAdeleRing K → ℂ)
    (f₂ : FiniteAdeleRing (𝓞 K) K → ℂ) :
    ∫ x : AdeleRing (𝓞 K) K, f₁ x.1 * f₂ x.2 ∂(adelicHaar K) =
      (∫ x₁, f₁ x₁ ∂(infAdeleHaar K)) * (∫ x₂, f₂ x₂ ∂(finAdeleHaar K)) :=
  integral_prod_mul (μ := infAdeleHaar K) (ν := finAdeleHaar K) f₁ f₂

private lemma traceDualIdeal_anti {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hIJ : (I : FractionalIdeal (𝓞 K)⁰ K) ≤ J) :
    (traceDualIdeal K J : FractionalIdeal (𝓞 K)⁰ K) ≤ traceDualIdeal K I := fun x hx ↦ by
  rw [coe_traceDualIdeal, FractionalIdeal.mem_dual I.ne_zero]
  rw [coe_traceDualIdeal, FractionalIdeal.mem_dual J.ne_zero] at hx
  exact fun a ha ↦ hx a (hIJ ha)

private lemma seminorm_real_eq_complex (k n : ℕ) (g : 𝓢(mixedSpace K, ℂ)) :
    SchwartzMap.seminorm ℝ k n g = SchwartzMap.seminorm ℂ k n g := by
  rw [SchwartzMap.seminorm_apply, SchwartzMap.seminorm_apply]

private lemma seminorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → 𝓢(mixedSpace K, ℂ)) (k n : ℕ) :
    SchwartzMap.seminorm ℝ k n (∑ i ∈ s, f i) ≤
      ∑ i ∈ s, SchwartzMap.seminorm ℝ k n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add (SchwartzMap.seminorm ℝ k n) _ _).trans (by gcongr)

private lemma exists_seminorm_bound_of_clm
    (L : 𝓢(mixedSpace K, ℂ) →L[ℂ] 𝓢(mixedSpace K, ℂ)) (k n : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ g : 𝓢(mixedSpace K, ℂ),
      SchwartzMap.seminorm ℝ k n (L g) ≤ C * ∑ p ∈ s, SchwartzMap.seminorm ℝ p.1 p.2 g := by
  classical
  let q : Seminorm ℂ 𝓢(mixedSpace K, ℂ) := (SchwartzMap.seminorm ℂ k n).comp L.toLinearMap
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_sum_of_continuous
    (schwartz_withSeminorms ℂ (mixedSpace K) ℂ) q
    (((schwartz_withSeminorms ℂ (mixedSpace K) ℂ).continuous_seminorm (k, n)).comp L.continuous)
  have hsum (t : Finset (ℕ × ℕ)) (g : 𝓢(mixedSpace K, ℂ)) :
      (∑ p ∈ t, schwartzSeminormFamily ℂ (mixedSpace K) ℂ p) g =
        ∑ p ∈ t, SchwartzMap.seminorm ℝ p.1 p.2 g := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih, seminorm_real_eq_complex]
      rfl
  exact ⟨s, (C : ℝ), C.coe_nonneg, fun g ↦ by rw [seminorm_real_eq_complex, ← hsum s g]; exact hC g⟩

end Helpers

/-! ### 1. Global Adelic Fourier Transform and Fourier Inversion -/

section Fourier

variable (K : Type*) [Field K] [NumberField K]

/-- The Archimedean Fourier transform on `𝓢(mixedSpace K, ℂ)` matching `infAdeleChar K` and
`infAdeleHaar K`: `g ↦ (v ↦ 2 ^ r₂ * mixedFourier K g (traceToEuclidean K v))`. -/
def archFourierCLM : 𝓢(mixedSpace K, ℂ) →L[ℂ] 𝓢(mixedSpace K, ℂ) :=
  (2 ^ nrComplexPlaces K : ℂ) •
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        ((traceToEuclidean K).trans (euclidean.toMixed K).symm)).comp
      ((SchwartzMap.fourierTransformCLM ℂ).comp
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (euclidean.toMixed K))))

/-- Pointwise formula for `archFourierCLM K g` via `mixedFourier` and `traceToEuclidean`. -/
theorem archFourierCLM_apply (g : 𝓢(mixedSpace K, ℂ)) (v : mixedSpace K) :
    archFourierCLM K g v =
      (2 ^ nrComplexPlaces K : ℂ) * mixedFourier K g (traceToEuclidean K v) := by
  change (2 ^ nrComplexPlaces K : ℂ) *
      𝓕 (fun x ↦ g (euclidean.toMixed K x))
        ((euclidean.toMixed K).symm (traceToEuclidean K v)) = _
  congr 1
  have h := mixedFourier_toMixed K g ((euclidean.toMixed K).symm (traceToEuclidean K v))
  rw [ContinuousLinearEquiv.apply_symm_apply] at h; exact h.symm

/-- Value of `archFourierCLM K g` at `0` as `2 ^ r₂` times the Lebesgue integral on
`mixedSpace K`. -/
theorem archFourierCLM_apply_zero (g : 𝓢(mixedSpace K, ℂ)) :
    archFourierCLM K g 0 = (2 ^ nrComplexPlaces K : ℂ) * ∫ u : mixedSpace K, g u := by
  rw [archFourierCLM_apply, map_zero, mixedFourier_apply]; simp [mixedInner_def]

private lemma mixedInner_traceToEuclidean_comm (u v : mixedSpace K) :
    mixedInner K (traceToEuclidean K u) v = mixedInner K u (traceToEuclidean K v) := by
  rw [mixedInner_def, mixedInner_def]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by simp
  · refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [traceToEuclidean_apply_isComplex, map_mul, Complex.conj_ofNat, Complex.conj_conj,
      Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.conj_re,
      Complex.conj_im]
    ring

/-- **Archimedean Fourier Inversion**: applying `archFourierCLM K` twice reflects `g`. -/
theorem archFourierCLM_archFourierCLM (g : 𝓢(mixedSpace K, ℂ)) (v : mixedSpace K) :
    archFourierCLM K (archFourierCLM K g) v = g (-v) := by
  let e := euclidean.toMixed K; let T := traceToEuclidean K
  let A : euclidean.mixedSpace K ≃L[ℝ] euclidean.mixedSpace K := (e.trans T).trans e.symm
  let gtilde : 𝓢(euclidean.mixedSpace K, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e g
  have hA_symm_selfAdj : (A.symm : euclidean.mixedSpace K →L[ℝ] euclidean.mixedSpace K) =
      ContinuousLinearMap.adjoint
        (A.symm : euclidean.mixedSpace K →L[ℝ] euclidean.mixedSpace K) := by
    rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
    have hA_adj (a b : euclidean.mixedSpace K) : ⟪A a, b⟫ = ⟪a, A b⟫ := by
      rw [← mixedInner_toMixed, ← mixedInner_toMixed]
      simp only [A, ContinuousLinearEquiv.trans_apply]
      exact mixedInner_traceToEuclidean_comm K (e a) (e b)
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using
      (hA_adj (A.symm x) (A.symm y)).symm
  have hdetA : |LinearMap.det (A.toLinearEquiv.toLinearMap)| = 4 ^ nrComplexPlaces K := by
    rw [show LinearMap.det (A.toLinearEquiv.toLinearMap) =
        LinearMap.det (T : mixedSpace K →ₗ[ℝ] mixedSpace K) by
      simpa [A, LinearEquiv.conj_apply] using LinearMap.det_conj
        (T : mixedSpace K →ₗ[ℝ] mixedSpace K) e.symm.toLinearEquiv]
    exact abs_det_traceToEuclidean K
  obtain ⟨y, rfl⟩ := e.surjective v
  have h1 : (fun x : euclidean.mixedSpace K ↦ archFourierCLM K g (e x)) =
      fun x ↦ (2 ^ nrComplexPlaces K : ℂ) • (𝓕 (gtilde : euclidean.mixedSpace K → ℂ) (A x)) :=
    funext fun x ↦ by
      rw [archFourierCLM_apply, smul_eq_mul]; congr 1
      rw [show T (e x) = e (A x) by simp [A], mixedFourier_toMixed]; rfl
  rw [archFourierCLM_apply, show T (e y) = e (A y) by simp [A], mixedFourier_toMixed, h1]
  have hsmul : 𝓕 (fun x ↦ (2 ^ nrComplexPlaces K : ℂ) •
        𝓕 (gtilde : euclidean.mixedSpace K → ℂ) (A x)) (A y) =
      (2 ^ nrComplexPlaces K : ℂ) *
        𝓕 ((𝓕 (gtilde : euclidean.mixedSpace K → ℂ)) ∘ A) (A y) := by
    rw [Real.fourier_eq, Real.fourier_eq]
    simp_rw [smul_comm _ (2 ^ nrComplexPlaces K : ℂ), integral_smul, smul_eq_mul,
      Function.comp_apply]
  rw [hsmul, A.fourier_comp, hdetA, ← hA_symm_selfAdj]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  have hinv : 𝓕 (𝓕 (gtilde : euclidean.mixedSpace K → ℂ)) y = gtilde (-y) := by
    have h := congrFun (gtilde.continuous.fourierInv_fourier_eq gtilde.integrable
      (𝓕 gtilde).integrable) (-y)
    rwa [Real.fourierInv_eq_fourier_neg, neg_neg] at h
  rw [hinv, Complex.real_smul]
  have hconst : (2 ^ nrComplexPlaces K : ℂ) *
      ((2 ^ nrComplexPlaces K : ℂ) * (((4 ^ nrComplexPlaces K : ℝ)⁻¹ : ℝ) : ℂ)) = 1 := by
    have hne : (2 ^ nrComplexPlaces K : ℂ) ≠ 0 := pow_ne_zero _ two_ne_zero
    push_cast; rw [show (4 : ℂ) = 2 * 2 by norm_num, mul_pow]; field_simp [hne]
  calc _ = ((2 ^ nrComplexPlaces K : ℂ) *
          ((2 ^ nrComplexPlaces K : ℂ) * (((4 ^ nrComplexPlaces K : ℝ)⁻¹ : ℝ) : ℂ))) *
          gtilde (-y) := by ring
    _ = g (-e y) := by rw [hconst, one_mul]; simp [gtilde, map_neg]

variable {K}

/-- The raw global adelic Fourier transform integral
`y ↦ ∫ x, adelicChar K (-(x * y)) * f x ∂(adelicHaar K)`. -/
def adelicFourierFun (f : AdeleRing (𝓞 K) K → ℂ) (y : AdeleRing (𝓞 K) K) : ℂ :=
  ∫ x : AdeleRing (𝓞 K) K, adelicChar K (-(x * y)) * f x ∂(adelicHaar K)

private lemma integral_infAdeleChar_mul (g : 𝓢(mixedSpace K, ℂ)) (y_inf : InfiniteAdeleRing K) :
    ∫ x_inf : InfiniteAdeleRing K,
        infAdeleChar K (-(x_inf * y_inf)) *
          g (InfiniteAdeleRing.ringEquiv_mixedSpace K x_inf) ∂(infAdeleHaar K) =
      archFourierCLM K g (InfiniteAdeleRing.ringEquiv_mixedSpace K y_inf) := by
  rw [integral_infAdeleHaar, archFourierCLM_apply, mixedFourier_apply, Complex.real_smul]
  push_cast; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_); dsimp only
  have h1 := ringEquiv_mixedSpace_homeomorph_symm u
  have h2 : infAdeleChar K (-((InfiniteAdeleRing.homeomorphMixedSpace K).symm u * y_inf)) =
      (Real.fourierChar (-mixedInner K u
        (traceToEuclidean K (InfiniteAdeleRing.ringEquiv_mixedSpace K y_inf))) : ℂ) := by
    rw [infAdeleChar_neg, infAdeleChar_mul, h1, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj,
      ← Complex.inv_eq_conj (Circle.norm_coe _)]
  rw [h1, h2, Circle.smul_def, smul_eq_mul]

private lemma integral_finAdeleChar_vadd (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (c y_f : FiniteAdeleRing (𝓞 K) K) :
    ∫ x_f : FiniteAdeleRing (𝓞 K) K, finAdeleChar K (-(x_f * y_f)) *
          (cosetSet K I c).indicator (1 : FiniteAdeleRing (𝓞 K) K → ℂ) x_f ∂(finAdeleHaar K) =
      finAdeleChar K (-(c * y_f)) * ((finAdeleHaar K (idealSet K I)).toReal : ℂ) *
        (idealSet K (traceDualIdeal K I)).indicator
          (1 : FiniteAdeleRing (𝓞 K) K → ℂ) y_f := by
  rw [← integral_add_right_eq_self _ c]
  have hrew (u : FiniteAdeleRing (𝓞 K) K) :
      finAdeleChar K (-((u + c) * y_f)) *
          (cosetSet K I c).indicator (1 : FiniteAdeleRing (𝓞 K) K → ℂ) (u + c) =
        finAdeleChar K (-(c * y_f)) *
          (idealSet K I).indicator (fun z ↦ finAdeleChar K (-(z * y_f))) u := by
    have hchar : finAdeleChar K (-((u + c) * y_f)) =
        finAdeleChar K (-(c * y_f)) * finAdeleChar K (-(u * y_f)) := by
      rw [← finAdeleChar_add]; congr 1; ring
    have hmem : u + c ∈ cosetSet K I c ↔ u ∈ finiteIdealSubgroup K I := by
      rw [mem_cosetSet_iff, add_sub_cancel_right]
    by_cases hu : u ∈ finiteIdealSubgroup K I
    · rw [Set.indicator_of_mem (hmem.mpr hu), Set.indicator_of_mem (SetLike.mem_coe.mpr hu),
        Pi.one_apply, mul_one, hchar]
    · rw [Set.indicator_of_notMem (mt hmem.mp hu),
        Set.indicator_of_notMem (show u ∉ idealSet K I from hu), mul_zero, mul_zero]
  simp_rw [hrew]
  rw [integral_const_mul, integral_indicator (measurableSet_finiteIdealSubgroup K I),
    integral_finAdeleChar_finiteIdealSubgroup K I y_f]
  by_cases hy : y_f ∈ finiteIdealSubgroup K (traceDualIdeal K I)
  · simp only [hy, ↓reduceIte, Set.indicator_of_mem (SetLike.mem_coe.mpr hy), Pi.one_apply, mul_one]
  · simp only [hy, ↓reduceIte,
      Set.indicator_of_notMem (show y_f ∉ idealSet K (traceDualIdeal K I) from hy), mul_zero]

/-- Explicit evaluation of `adelicFourierFun` on a pure tensor. -/
theorem adelicFourierFun_pureTensor (g : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (c : FiniteAdeleRing (𝓞 K) K) (y : AdeleRing (𝓞 K) K) :
    adelicFourierFun (AdelicSchwartz.pureTensor g I c) y =
      archFourierCLM K g (InfiniteAdeleRing.ringEquiv_mixedSpace K y.1) *
        (finAdeleChar K (-(c * y.2)) *
          ((finAdeleHaar K (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K))).toReal : ℂ) *
          (finiteIdealSubgroup K (traceDualIdeal K I) : Set (FiniteAdeleRing (𝓞 K) K)).indicator
            (1 : FiniteAdeleRing (𝓞 K) K → ℂ) y.2) := by
  have hfun (x : AdeleRing (𝓞 K) K) :
      adelicChar K (-(x * y)) * AdelicSchwartz.pureTensor g I c x =
        (infAdeleChar K (-(x.1 * y.1)) * g (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1)) *
        (finAdeleChar K (-(x.2 * y.2)) *
          (cosetSet K I c).indicator (1 : FiniteAdeleRing (𝓞 K) K → ℂ) x.2) := by
    rw [AdelicSchwartz.pureTensor_apply]
    change (infAdeleChar K (-(x.1 * y.1)) * finAdeleChar K (-(x.2 * y.2))) * _ = _; ring
  simp only [adelicFourierFun, hfun]
  rw [integral_adelicHaar_mul
      (fun x₁ ↦ infAdeleChar K (-(x₁ * y.1)) * g (InfiniteAdeleRing.ringEquiv_mixedSpace K x₁))
      (fun x₂ ↦ finAdeleChar K (-(x₂ * y.2)) *
        (cosetSet K I c).indicator (1 : FiniteAdeleRing (𝓞 K) K → ℂ) x₂),
    integral_infAdeleChar_mul, integral_finAdeleChar_vadd]

private lemma integrable_adelicChar_mul (f : AdelicSchwartz K) (y : AdeleRing (𝓞 K) K) :
    Integrable (fun x : AdeleRing (𝓞 K) K ↦ adelicChar K (-(x * y)) * f x)
      (adelicHaar K) :=
  f.integrable.norm.mono'
    ((((continuous_adelicChar K).comp (continuous_neg.comp (continuous_mul_const y))).mul
      f.continuous).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by rw [norm_mul, norm_adelicChar, one_mul])

private lemma adelicFourierFun_sum {ι : Type*} (s : Finset ι) (f : ι → AdelicSchwartz K)
    (y : AdeleRing (𝓞 K) K) :
    adelicFourierFun (⇑(∑ i ∈ s, f i)) y = ∑ i ∈ s, adelicFourierFun (f i) y := by
  have hfun : (fun x : AdeleRing (𝓞 K) K ↦ adelicChar K (-(x * y)) * (∑ i ∈ s, f i) x) =
      fun x ↦ ∑ i ∈ s, (adelicChar K (-(x * y)) * f i x) :=
    funext fun x ↦ by rw [AdelicSchwartz.sum_apply, Finset.mul_sum]
  rw [adelicFourierFun, hfun, integral_finsetSum s fun i _ ↦ integrable_adelicChar_mul (f i) y]; rfl

private lemma adelicFourierFun_level_props (f : AdelicSchwartz K)
    {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ} (h : f.HasLevel I J) :
    (traceDualIdeal K J : FractionalIdeal (𝓞 K)⁰ K) ≤ traceDualIdeal K I ∧
    (∀ y : AdeleRing (𝓞 K) K, y.2 ∉ finiteIdealSubgroup K (traceDualIdeal K I) →
      adelicFourierFun f y = 0) ∧
    (∀ y : AdeleRing (𝓞 K) K, ∀ v ∈ finiteIdealSubgroup K (traceDualIdeal K J),
      adelicFourierFun f (y.1, y.2 + v) = adelicFourierFun f y) := by
  obtain ⟨R, hRJ, -, -, hf⟩ := f.exists_finite_coset_decomp h
  refine ⟨traceDualIdeal_anti h.1, fun y hy ↦ ?_, fun y v hv ↦ ?_⟩
  · rw [hf, adelicFourierFun_sum]
    exact Finset.sum_eq_zero fun q _ ↦ by
      rw [adelicFourierFun_pureTensor, Set.indicator_of_notMem hy, mul_zero, mul_zero]
  · rw [hf, adelicFourierFun_sum, adelicFourierFun_sum]
    refine Finset.sum_congr rfl fun q hqR ↦ ?_
    rw [adelicFourierFun_pureTensor, adelicFourierFun_pureTensor]
    have hvI := finiteIdealSubgroup_mono K (traceDualIdeal_anti h.1) hv
    have hiff : y.2 + v ∈ finiteIdealSubgroup K (traceDualIdeal K I) ↔
        y.2 ∈ finiteIdealSubgroup K (traceDualIdeal K I) :=
      ⟨fun hyv ↦ by simpa using (finiteIdealSubgroup K (traceDualIdeal K I)).sub_mem hyv hvI,
        fun hy ↦ (finiteIdealSubgroup K (traceDualIdeal K I)).add_mem hy hvI⟩
    have hqv : -(algebraMap K (FiniteAdeleRing (𝓞 K) K) q * v) ∈
        finiteIdealSubgroup K (differentInv K) := by
      refine (finiteIdealSubgroup K (differentInv K)).neg_mem ?_
      have hmul := mul_mem_finiteIdealSubgroup
        ((algebraMap_mem_finiteIdealSubgroup_iff K q J).mpr (hRJ q hqR)) hv
      rwa [show J * traceDualIdeal K J = differentInv K by
        rw [traceDualIdeal_eq_differentInv_mul_inv, mul_comm (differentInv K),
          mul_inv_cancel_left]] at hmul
    have hchar : finAdeleChar K (-(algebraMap K (FiniteAdeleRing (𝓞 K) K) q * (y.2 + v))) =
        finAdeleChar K (-(algebraMap K (FiniteAdeleRing (𝓞 K) K) q * y.2)) := by
      rw [show -(algebraMap K (FiniteAdeleRing (𝓞 K) K) q * (y.2 + v)) =
          -(algebraMap K (FiniteAdeleRing (𝓞 K) K) q * y.2) +
            -(algebraMap K (FiniteAdeleRing (𝓞 K) K) q * v) by ring,
        finAdeleChar_add, finAdeleChar_eq_one_of_mem K hqv, mul_one]
    dsimp only; rw [hchar]
    by_cases hy : y.2 ∈ finiteIdealSubgroup K (traceDualIdeal K I)
    · rw [Set.indicator_of_mem (SetLike.mem_coe.mpr (hiff.mpr hy)),
        Set.indicator_of_mem (SetLike.mem_coe.mpr hy), Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem (show y.2 + v ∉ idealSet K (traceDualIdeal K I) from
          mt hiff.mp hy),
        Set.indicator_of_notMem (show y.2 ∉ idealSet K (traceDualIdeal K I) from hy)]

/-- **The global adelic Fourier transform** on `AdelicSchwartz K`, mapping `f` to
`y ↦ ∫ x, adelicChar K (-(x * y)) * f x ∂(adelicHaar K)`. -/
def adelicFourier (f : AdelicSchwartz K) : AdelicSchwartz K where
  toFun := adelicFourierFun f
  exists_level := by
    obtain ⟨I, J, h⟩ := f.exists_hasLevel
    exact ⟨traceDualIdeal K J, traceDualIdeal K I, adelicFourierFun_level_props f h⟩
  exists_archSlice a := by
    obtain ⟨I, J, h⟩ := f.exists_hasLevel
    obtain ⟨R, -, -, -, hf⟩ := f.exists_finite_coset_decomp h
    refine ⟨∑ q ∈ R,
      (finAdeleChar K (-(algebraMap K (FiniteAdeleRing (𝓞 K) K) q * a)) *
        ((finAdeleHaar K (idealSet K I)).toReal : ℂ) *
        (idealSet K (traceDualIdeal K I)).indicator (1 : FiniteAdeleRing (𝓞 K) K → ℂ) a) •
        archFourierCLM K (f.archSlice (algebraMap K (FiniteAdeleRing (𝓞 K) K) q)), fun x_inf ↦ ?_⟩
    conv_lhs => rw [hf]
    rw [adelicFourierFun_sum]; simp only [sum_apply, _root_.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [adelicFourierFun_pureTensor, mul_comm]

/-- Integral formula for the global adelic Fourier transform `adelicFourier f`. -/
theorem adelicFourier_apply (f : AdelicSchwartz K) (y : AdeleRing (𝓞 K) K) :
    adelicFourier f y =
      ∫ x : AdeleRing (𝓞 K) K, adelicChar K (-(x * y)) * f x ∂(adelicHaar K) := by
  rw [adelicFourier]; rfl

/-- Evaluation of `adelicFourier f` at `0` as the global Haar integral of `f`. -/
theorem adelicFourier_apply_zero (f : AdelicSchwartz K) :
    adelicFourier f 0 = ∫ x : AdeleRing (𝓞 K) K, f x ∂(adelicHaar K) := by
  simp [adelicFourier_apply, adelicChar_zero]

/-- `adelicFourier` maps `0` to `0`. -/
@[simp]
theorem adelicFourier_zero : adelicFourier (0 : AdelicSchwartz K) = 0 := by
  ext y; simp [adelicFourier_apply]

/-- `adelicFourier` preserves addition. -/
@[simp]
theorem adelicFourier_add (f g : AdelicSchwartz K) :
    adelicFourier (f + g) = adelicFourier f + adelicFourier g := by
  ext y; simp only [adelicFourier_apply, AdelicSchwartz.add_apply, mul_add]
  exact integral_add (integrable_adelicChar_mul f y) (integrable_adelicChar_mul g y)

/-- `adelicFourier` commutes with complex scalar multiplication. -/
@[simp]
theorem adelicFourier_smul (c : ℂ) (f : AdelicSchwartz K) :
    adelicFourier (c • f) = c • adelicFourier f := by
  ext y; simp only [adelicFourier_apply, AdelicSchwartz.smul_apply]
  rw [show (fun x : AdeleRing (𝓞 K) K ↦ adelicChar K (-(x * y)) * (c * f x)) =
    fun x ↦ c * (adelicChar K (-(x * y)) * f x) from funext fun _ ↦ by ring, integral_const_mul]

variable (K) in
/-- The global adelic Fourier transform as a `ℂ`-linear map on `AdelicSchwartz K`. -/
def adelicFourierLM : AdelicSchwartz K →ₗ[ℂ] AdelicSchwartz K where
  toFun := adelicFourier; map_add' := adelicFourier_add; map_smul' := adelicFourier_smul

/-- `adelicFourier` commutes with finite sums. -/
@[simp]
theorem adelicFourier_sum {ι : Type*} (s : Finset ι) (f : ι → AdelicSchwartz K) :
    adelicFourier (∑ i ∈ s, f i) = ∑ i ∈ s, adelicFourier (f i) :=
  map_sum (adelicFourierLM K) f s

/-- Explicit formula for `adelicFourier` on a pure tensor. -/
theorem adelicFourier_pureTensor (g : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (c : FiniteAdeleRing (𝓞 K) K) (y : AdeleRing (𝓞 K) K) :
    adelicFourier (AdelicSchwartz.pureTensor g I c) y =
      archFourierCLM K g (InfiniteAdeleRing.ringEquiv_mixedSpace K y.1) *
        (finAdeleChar K (-(c * y.2)) *
          ((finAdeleHaar K (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K))).toReal : ℂ) *
          (finiteIdealSubgroup K (traceDualIdeal K I) : Set (FiniteAdeleRing (𝓞 K) K)).indicator
            (1 : FiniteAdeleRing (𝓞 K) K → ℂ) y.2) :=
  adelicFourierFun_pureTensor g I c y

/-- Level duality under `adelicFourier`: if `f` has level `(I, J)`, then `adelicFourier f` has
level `(traceDualIdeal K J, traceDualIdeal K I)`. -/
theorem adelicFourier_hasLevel {f : AdelicSchwartz K}
    {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ} (h : f.HasLevel I J) :
    (adelicFourier f).HasLevel (traceDualIdeal K J) (traceDualIdeal K I) :=
  adelicFourierFun_level_props f h

/-- Idele scaling law for the global adelic Fourier transform. -/
theorem adelicFourier_mulAction (g : IdeleGroup (𝓞 K) K) (f : AdelicSchwartz K)
    (y : AdeleRing (𝓞 K) K) :
    adelicFourier (f.mulAction g) y =
      (((ideleNorm g : ℝ≥0) : ℝ)⁻¹ : ℂ) *
        adelicFourier f (y * ((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)) := by
  rw [adelicFourier_apply, adelicFourier_apply]
  let φ : AdeleRing (𝓞 K) K → ℂ := fun z ↦
    adelicChar K (-(z * (y * ((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)))) * f z
  have hfun : (fun x : AdeleRing (𝓞 K) K ↦ adelicChar K (-(x * y)) * f.mulAction g x) =
      fun x ↦ φ (x * (g : AdeleRing (𝓞 K) K)) := funext fun x ↦ by
    rw [AdelicSchwartz.mulAction_apply]; dsimp only [φ]; congr 2
    calc -(x * y) = -(x * y * 1) := by rw [mul_one]
      _ = -(x * y * ((g : AdeleRing (𝓞 K) K) *
            ((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K))) := by rw [Units.mul_inv]
      _ = -(x * (g : AdeleRing (𝓞 K) K) *
            (y * ((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K))) := by ring
  rw [hfun, integral_comp_mul_right_adelicHaar K φ g, Complex.real_smul, Complex.ofReal_inv]

/-- **Exact Global Fourier Inversion**: `adelicFourier (adelicFourier f) x = f (-x)`. -/
theorem adelicFourier_adelicFourier (f : AdelicSchwartz K) (x : AdeleRing (𝓞 K) K) :
    adelicFourier (adelicFourier f) x = f (-x) := by
  obtain ⟨I, J, h⟩ := f.exists_hasLevel; obtain ⟨R, -, -, -, hf⟩ := f.exists_finite_coset_decomp h
  rw [hf, adelicFourier_sum, adelicFourier_sum, AdelicSchwartz.sum_apply, AdelicSchwartz.sum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  set g := f.archSlice (algebraMap K (FiniteAdeleRing (𝓞 K) K) q)
  set c := algebraMap K (FiniteAdeleRing (𝓞 K) K) q
  rw [adelicFourier_apply]
  have hfun (y : AdeleRing (𝓞 K) K) :
      adelicChar K (-(y * x)) * adelicFourier (AdelicSchwartz.pureTensor g I c) y =
        (infAdeleChar K (-(y.1 * x.1)) *
          archFourierCLM K g (InfiniteAdeleRing.ringEquiv_mixedSpace K y.1)) *
        (((finAdeleHaar K (idealSet K I)).toReal : ℂ) *
          (finAdeleChar K (-(y.2 * (x.2 + c))) *
            (cosetSet K (traceDualIdeal K I) 0).indicator
              (1 : FiniteAdeleRing (𝓞 K) K → ℂ) y.2)) := by
    rw [adelicFourier_pureTensor]
    have h0 : cosetSet K (traceDualIdeal K I) 0 = idealSet K (traceDualIdeal K I) := zero_vadd _ _
    have hchar : finAdeleChar K (-(y.2 * x.2)) * finAdeleChar K (-(c * y.2)) =
        finAdeleChar K (-(y.2 * (x.2 + c))) := by rw [← finAdeleChar_add]; congr 1; ring
    rw [h0, ← hchar]
    change (infAdeleChar K (-(y.1 * x.1)) * finAdeleChar K (-(y.2 * x.2))) * _ = _; ring
  simp_rw [hfun]
  rw [integral_adelicHaar_mul
      (fun y₁ ↦ infAdeleChar K (-(y₁ * x.1)) *
        archFourierCLM K g (InfiniteAdeleRing.ringEquiv_mixedSpace K y₁))
      (fun y₂ ↦ ((finAdeleHaar K (idealSet K I)).toReal : ℂ) *
        (finAdeleChar K (-(y₂ * (x.2 + c))) *
          (cosetSet K (traceDualIdeal K I) 0).indicator (1 : FiniteAdeleRing (𝓞 K) K → ℂ) y₂)),
    integral_infAdeleChar_mul, archFourierCLM_archFourierCLM, integral_const_mul,
    integral_finAdeleChar_vadd, zero_mul, neg_zero, finAdeleChar_zero, one_mul,
    traceDualIdeal_traceDualIdeal K I, ← mul_assoc, ← mul_assoc]
  have hprod1 : ((finAdeleHaar K (idealSet K I)).toReal : ℂ) *
      ((finAdeleHaar K (idealSet K (traceDualIdeal K I))).toReal : ℂ) = 1 := by
    exact_mod_cast finAdeleHaar_mul_traceDualIdeal K I
  have hmem_iff : x.2 + c ∈ finiteIdealSubgroup K I ↔ -x.2 ∈ cosetSet K I c := by
    rw [mem_cosetSet_iff]
    exact ⟨fun hx ↦ by
        rw [show -x.2 - c = -(x.2 + c) by abel]; exact (finiteIdealSubgroup K I).neg_mem hx,
      fun hx ↦ by
        rw [show x.2 + c = -(-x.2 - c) by abel]; exact (finiteIdealSubgroup K I).neg_mem hx⟩
  have hind : (idealSet K I).indicator (1 : FiniteAdeleRing (𝓞 K) K → ℂ) (x.2 + c) =
      (cosetSet K I c).indicator (1 : FiniteAdeleRing (𝓞 K) K → ℂ) (-x.2) := by
    by_cases hx : x.2 + c ∈ finiteIdealSubgroup K I
    · rw [Set.indicator_of_mem (SetLike.mem_coe.mpr hx), Set.indicator_of_mem (hmem_iff.mp hx),
        Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem (show x.2 + c ∉ idealSet K I from hx),
        Set.indicator_of_notMem (mt hmem_iff.mpr hx)]
  rw [mul_assoc (g _), hprod1, mul_one, hind, AdelicSchwartz.pureTensor_apply]
  change g (-InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) * _ =
    g (InfiniteAdeleRing.ringEquiv_mixedSpace K (-x.1)) * _
  rw [map_neg (InfiniteAdeleRing.ringEquiv_mixedSpace K)]; rfl

/-- The global adelic Fourier transform maps bounded sets to bounded sets. -/
theorem isBounded_adelicFourier_image {B : Set (AdelicSchwartz K)}
    (hB : AdelicSchwartz.IsBounded B) :
    AdelicSchwartz.IsBounded (adelicFourier '' B) := by
  by_cases hBe : B = ∅; · simpa [hBe] using AdelicSchwartz.isBounded_empty (K := K)
  obtain ⟨f₀, hf₀⟩ := Set.nonempty_iff_ne_empty.mpr hBe
  obtain ⟨I, J, hlev, hsem⟩ := hB
  obtain ⟨R, -, hdisj, hunion⟩ := exists_finset_coset_reps (hlev f₀ hf₀).1
  refine ⟨traceDualIdeal K J, traceDualIdeal K I, fun _ ⟨f, hf, hfeq⟩ ↦
      hfeq ▸ adelicFourier_hasLevel (hlev f hf), fun k n ↦ ?_⟩
  obtain ⟨s, C_clm, hC_clm, hbound_clm⟩ := exists_seminorm_bound_of_clm (archFourierCLM K) k n
  choose M hM using fun p : ℕ × ℕ ↦ hsem p.1 p.2
  let μI : ℝ := (finAdeleHaar K (idealSet K I)).toReal
  refine ⟨(R.card : ℝ) * (μI * (C_clm * ∑ p ∈ s, M p)), fun _ ⟨f, hf, hfeq⟩ a ↦ ?_⟩
  rw [← hfeq]
  have hdecomp := AdelicSchwartz.eq_sum_pureTensor_of_coset_reps f (hlev f hf) hdisj hunion
  have hslice : (adelicFourier f).archSlice a =
      ∑ q ∈ R, (finAdeleChar K (-(algebraMap K (FiniteAdeleRing (𝓞 K) K) q * a)) * (μI : ℂ) *
        (idealSet K (traceDualIdeal K I)).indicator (1 : FiniteAdeleRing (𝓞 K) K → ℂ) a) •
        archFourierCLM K (f.archSlice (algebraMap K (FiniteAdeleRing (𝓞 K) K) q)) := by
    ext u; rw [AdelicSchwartz.archSlice_apply_mixed]
    conv_lhs => rw [hdecomp]
    rw [adelicFourier_sum, AdelicSchwartz.sum_apply, sum_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [adelicFourier_pureTensor, RingEquiv.apply_symm_apply, _root_.smul_apply, smul_eq_mul,
      mul_comm]
  rw [hslice]
  refine (seminorm_sum_le R _ k n).trans ?_
  calc _ ≤ ∑ _q ∈ R, (μI * (C_clm * ∑ p ∈ s, M p)) := Finset.sum_le_sum fun q _ ↦ by
        rw [seminorm_real_eq_complex, map_smul_eq_mul, ← seminorm_real_eq_complex]
        have hcoef : ‖finAdeleChar K (-(algebraMap K _ q * a)) * (μI : ℂ) *
            (idealSet K (traceDualIdeal K I)).indicator (1 : FiniteAdeleRing (𝓞 K) K → ℂ) a‖ ≤
            μI := by
          by_cases ha : a ∈ finiteIdealSubgroup K (traceDualIdeal K I)
          · rw [Set.indicator_of_mem (SetLike.mem_coe.mpr ha), Pi.one_apply, mul_one, norm_mul,
              norm_finAdeleChar, one_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ENNReal.toReal_nonneg]
          · rw [Set.indicator_of_notMem (show a ∉ idealSet K (traceDualIdeal K I) from ha),
              mul_zero, norm_zero]
            exact ENNReal.toReal_nonneg
        exact mul_le_mul hcoef
          ((hbound_clm _).trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun p _ ↦ hM p f hf _) hC_clm))
          (apply_nonneg (SchwartzMap.seminorm ℝ k n) _) ENNReal.toReal_nonneg
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Fourier

/-! ### 2. Global Adelic Poisson Summation -/

section Poisson

variable {K : Type*} [Field K] [NumberField K]

private def idealEquivIdealLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (I : Set K) ≃ idealLattice K I :=
  Equiv.ofBijective
    (fun a ↦ ⟨mixedEmbedding K a.1, (mem_idealLattice K I).mpr ⟨a.1, a.2, rfl⟩⟩)
    ⟨fun _ _ h ↦ Subtype.ext (mixedEmbedding_injective K (congrArg Subtype.val h)),
      fun y ↦ by
        obtain ⟨a, ha, hya⟩ := (mem_idealLattice K I).mp y.2
        exact ⟨⟨a, ha⟩, Subtype.ext hya⟩⟩

private lemma pureTensor_algebraMap_add (g : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (q a : K) :
    AdelicSchwartz.pureTensor g I (algebraMap K (FiniteAdeleRing (𝓞 K) K) q)
        (algebraMap K (AdeleRing (𝓞 K) K) (q + a)) =
      (I : Set K).indicator (fun b ↦ g (mixedEmbedding K q + mixedEmbedding K b)) a := by
  have hmem : (algebraMap K (AdeleRing (𝓞 K) K) (q + a)).2 ∈
      cosetSet K I (algebraMap K (FiniteAdeleRing (𝓞 K) K) q) ↔ a ∈ (I : Set K) := by
    rw [AdeleRing.algebraMap_snd_def, mem_cosetSet_iff, ← map_sub, add_sub_cancel_left,
      algebraMap_mem_finiteIdealSubgroup_iff]
  by_cases ha : a ∈ (I : Set K)
  · rw [AdelicSchwartz.pureTensor_apply_of_mem g I (hmem.mpr ha),
      AdeleRing.algebraMap_fst_def, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp,
      map_add, Set.indicator_of_mem ha]
  · rw [AdelicSchwartz.pureTensor_apply_of_notMem g I (mt hmem.mp ha), Set.indicator_of_notMem ha]

private lemma summable_norm_pureTensor_algebraMap (g : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (q : K) :
    Summable (fun x : K ↦ ‖AdelicSchwartz.pureTensor g I
      (algebraMap K (FiniteAdeleRing (𝓞 K) K) q) (algebraMap K (AdeleRing (𝓞 K) K) x)‖) := by
  rw [← (Equiv.addLeft q).summable_iff]
  change Summable (fun a : K ↦ ‖AdelicSchwartz.pureTensor g I
    (algebraMap K (FiniteAdeleRing (𝓞 K) K) q) (algebraMap K (AdeleRing (𝓞 K) K) (q + a))‖)
  simp_rw [pureTensor_algebraMap_add]
  have hnorm (a : K) :
      ‖(I : Set K).indicator (fun b ↦ g (mixedEmbedding K q + mixedEmbedding K b)) a‖ =
        (I : Set K).indicator (fun b ↦ ‖g (mixedEmbedding K q + mixedEmbedding K b)‖) a := by
    by_cases ha : a ∈ (I : Set K) <;> simp [ha]
  simp_rw [hnorm]; rw [← summable_subtype_iff_indicator]
  exact (idealEquivIdealLattice I).summable_iff.mpr
    (ZLattice.summable_norm_poisson_left (idealLattice K I) g (mixedEmbedding K q))

/-- Absolute summability of a global adelic Schwartz–Bruhat function along a shifted `K`-orbit. -/
theorem summable_norm_adelicSchwartz_mul (f : AdelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    Summable (fun x : K ↦
      ‖f (algebraMap K (AdeleRing (𝓞 K) K) x * (g : AdeleRing (𝓞 K) K))‖) := by
  let f' := f.mulAction g
  have heq : (fun x : K ↦ ‖f (algebraMap K (AdeleRing (𝓞 K) K) x * (g : AdeleRing (𝓞 K) K))‖) =
      fun x : K ↦ ‖f' (algebraMap K (AdeleRing (𝓞 K) K) x)‖ :=
    funext fun x ↦ by rw [AdelicSchwartz.mulAction_apply]
  rw [heq]
  obtain ⟨I, J, h⟩ := f'.exists_hasLevel
  obtain ⟨R, -, -, -, hf'⟩ := f'.exists_finite_coset_decomp h
  have hsum : Summable (fun x : K ↦ ∑ q ∈ R,
      ‖AdelicSchwartz.pureTensor (f'.archSlice (algebraMap K (FiniteAdeleRing (𝓞 K) K) q))
        I (algebraMap K (FiniteAdeleRing (𝓞 K) K) q)
        (algebraMap K (AdeleRing (𝓞 K) K) x)‖) :=
    summable_sum fun q _ ↦ summable_norm_pureTensor_algebraMap _ I q
  refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun x ↦ ?_
  conv_lhs => rw [hf']
  rw [AdelicSchwartz.sum_apply]; exact norm_sum_le R _

/-- Summability of a global adelic Schwartz–Bruhat function along a shifted `K`-orbit. -/
theorem summable_adelicSchwartz_mul (f : AdelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    Summable (fun x : K ↦
      f (algebraMap K (AdeleRing (𝓞 K) K) x * (g : AdeleRing (𝓞 K) K))) :=
  (summable_norm_adelicSchwartz_mul f g).of_norm

private def traceDualEquivMixedDual (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (traceDualIdeal K I : Set K) ≃ mixedDual K (idealLattice K I) :=
  Equiv.ofBijective
    (fun y ↦ ⟨traceToEuclidean K (mixedEmbedding K y.1), by
      rw [mixedDual_idealLattice (coe_traceDualIdeal K I)]
      exact Submodule.mem_map_of_mem ((mem_idealLattice K (traceDualIdeal K I)).mpr
        ⟨y.1, y.2, rfl⟩)⟩)
    ⟨fun _ _ h ↦ Subtype.ext <| mixedEmbedding_injective K <|
        (traceToEuclidean K).injective (congrArg Subtype.val h),
      fun ⟨_, hm⟩ ↦ by
        rw [mixedDual_idealLattice (coe_traceDualIdeal K I)] at hm
        obtain ⟨z, hz, hzm⟩ := Submodule.mem_map.mp hm
        obtain ⟨y, hy, rfl⟩ := (mem_idealLattice K (traceDualIdeal K I)).mp hz
        exact ⟨⟨y, hy⟩, Subtype.ext hzm⟩⟩

private lemma adelic_poisson_summation_pureTensor (g : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (q : K) :
    ∑' x : K, AdelicSchwartz.pureTensor g I
        (algebraMap K (FiniteAdeleRing (𝓞 K) K) q) (algebraMap K (AdeleRing (𝓞 K) K) x) =
      ∑' y : K, adelicFourier (AdelicSchwartz.pureTensor g I
        (algebraMap K (FiniteAdeleRing (𝓞 K) K) q)) (algebraMap K (AdeleRing (𝓞 K) K) y) := by
  have hlhs : ∑' x : K, AdelicSchwartz.pureTensor g I
      (algebraMap K (FiniteAdeleRing (𝓞 K) K) q) (algebraMap K (AdeleRing (𝓞 K) K) x) =
      ∑' ℓ : idealLattice K I, g (mixedEmbedding K q + ℓ) := by
    rw [← (Equiv.addLeft q).tsum_eq]
    change ∑' a : K, AdelicSchwartz.pureTensor g I
      (algebraMap K (FiniteAdeleRing (𝓞 K) K) q) (algebraMap K (AdeleRing (𝓞 K) K) (q + a)) = _
    simp_rw [pureTensor_algebraMap_add]
    rw [← tsum_subtype, ← (idealEquivIdealLattice I).tsum_eq]; rfl
  rw [hlhs, tsum_eq_tsum_mixedDual_mixedFourier K (idealLattice K I) g (mixedEmbedding K q),
    ← (traceDualEquivMixedDual I).tsum_eq]
  have hcov : (ZLattice.covolume (idealLattice K I) : ℂ)⁻¹ =
      (2 ^ nrComplexPlaces K : ℂ) * ((finAdeleHaar K (idealSet K I)).toReal : ℂ) := by
    have hC : ((ZLattice.covolume (idealLattice K I))⁻¹ : ℂ) =
        (((2 ^ nrComplexPlaces K : ℝ) * (finAdeleHaar K (idealSet K I)).toReal) : ℂ) := by
      exact_mod_cast (two_pow_nrComplexPlaces_mul_finAdeleHaar_eq_covolume_inv K I).symm
    simpa only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat] using hC
  rw [hcov, ← tsum_mul_left]; symm
  have hterm (y : K) :
      adelicFourier (AdelicSchwartz.pureTensor g I
          (algebraMap K (FiniteAdeleRing (𝓞 K) K) q)) (algebraMap K (AdeleRing (𝓞 K) K) y) =
        (traceDualIdeal K I : Set K).indicator (fun z ↦
          ((2 ^ nrComplexPlaces K : ℂ) * ((finAdeleHaar K (idealSet K I)).toReal : ℂ)) *
            (mixedFourier K g (traceToEuclidean K (mixedEmbedding K z)) *
              cexp (2 * π * Complex.I *
                mixedInner K (mixedEmbedding K q)
                  (traceToEuclidean K (mixedEmbedding K z))))) y := by
    rw [adelicFourier_pureTensor, AdeleRing.algebraMap_fst_def, AdeleRing.algebraMap_snd_def,
      ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, archFourierCLM_apply]
    have hmem := algebraMap_mem_finiteIdealSubgroup_iff K y (traceDualIdeal K I)
    by_cases hy : y ∈ (traceDualIdeal K I : Set K)
    · rw [Set.indicator_of_mem (SetLike.mem_coe.mpr (hmem.mpr hy)), Set.indicator_of_mem hy,
        Pi.one_apply, mul_one]
      have hphase : finAdeleChar K (-(algebraMap K (FiniteAdeleRing (𝓞 K) K) q *
            algebraMap K (FiniteAdeleRing (𝓞 K) K) y)) =
            cexp (2 * π * Complex.I *
              mixedInner K (mixedEmbedding K q)
                (traceToEuclidean K (mixedEmbedding K y))) := by
        rw [← map_mul, ← map_neg, finAdeleChar_algebraMap,
          show -(Algebra.trace ℚ K (-(q * y)) : ℝ) = (Algebra.trace ℚ K (q * y) : ℝ) by
            rw [map_neg, Rat.cast_neg, neg_neg],
          Real.fourierChar_apply, mixedInner_mixedEmbedding_traceToEuclidean]
        congr 1; push_cast; ring
      rw [hphase]; ring
    · rw [Set.indicator_of_notMem (show algebraMap K (FiniteAdeleRing (𝓞 K) K) y ∉
          idealSet K (traceDualIdeal K I) from mt hmem.mp hy),
        Set.indicator_of_notMem hy, mul_zero, mul_zero]
  simp_rw [hterm]; rw [← tsum_subtype]; rfl

/-- **Global Adelic Poisson Summation Formula (at `g = 1`)**:
`∑' x : K, f (algebraMap x) = ∑' y : K, adelicFourier f (algebraMap y)`. -/
theorem adelic_poisson_summation_one (f : AdelicSchwartz K) :
    ∑' x : K, f (algebraMap K (AdeleRing (𝓞 K) K) x) =
      ∑' y : K, adelicFourier f (algebraMap K (AdeleRing (𝓞 K) K) y) := by
  obtain ⟨I, J, h⟩ := f.exists_hasLevel; obtain ⟨R, -, -, -, hf⟩ := f.exists_finite_coset_decomp h
  rw [hf, adelicFourier_sum]; simp_rw [AdelicSchwartz.sum_apply]
  rw [Summable.tsum_finsetSum fun q _ ↦ by
      simpa only [Units.val_one, mul_one] using summable_adelicSchwartz_mul
        (AdelicSchwartz.pureTensor (f.archSlice (algebraMap K _ q)) I (algebraMap K _ q)) 1,
    Summable.tsum_finsetSum fun q _ ↦ by
      simpa only [Units.val_one, mul_one] using summable_adelicSchwartz_mul (adelicFourier
        (AdelicSchwartz.pureTensor (f.archSlice (algebraMap K _ q)) I (algebraMap K _ q))) 1]
  exact Finset.sum_congr rfl fun q _ ↦ adelic_poisson_summation_pureTensor _ I q

/-- **Global Adelic Poisson Summation Formula**: for any `f : AdelicSchwartz K` and
`g : IdeleGroup (𝓞 K) K`, `∑' x : K, f (x * g) = ‖g‖⁻¹ * ∑' y : K, adelicFourier f (y * g⁻¹)`. -/
theorem adelic_poisson_summation (f : AdelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    ∑' x : K, f (algebraMap K (AdeleRing (𝓞 K) K) x * (g : AdeleRing (𝓞 K) K)) =
      (((ideleNorm g : ℝ≥0) : ℝ)⁻¹ : ℂ) * ∑' y : K, adelicFourier f
        (algebraMap K (AdeleRing (𝓞 K) K) y *
          ((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)) := by
  have h := adelic_poisson_summation_one (f.mulAction g)
  simp only [AdelicSchwartz.mulAction_apply, adelicFourier_mulAction] at h
  rw [h, tsum_mul_left]

end Poisson

/-! ### 3. One-Parameter Infinitesimal Derivation -/

section OneParamDeriv

variable {K : Type*} [Field K] [NumberField K]

/-- The infinitesimal derivation on `AdelicSchwartz K` associated to `γ : OneParamSubgroup K`,
acting slicewise by `mixedSpaceEulerDeriv γ.generator`. -/
def oneParamDeriv (γ : OneParamSubgroup K) (f : AdelicSchwartz K) : AdelicSchwartz K where
  toFun x := mixedSpaceEulerDeriv γ.generator (f.archSlice x.2)
    (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1)
  exists_level := by
    obtain ⟨I, J, h⟩ := f.exists_hasLevel
    exact ⟨I, J, h.1, fun x hx ↦ by rw [f.archSlice_eq_zero_of_notMem h hx, map_zero, zero_apply],
      fun x y hy ↦ by dsimp only; rw [f.archSlice_add_mem h x.2 hy]⟩
  exists_archSlice a := ⟨mixedSpaceEulerDeriv γ.generator (f.archSlice a), fun _ ↦ rfl⟩

/-- Pointwise evaluation of `oneParamDeriv γ f` via `mixedSpaceEulerDeriv` on the Archimedean
slice. -/
@[simp]
theorem oneParamDeriv_apply (γ : OneParamSubgroup K) (f : AdelicSchwartz K)
    (x : AdeleRing (𝓞 K) K) :
    oneParamDeriv γ f x = mixedSpaceEulerDeriv γ.generator (f.archSlice x.2)
      (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) := by
  rw [oneParamDeriv]; rfl

/-- The Archimedean slice of `oneParamDeriv γ f` at `a` is `mixedSpaceEulerDeriv γ.generator`
applied to `f.archSlice a`. -/
@[simp]
theorem oneParamDeriv_archSlice (γ : OneParamSubgroup K) (f : AdelicSchwartz K)
    (a : FiniteAdeleRing (𝓞 K) K) :
    (oneParamDeriv γ f).archSlice a = mixedSpaceEulerDeriv γ.generator (f.archSlice a) := by
  ext u; rw [AdelicSchwartz.archSlice_apply_mixed, oneParamDeriv_apply, RingEquiv.apply_symm_apply]

/-- `oneParamDeriv γ` preserves every finite-adelic level `(I, J)`. -/
theorem oneParamDeriv_hasLevel (γ : OneParamSubgroup K) {f : AdelicSchwartz K}
    {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ} (h : f.HasLevel I J) :
    (oneParamDeriv γ f).HasLevel I J :=
  ⟨h.1, fun x hx ↦ by
      rw [oneParamDeriv_apply, f.archSlice_eq_zero_of_notMem h hx, map_zero, zero_apply],
    fun x y hy ↦ by
      rw [oneParamDeriv_apply, oneParamDeriv_apply]
      dsimp only
      rw [f.archSlice_add_mem h x.2 hy]⟩

/-- `oneParamDeriv γ` maps `0` to `0`. -/
@[simp]
theorem oneParamDeriv_zero (γ : OneParamSubgroup K) :
    oneParamDeriv γ (0 : AdelicSchwartz K) = 0 := by ext x; simp

/-- `oneParamDeriv γ` preserves addition. -/
@[simp]
theorem oneParamDeriv_add (γ : OneParamSubgroup K) (f g : AdelicSchwartz K) :
    oneParamDeriv γ (f + g) = oneParamDeriv γ f + oneParamDeriv γ g := by ext x; simp

/-- `oneParamDeriv γ` commutes with complex scalar multiplication. -/
@[simp]
theorem oneParamDeriv_smul (γ : OneParamSubgroup K) (c : ℂ) (f : AdelicSchwartz K) :
    oneParamDeriv γ (c • f) = c • oneParamDeriv γ f := by ext x; simp

/-- The infinitesimal derivation along `γ` as a `ℂ`-linear map on `AdelicSchwartz K`. -/
def oneParamDerivLM (γ : OneParamSubgroup K) : AdelicSchwartz K →ₗ[ℂ] AdelicSchwartz K where
  toFun := oneParamDeriv γ; map_add' := oneParamDeriv_add γ; map_smul' := oneParamDeriv_smul γ

/-- Applying `oneParamDerivLM γ` agrees with `oneParamDeriv γ`. -/
@[simp]
theorem oneParamDerivLM_apply (γ : OneParamSubgroup K) (f : AdelicSchwartz K) :
    oneParamDerivLM γ f = oneParamDeriv γ f := by rw [oneParamDerivLM]; rfl

/-- `oneParamDeriv γ` commutes with finite sums. -/
@[simp]
theorem oneParamDeriv_sum {ι : Type*} (γ : OneParamSubgroup K) (s : Finset ι)
    (f : ι → AdelicSchwartz K) :
    oneParamDeriv γ (∑ i ∈ s, f i) = ∑ i ∈ s, oneParamDeriv γ (f i) :=
  map_sum (oneParamDerivLM γ) f s

/-- Action of `oneParamDeriv γ` on a pure tensor. -/
theorem oneParamDeriv_pureTensor (γ : OneParamSubgroup K) (g : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (c : FiniteAdeleRing (𝓞 K) K) :
    oneParamDeriv γ (AdelicSchwartz.pureTensor g I c) =
      AdelicSchwartz.pureTensor (mixedSpaceEulerDeriv γ.generator g) I c := by
  ext x; rw [oneParamDeriv_apply]
  by_cases hx : x.2 ∈ cosetSet K I c
  · rw [AdelicSchwartz.pureTensor_archSlice_of_mem g I hx,
      AdelicSchwartz.pureTensor_apply_of_mem _ I hx]
  · rw [AdelicSchwartz.pureTensor_archSlice_of_notMem g I hx, map_zero, _root_.zero_apply,
      AdelicSchwartz.pureTensor_apply_of_notMem _ I hx]

/-- Differentiating `t ↦ f (γ (posRealExp t) * x)` at `u` yields
`oneParamDeriv γ f (γ (posRealExp u) * x)`. -/
theorem hasDerivAt_comp_oneParamSubgroup (γ : OneParamSubgroup K) (f : AdelicSchwartz K)
    (x : AdeleRing (𝓞 K) K) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ f ((γ (posRealExp t) : AdeleRing (𝓞 K) K) * x))
      (oneParamDeriv γ f ((γ (posRealExp u) : AdeleRing (𝓞 K) K) * x)) u := by
  have hfin (t : ℝ) : ((γ (posRealExp t) : AdeleRing (𝓞 K) K) * x).2 = x.2 := by
    change (γ (posRealExp t) : AdeleRing (𝓞 K) K).2 * x.2 = x.2
    rw [← IdeleGroup.coe_toFiniteIdele, γ.toFiniteIdele_eq_one, Units.val_one, one_mul]
  have hinf (t : ℝ) : InfiniteAdeleRing.ringEquiv_mixedSpace K
      (((γ (posRealExp t) : AdeleRing (𝓞 K) K) * x).1) =
      mixedExp (t • γ.generator) * InfiniteAdeleRing.ringEquiv_mixedSpace K x.1 := by
    change InfiniteAdeleRing.ringEquiv_mixedSpace K
      ((γ (posRealExp t) : AdeleRing (𝓞 K) K).1 * x.1) = _
    rw [map_mul, γ.ringEquiv_mixedSpace_posRealExp t]
  have hfun : (fun t : ℝ ↦ f ((γ (posRealExp t) : AdeleRing (𝓞 K) K) * x)) = fun t : ℝ ↦
      f.archSlice x.2
        (mixedExp (t • γ.generator) * InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) :=
    funext fun t ↦ by rw [← hinf t, AdelicSchwartz.archSlice_apply, ← hfin t, Prod.mk.eta]
  rw [hfun, oneParamDeriv_apply, hfin u, hinf u]
  exact hasDerivAt_comp_mixedExp γ.generator (f.archSlice x.2)
    (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) u

/-- `oneParamDeriv γ f` vanishes at `0`. -/
theorem oneParamDeriv_apply_zero (γ : OneParamSubgroup K) (f : AdelicSchwartz K) :
    oneParamDeriv γ f 0 = 0 := by
  rw [oneParamDeriv_apply]
  change mixedSpaceEulerDeriv γ.generator (f.archSlice 0)
    (InfiniteAdeleRing.ringEquiv_mixedSpace K 0) = 0
  rw [map_zero, mixedSpaceEulerDeriv_apply_zero]

/-- **Integration by parts at `0` for `oneParamDeriv`**:
`adelicFourier (oneParamDeriv γ f) 0 = -log ‖γ(e)‖ * adelicFourier f 0`. -/
theorem adelicFourier_oneParamDeriv_zero (γ : OneParamSubgroup K) (f : AdelicSchwartz K) :
    adelicFourier (oneParamDeriv γ f) 0 =
      -(posRealLog (ideleNorm (γ (posRealExp 1))) : ℂ) * adelicFourier f 0 := by
  obtain ⟨I, J, h⟩ := f.exists_hasLevel; obtain ⟨R, -, -, -, hf⟩ := f.exists_finite_coset_decomp h
  rw [hf, oneParamDeriv_sum, adelicFourier_sum, adelicFourier_sum,
    AdelicSchwartz.sum_apply, AdelicSchwartz.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [oneParamDeriv_pureTensor, adelicFourier_apply_zero, adelicFourier_apply_zero,
    integral_pureTensor, integral_pureTensor, integral_mixedSpaceEulerDeriv,
    γ.posRealLog_ideleNorm_exp_one]; ring

/-- The infinitesimal derivation `oneParamDeriv γ` maps bounded sets to bounded sets. -/
theorem isBounded_oneParamDeriv_image (γ : OneParamSubgroup K)
    {B : Set (AdelicSchwartz K)} (hB : AdelicSchwartz.IsBounded B) :
    AdelicSchwartz.IsBounded (oneParamDeriv γ '' B) := by
  obtain ⟨I, J, hlev, hsem⟩ := hB
  refine ⟨I, J, fun _ ⟨f, hf, hfeq⟩ ↦ hfeq ▸ oneParamDeriv_hasLevel γ (hlev f hf), fun k n ↦ ?_⟩
  obtain ⟨s, C_clm, hC_clm, hbound_clm⟩ :=
    exists_seminorm_bound_of_clm (mixedSpaceEulerDeriv γ.generator) k n
  choose M hM using fun p : ℕ × ℕ ↦ hsem p.1 p.2
  refine ⟨C_clm * ∑ p ∈ s, M p, fun _ ⟨f, hf, hfeq⟩ a ↦ ?_⟩
  rw [← hfeq, oneParamDeriv_archSlice]
  exact (hbound_clm (f.archSlice a)).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hM p f hf a) hC_clm)

/-- The infinitesimal derivation `oneParamDeriv γ` commutes with right idele multiplication. -/
theorem oneParamDeriv_mulAction_comm (γ : OneParamSubgroup K) (g : IdeleGroup (𝓞 K) K)
    (f : AdelicSchwartz K) :
    oneParamDeriv γ (f.mulAction g) = (oneParamDeriv γ f).mulAction g := by
  ext x
  have h1 := hasDerivAt_comp_oneParamSubgroup γ (f.mulAction g) x 0
  have h2 := hasDerivAt_comp_oneParamSubgroup γ f (x * (g : AdeleRing (𝓞 K) K)) 0
  rw [show (fun t : ℝ ↦ (f.mulAction g) ((γ (posRealExp t) : AdeleRing (𝓞 K) K) * x)) =
      fun t : ℝ ↦ f ((γ (posRealExp t) : AdeleRing (𝓞 K) K) * (x * (g : AdeleRing (𝓞 K) K))) from
    funext fun t ↦ by rw [AdelicSchwartz.mulAction_apply, mul_assoc]] at h1
  simpa only [posRealExp_zero, map_one, Units.val_one, one_mul,
    AdelicSchwartz.mulAction_apply] using h1.unique h2

end OneParamDeriv

end NumberField.AdelicTheta.Global
