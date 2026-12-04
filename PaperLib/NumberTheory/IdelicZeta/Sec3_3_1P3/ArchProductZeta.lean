/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.SchwartzSpace.TensorProduct
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_1P3.ArchProductRho
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.PoissonSummation

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Analysis.Complex.Conformal.NormalFamilies
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MulVolume
import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import TauCeti.NumberTheory.NumberField.Global.Places.Connected

/-!
# Archimedean Product Zeta Integrals, Fourier Duality, and Vertical Strip Bounds

For a number field `F` and a unitary `S`-local character `χ : SLocalUnitaryChar F S_f`, this
module develops the archimedean product zeta integral `archProductZeta χ φ s` on the canonical
archimedean Schwartz space `ArchSLocalTestFn F = 𝓢(mixedSpace F, ℂ)`, together with:

* Pure-tensor construction `archPureTensor`, archimedean self-dual Fourier transform
  `archFourierCLM` / `archFourier`, Fourier inversion `archFourier_archFourier_apply`, and the
  canonical eigen-Schwartz Gaussian `archGaussian`.
* Consistency of `archZetaWeight` with `SLocalChar` (`archZetaWeight_ringEquiv_mixedSpace_units`),
  product factorization on `archPureTensor`, and explicit evaluation `archEulerFactor χ s` on
  `archGaussian χ`.
* Arbitrary-`φ` integrability, holomorphicity on `Re s > 0`, Euler differential operators
  (`exists_eulerOp_archProductZeta`), and uniform vertical strip Schwartz decay
  (`exists_strip_schwartz_archProductZeta`).
* Tate's Fubini pairing symmetry (`archProductZeta_mul_fourier_eq`), entire continuation
  `archZetaDivEuler`, the global functional equation `archZetaDivEuler_functional_eq`, and the
  vertical-strip derivative bound `exists_strip_schwartz_mul_exp_archZetaDivEuler` via Cauchy's
  closed-ball estimate.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory
  NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
  NumberField.mixedEmbedding SchwartzMap Set TauCeti.GlobalNumberFields
  TauCeti.NumberField.mixedEmbedding
open scoped BigOperators FourierTransform LineDeriv NNReal Real RealInnerProductSpace Topology

namespace IdelicZeta

attribute [local instance] Classical.propDecidable

/-! ### 1. Archimedean Schwartz Space and Pure Tensors -/

section ArchSchwartz

variable (F : Type*) [Field F] [NumberField F]

/-- The archimedean Schwartz test function space `𝓢(mixedSpace F, ℂ)` at all infinite places of
a number field `F`. -/
abbrev ArchSLocalTestFn := 𝓢(mixedSpace F, ℂ)

variable {F}

private def finZeroSchwartz (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    𝓢(Fin 0 → E, ℂ) where
  toFun _ := 1
  smooth' := contDiff_const
  decay' k m := by
    refine ⟨1, fun x ↦ ?_⟩
    cases k with
    | zero =>
      cases m with
      | zero => simp [norm_iteratedFDeriv_zero]
      | succ m =>
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
        simp
    | succ k =>
      have hx : x = 0 := Subsingleton.elim x 0
      subst hx
      rw [norm_zero, zero_pow (Nat.succ_ne_zero k), zero_mul]
      exact zero_le_one

private def finSuccCLE (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (Fin (n + 1) → E) ≃L[ℝ] (E × (Fin n → E)) where
  toFun x := (x 0, fun i ↦ x i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by
    ext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  right_inv p := by
    rcases p with ⟨x₀, xs⟩
    ext <;> rfl
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  continuous_toFun :=
    (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)
  continuous_invFun := continuous_pi fun i ↦
    Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i

private def piSchwartzProdFin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (g : Fin n → 𝓢(E, ℂ)) : 𝓢(Fin n → E, ℂ) :=
  match n with
  | 0 => finZeroSchwartz E
  | n + 1 =>
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (finSuccCLE n E)
      (SchwartzMap.prodMul (g 0) (piSchwartzProdFin (fun i : Fin n ↦ g i.succ)))

private lemma piSchwartzProdFin_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (g : Fin n → 𝓢(E, ℂ)) (x : Fin n → E) :
    piSchwartzProdFin g x = ∏ i : Fin n, g i (x i) := by
  induction n with
  | zero =>
    change (1 : ℂ) = ∏ i : Fin 0, g i (x i)
    simp
  | succ n ih =>
    change SchwartzMap.prodMul (g 0) (piSchwartzProdFin fun i : Fin n ↦ g i.succ)
      (finSuccCLE n E x) = _
    rw [SchwartzMap.prodMul_apply, ih, Fin.prod_univ_succ]
    rfl

private def piCongrLeftCLE {ι ι' E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] (e : ι ≃ ι') :
    (ι → E) ≃L[ℝ] (ι' → E) where
  toFun x j := x (e.symm j)
  invFun y i := y (e i)
  left_inv x := funext fun i ↦ by simp
  right_inv y := funext fun j ↦ by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun j ↦ continuous_apply (e.symm j)
  continuous_invFun := continuous_pi fun i ↦ continuous_apply (e i)

/-- Product Schwartz function `x ↦ ∏ i, f i (x i)` on a finite coordinate product `ι → E`. -/
def piSchwartzProd {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ι → 𝓢(E, ℂ)) : 𝓢(ι → E, ℂ) :=
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (piCongrLeftCLE e)
    (piSchwartzProdFin (fun k ↦ f (e.symm k)))

/-- Pointwise evaluation of `piSchwartzProd`. -/
@[simp]
theorem piSchwartzProd_apply {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ι → 𝓢(E, ℂ)) (x : ι → E) :
    piSchwartzProd f x = ∏ᶠ i : ι, f i (x i) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have h1 : piSchwartzProd f x =
      piSchwartzProdFin (fun k ↦ f (e.symm k)) (piCongrLeftCLE e x) := rfl
  rw [h1, piSchwartzProdFin_apply, finprod_eq_prod_of_fintype]
  exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl

/-- Pure-tensor test function on `mixedSpace F` built from local Schwartz functions at every real
and complex place. -/
def archPureTensor
    (fR : {w : InfinitePlace F // w.IsReal} → 𝓢(ℝ, ℂ))
    (fC : {w : InfinitePlace F // w.IsComplex} → 𝓢(ℂ, ℂ)) :
    ArchSLocalTestFn F :=
  SchwartzMap.prodMul (piSchwartzProd fR) (piSchwartzProd fC)

/-- Pointwise evaluation of `archPureTensor`. -/
@[simp]
theorem archPureTensor_apply
    (fR : {w : InfinitePlace F // w.IsReal} → 𝓢(ℝ, ℂ))
    (fC : {w : InfinitePlace F // w.IsComplex} → 𝓢(ℂ, ℂ))
    (x : mixedSpace F) :
    archPureTensor fR fC x =
      (∏ᶠ w : {w : InfinitePlace F // w.IsReal}, fR w (x.1 w)) *
        ∏ᶠ w : {w : InfinitePlace F // w.IsComplex}, fC w (x.2 w) := by
  simp [archPureTensor, SchwartzMap.prodMul_apply]

end ArchSchwartz

/-! ### 2. Archimedean Self-Dual Fourier Transform and Gaussian -/

section ArchFourier

variable (F : Type*) [Field F] [NumberField F]

/-- The continuous `ℝ`-linear involution/scaling `(yR, yC) ↦ (yR, 2 • conj yC)` matching Tate's
self-dual archimedean Fourier kernel `exp(-2πi x_R y_R - 4πi Re(x_C y_C))`. -/
private def archDualEquiv : mixedSpace F ≃L[ℝ] mixedSpace F :=
  (ContinuousLinearEquiv.refl ℝ ({w : InfinitePlace F // w.IsReal} → ℝ)).prodCongr
    (ContinuousLinearEquiv.piCongrRight fun _ ↦
      Complex.conjLIE.toContinuousLinearEquiv.trans
        (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)))

omit [NumberField F] in
private lemma archDualEquiv_apply (y : mixedSpace F) :
    archDualEquiv F y = (y.1, fun w ↦ (2 : ℝ) • starRingEnd ℂ (y.2 w)) :=
  rfl

/-- Mathlib's Euclidean Fourier transform transported to `𝓢(mixedSpace F, ℂ)` via
`euclidean.toMixed F`. -/
def mixedFourierCLM : 𝓢(mixedSpace F, ℂ) →L[ℂ] 𝓢(mixedSpace F, ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (euclidean.toMixed F).symm).comp
    ((SchwartzMap.fourierTransformCLM ℂ).comp
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (euclidean.toMixed F)))

/-- Pointwise evaluation of `mixedFourierCLM` equals `mixedFourier`. -/
theorem mixedFourierCLM_apply (φ : ArchSLocalTestFn F) (w : mixedSpace F) :
    mixedFourierCLM F φ w = mixedFourier F φ w := by
  let y := (euclidean.toMixed F).symm w
  have hw : w = euclidean.toMixed F y := ((euclidean.toMixed F).apply_symm_apply w).symm
  rw [hw]
  have h1 : mixedFourierCLM F φ (euclidean.toMixed F y) =
      𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (euclidean.toMixed F) φ) y := by
    simp [mixedFourierCLM, SchwartzMap.fourierTransformCLM_apply,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  rw [h1, mixedFourier_toMixed, SchwartzMap.fourier_coe]
  rfl

/-- The self-dual archimedean Fourier transform on `𝓢(mixedSpace F, ℂ)` as a continuous
`ℂ`-linear map, matching `𝓕` at real places and `complexFourier` at complex places. -/
def archFourierCLM : ArchSLocalTestFn F →L[ℂ] ArchSLocalTestFn F :=
  ((2 : ℂ) ^ InfinitePlace.nrComplexPlaces F) •
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (archDualEquiv F)).comp (mixedFourierCLM F)

variable {F}

/-- The self-dual archimedean Fourier transform on `ArchSLocalTestFn F`. -/
def archFourier (φ : ArchSLocalTestFn F) : ArchSLocalTestFn F :=
  archFourierCLM F φ

/-- Pointwise evaluation of `archFourier` in terms of `mixedFourier`. -/
theorem archFourier_apply (φ : ArchSLocalTestFn F) (y : mixedSpace F) :
    archFourier φ y =
      (2 : ℂ) ^ InfinitePlace.nrComplexPlaces F *
        mixedFourier F φ (y.1, fun w ↦ (2 : ℝ) • starRingEnd ℂ (y.2 w)) := by
  change ((2 : ℂ) ^ InfinitePlace.nrComplexPlaces F) *
      mixedFourierCLM F φ (archDualEquiv F y) = _
  rw [mixedFourierCLM_apply, archDualEquiv_apply]

/-- Additivity of `archFourier`. -/
@[simp]
theorem archFourier_add (φ ψ : ArchSLocalTestFn F) :
    archFourier (φ + ψ) = archFourier φ + archFourier ψ :=
  (archFourierCLM F).map_add φ ψ

/-- Scaling linearity of `archFourier`. -/
@[simp]
theorem archFourier_smul (c : ℂ) (φ : ArchSLocalTestFn F) :
    archFourier (c • φ) = c • archFourier φ :=
  (archFourierCLM F).map_smul c φ

/-- Integral formula for `archFourier`:
`archFourier φ y = 2^{r₂} * ∫ x, exp(-2πi (∑_{w real} x_w y_w + 2 ∑_{w complex} Re(x_w y_w))) φ x`.
-/
theorem archFourier_eq_integral (φ : ArchSLocalTestFn F) (y : mixedSpace F) :
    archFourier φ y =
      (2 : ℂ) ^ InfinitePlace.nrComplexPlaces F *
        ∫ x : mixedSpace F,
          Complex.exp ((-2 : ℂ) * Real.pi * Complex.I *
            (((∑ w : {w : InfinitePlace F // w.IsReal}, x.1 w * y.1 w) +
              (∑ w : {w : InfinitePlace F // w.IsComplex},
                2 * (x.2 w * y.2 w).re) : ℝ) : ℂ)) *
          φ x := by
  rw [archFourier_apply, mixedFourier_apply]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  have hinner : mixedInner F x (y.1, fun w ↦ (2 : ℝ) • starRingEnd ℂ (y.2 w)) =
      (∑ w : {w : InfinitePlace F // w.IsReal}, x.1 w * y.1 w) +
        ∑ w : {w : InfinitePlace F // w.IsComplex}, 2 * (x.2 w * y.2 w).re := by
    rw [mixedInner_def]
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [Complex.real_smul]; ring
  rw [hinner, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  congr 2
  push_cast
  ring

private lemma mixedFourier_mixedFourier_apply (φ : ArchSLocalTestFn F) (z : mixedSpace F) :
    mixedFourier F (mixedFourier F φ) z = φ (-z) := by
  let ψ : 𝓢(euclidean.mixedSpace F, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (euclidean.toMixed F) φ
  have hmem : (mixedFourier F φ : mixedSpace F → ℂ) =
      fun w ↦ 𝓕 ψ ((euclidean.toMixed F).symm w) := by
    ext w
    rw [← mixedFourierCLM_apply]
    simp [mixedFourierCLM, ψ, SchwartzMap.fourierTransformCLM_apply,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  let y := (euclidean.toMixed F).symm z
  have hz : z = euclidean.toMixed F y := ((euclidean.toMixed F).apply_symm_apply z).symm
  rw [hz, mixedFourier_toMixed]
  let fψ : 𝓢(euclidean.mixedSpace F, ℂ) := 𝓕 ψ
  have hfun : (fun x : euclidean.mixedSpace F ↦ mixedFourier F φ (euclidean.toMixed F x)) =
      ⇑fψ := by
    ext x
    rw [hmem]
    simp [fψ]
  rw [hfun]
  have hinvF : 𝓕⁻ fψ = ψ :=
    FourierTransform.fourierInv_fourier_eq (E := 𝓢(euclidean.mixedSpace F, ℂ)) ψ
  have h1 := DFunLike.congr_fun hinvF (-y)
  rw [SchwartzMap.fourierInv_apply_eq_fourier_neg, neg_neg, SchwartzMap.fourier_coe] at h1
  rw [h1]
  simp [ψ, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, map_neg]

/-- Self-duality / Fourier inversion for `archFourier`: applying it twice reflects the input. -/
theorem archFourier_archFourier_apply (φ : ArchSLocalTestFn F) (z : mixedSpace F) :
    archFourier (archFourier φ) z = φ (-z) := by
  have harith : (2 : ℂ) ^ InfinitePlace.nrComplexPlaces F *
      ((2 : ℂ) ^ InfinitePlace.nrComplexPlaces F *
        (((2 : ℝ) ^ (2 * InfinitePlace.nrComplexPlaces F) : ℝ)⁻¹ : ℂ)) = 1 := by
    push_cast
    rw [two_mul, pow_add]
    field_simp
  let conjC : ({w : InfinitePlace F // w.IsComplex} → ℂ) ≃ₗᵢ[ℝ]
      ({w : InfinitePlace F // w.IsComplex} → ℂ) :=
    { toFun := fun v w ↦ starRingEnd ℂ (v w)
      invFun := fun v w ↦ starRingEnd ℂ (v w)
      left_inv := fun v ↦ by ext w; simp
      right_inv := fun v ↦ by ext w; simp
      map_add' := fun u v ↦ by ext w; simp
      map_smul' := fun r v ↦ by ext w; simp [Complex.real_smul]
      norm_map' := fun v ↦ by simp [Pi.norm_def] }
  let g_prod : ({w : InfinitePlace F // w.IsReal} → ℝ) →
      ({w : InfinitePlace F // w.IsComplex} → ℂ) → ℂ := fun u₁ u₂ ↦
    Real.fourierChar (-mixedInner F (u₁, u₂) z) • mixedFourier F φ (u₁, u₂)
  have hmφ : Integrable (mixedFourierCLM F φ) := (mixedFourierCLM F φ).integrable
  have hg_int : Integrable (Function.uncurry g_prod)
      ((volume : Measure ({w : InfinitePlace F // w.IsReal} → ℝ)).prod
        (volume : Measure ({w : InfinitePlace F // w.IsComplex} → ℂ))) := by
    refine hmφ.norm.mono' ?_ (.of_forall fun p ↦ ?_)
    · have hcont : Continuous (fun p : mixedSpace F ↦
          Real.fourierChar (-mixedInner F p z) • mixedFourier F φ p) := by
        refine (Real.continuous_fourierChar.comp ?_).smul ?_
        · have hbil : Continuous fun p : mixedSpace F ↦ mixedInner F p z := by
            simp_rw [← mixedInnerBilin_apply]
            exact (mixedInnerBilin F |>.flip z).continuous_of_finiteDimensional
          exact hbil.neg
        · exact (funext (mixedFourierCLM_apply F φ) ▸ (mixedFourierCLM F φ).continuous)
      exact hcont.aestronglyMeasurable
    · dsimp only [g_prod, Function.uncurry]
      rw [Circle.smul_def, _root_.norm_smul, Circle.norm_coe, one_mul, mixedFourierCLM_apply]
  let conj₂ : mixedSpace F ≃ₜ mixedSpace F :=
    (Homeomorph.refl _).prodCongr conjC.toHomeomorph
  have hconj₂_mp : MeasurePreserving conj₂ volume volume :=
    (MeasurePreserving.id _).prod (volume_preserving_pi fun _ ↦ Complex.conjLIE.measurePreserving)
  have hinner_cov (p : mixedSpace F) :
      mixedInner F (p.1, fun w ↦ (2 : ℝ)⁻¹ • starRingEnd ℂ (p.2 w))
          (z.1, fun w ↦ (2 : ℝ) • starRingEnd ℂ (z.2 w)) =
        mixedInner F p z := by
    rw [mixedInner_def, mixedInner_def]
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, map_mul, map_ofNat,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hre : (starRingEnd ℂ (p.2 w) * z.2 w).re = (p.2 w * starRingEnd ℂ (z.2 w)).re := by
      have hc := Complex.conj_re (starRingEnd ℂ (p.2 w) * z.2 w)
      simp
    have hmul : (2 : ℂ)⁻¹ * starRingEnd ℂ (p.2 w) * ((2 : ℂ) * z.2 w) =
        starRingEnd ℂ (p.2 w) * z.2 w := by ring
    rw [hmul, hre]
  rw [archFourier_apply, mixedFourier_apply]
  have hstep1 : ∫ x : mixedSpace F,
      Real.fourierChar (-mixedInner F x (z.1, fun w ↦ (2 : ℝ) • starRingEnd ℂ (z.2 w))) •
        archFourier φ x =
      (2 : ℂ) ^ InfinitePlace.nrComplexPlaces F *
        ∫ x : mixedSpace F,
          Real.fourierChar (-mixedInner F x (z.1, fun w ↦ (2 : ℝ) • starRingEnd ℂ (z.2 w))) •
            mixedFourier F φ (x.1, fun w ↦ (2 : ℝ) • starRingEnd ℂ (x.2 w)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [archFourier_apply, Circle.smul_def, Circle.smul_def]
    ring
  rw [hstep1]
  have hconj_eq : ∫ x : mixedSpace F,
      Real.fourierChar (-mixedInner F x (z.1, fun w ↦ (2 : ℝ) • starRingEnd ℂ (z.2 w))) •
        mixedFourier F φ (x.1, fun w ↦ (2 : ℝ) • starRingEnd ℂ (x.2 w)) =
      ∫ p : mixedSpace F,
        Real.fourierChar (-mixedInner F (p.1, fun w ↦ starRingEnd ℂ (p.2 w))
          (z.1, fun w ↦ (2 : ℝ) • starRingEnd ℂ (z.2 w))) •
          mixedFourier F φ (p.1, (2 : ℝ) • p.2) := by
    rw [← hconj₂_mp.integral_comp conj₂.measurableEmbedding]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    change Real.fourierChar (-mixedInner F (p.1, conjC p.2) _) •
        mixedFourier F φ (p.1, fun w ↦ (2 : ℝ) • starRingEnd ℂ (conjC p.2 w)) = _
    congr 3
    ext w
    change (2 : ℝ) • starRingEnd ℂ (starRingEnd ℂ (p.2 w)) = (2 : ℝ) • p.2 w
    simp
  have hscale2_vol : Integrable (fun p : mixedSpace F ↦
      Real.fourierChar (-mixedInner F (p.1, fun w ↦ starRingEnd ℂ (p.2 w))
        (z.1, fun w ↦ (2 : ℝ) • starRingEnd ℂ (z.2 w))) •
        mixedFourier F φ (p.1, (2 : ℝ) • p.2)) volume := by
    let T2 : mixedSpace F ≃L[ℝ] mixedSpace F :=
      (ContinuousLinearEquiv.refl ℝ _).prodCongr
        (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero))
    let ψ2 := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ T2 (mixedFourierCLM F φ)
    refine ψ2.integrable.norm.mono' ?_ (.of_forall fun p ↦ ?_)
    · have hcont : Continuous fun p : mixedSpace F ↦
          Real.fourierChar (-mixedInner F (p.1, fun w ↦ starRingEnd ℂ (p.2 w))
            (z.1, fun w ↦ (2 : ℝ) • starRingEnd ℂ (z.2 w))) •
            mixedFourier F φ (p.1, (2 : ℝ) • p.2) := by
        refine (Real.continuous_fourierChar.comp ?_).smul ?_
        · have hbil : Continuous fun p : mixedSpace F ↦
              mixedInner F (conj₂ p) (z.1, fun w ↦ (2 : ℝ) • starRingEnd ℂ (z.2 w)) := by
            simp_rw [← mixedInnerBilin_apply]
            exact ((mixedInnerBilin F |>.flip _).continuous_of_finiteDimensional).comp
              conj₂.continuous
          exact hbil.neg
        · exact ψ2.continuous.congr fun q ↦ by
            change mixedFourierCLM F φ (T2 q) = mixedFourier F φ (q.1, (2 : ℝ) • q.2)
            rw [mixedFourierCLM_apply]
            rfl
      exact hcont.aestronglyMeasurable
    · rw [Circle.smul_def, _root_.norm_smul, Circle.norm_coe, one_mul]
      change ‖mixedFourier F φ (p.1, (2 : ℝ) • p.2)‖ ≤ ‖mixedFourierCLM F φ (T2 p)‖
      rw [mixedFourierCLM_apply]
      exact le_rfl
  have hscale2_int : Integrable (fun p : mixedSpace F ↦
      Real.fourierChar (-mixedInner F (p.1, fun w ↦ starRingEnd ℂ (p.2 w))
        (z.1, fun w ↦ (2 : ℝ) • starRingEnd ℂ (z.2 w))) •
        mixedFourier F φ (p.1, (2 : ℝ) • p.2))
      ((volume : Measure ({w : InfinitePlace F // w.IsReal} → ℝ)).prod
        (volume : Measure ({w : InfinitePlace F // w.IsComplex} → ℂ))) := by
    rwa [← Measure.volume_eq_prod]
  rw [hconj_eq, Measure.volume_eq_prod, integral_prod _ hscale2_int]
  have hscale : ∀ x₁ : {w : InfinitePlace F // w.IsReal} → ℝ,
      ∫ x₂ : {w : InfinitePlace F // w.IsComplex} → ℂ,
        Real.fourierChar (-mixedInner F (x₁, fun w ↦ starRingEnd ℂ (x₂ w))
          (z.1, fun w ↦ (2 : ℝ) • starRingEnd ℂ (z.2 w))) •
          mixedFourier F φ (x₁, (2 : ℝ) • x₂) =
      (((2 : ℝ) ^ (2 * InfinitePlace.nrComplexPlaces F) : ℝ)⁻¹ : ℂ) *
        ∫ u₂ : {w : InfinitePlace F // w.IsComplex} → ℂ, g_prod x₁ u₂ := by
    intro x₁
    have heq_f : (fun x₂ : {w : InfinitePlace F // w.IsComplex} → ℂ ↦
        Real.fourierChar (-mixedInner F (x₁, fun w ↦ starRingEnd ℂ (x₂ w))
          (z.1, fun w ↦ (2 : ℝ) • starRingEnd ℂ (z.2 w))) •
          mixedFourier F φ (x₁, (2 : ℝ) • x₂)) =
        fun x₂ ↦ g_prod x₁ ((2 : ℝ) • x₂) := by
      ext x₂
      dsimp only [g_prod]
      have h2' : (fun w ↦ (2 : ℝ)⁻¹ • starRingEnd ℂ (((2 : ℝ) • x₂) w)) =
          fun w ↦ starRingEnd ℂ (x₂ w) := by
        ext w
        simp [Complex.real_smul, map_ofNat]
      have hin := hinner_cov (x₁, (2 : ℝ) • x₂)
      rw [h2'] at hin
      rw [hin]
    rw [heq_f, Measure.integral_comp_smul _ (g_prod x₁) (2 : ℝ)]
    have hdim : Module.finrank ℝ ({w : InfinitePlace F // w.IsComplex} → ℂ) =
        2 * InfinitePlace.nrComplexPlaces F := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Complex.finrank_real_complex, show Fintype.card {w : InfinitePlace F // w.IsComplex} =
          InfinitePlace.nrComplexPlaces F from rfl, mul_comm]
    rw [hdim, abs_of_nonneg (by positivity), Complex.real_smul, ← Complex.ofReal_inv]
  simp_rw [hscale, integral_const_mul]
  have hprod_g : ∫ p : mixedSpace F, Function.uncurry g_prod p =
      ∫ a : {w : InfinitePlace F // w.IsReal} → ℝ,
        ∫ u₂ : {w : InfinitePlace F // w.IsComplex} → ℂ, g_prod a u₂ := by
    rw [Measure.volume_eq_prod, integral_prod _ hg_int]
    rfl
  rw [← hprod_g]
  have hmf : ∫ p : mixedSpace F, Function.uncurry g_prod p =
      mixedFourier F (mixedFourier F φ) z := by
    rw [mixedFourier_apply]
    rfl
  rw [hmf, mixedFourier_mixedFourier_apply]
  linear_combination φ (-z) * harith

/-- `archFourier` factors on pure tensors into `𝓕` at real places and `complexFourier` at
complex places. -/
theorem archFourier_archPureTensor
    (fR : {w : InfinitePlace F // w.IsReal} → 𝓢(ℝ, ℂ))
    (fC : {w : InfinitePlace F // w.IsComplex} → 𝓢(ℂ, ℂ)) :
    archFourier (F := F) (archPureTensor fR fC) =
      archPureTensor (fun w ↦ 𝓕 (fR w)) (fun w ↦ complexFourier (fC w)) := by
  ext y
  rw [archFourier_eq_integral, archPureTensor_apply, finprod_eq_prod_of_fintype,
    finprod_eq_prod_of_fintype]
  let gR : {w : InfinitePlace F // w.IsReal} → ℝ → ℂ := fun w t ↦
    Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (y.1 w : ℂ)) * fR w t
  let gC : {w : InfinitePlace F // w.IsComplex} → ℂ → ℂ := fun w z ↦
    2 * Complex.exp (-4 * Real.pi * Complex.I * ((z * y.2 w).re : ℂ)) * fC w z
  have hgR_int : ∀ w, Integrable (gR w) := fun w ↦ by
    refine (fR w).integrable.norm.mono' (by fun_prop : Continuous (gR w)).aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (y.1 w : ℂ))‖ = 1 := by
      rw [show -2 * Real.pi * Complex.I * (t : ℂ) * (y.1 w : ℂ) =
        (((-2 * Real.pi * t * y.1 w : ℝ) : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    dsimp only [gR]
    rw [norm_mul, hexp, one_mul]
  have hgC_int : ∀ w, Integrable (gC w) := fun w ↦ by
    refine ((fC w).integrable.norm.const_mul 2).mono'
      (by fun_prop : Continuous (gC w)).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    have hexp : ‖Complex.exp (-4 * Real.pi * Complex.I * ((z * y.2 w).re : ℂ))‖ = 1 := by
      rw [show -4 * Real.pi * Complex.I * ((z * y.2 w).re : ℂ) =
        (((-4 * Real.pi * (z * y.2 w).re : ℝ) : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    dsimp only [gC]
    rw [norm_mul, norm_mul, Complex.norm_ofNat, hexp, mul_one]
  have hprod_eq : (2 : ℂ) ^ InfinitePlace.nrComplexPlaces F *
      ∫ x : mixedSpace F,
        Complex.exp (-2 * Real.pi * Complex.I *
          (((∑ w : {w : InfinitePlace F // w.IsReal}, x.1 w * y.1 w) +
            (∑ w : {w : InfinitePlace F // w.IsComplex}, 2 * (x.2 w * y.2 w).re) : ℝ) : ℂ)) *
        archPureTensor fR fC x =
      ∫ x : mixedSpace F,
        (∏ w : {w : InfinitePlace F // w.IsReal}, gR w (x.1 w)) *
          (∏ w : {w : InfinitePlace F // w.IsComplex}, gC w (x.2 w)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [archPureTensor_apply, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
    dsimp only [gR, gC]
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      show Fintype.card {w : InfinitePlace F // w.IsComplex} =
        InfinitePlace.nrComplexPlaces F from rfl]
    push_cast
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Complex.exp_add, Complex.exp_sum,
      Complex.exp_sum]
    have hR_exp : ∀ w : {w : InfinitePlace F // w.IsReal},
        Complex.exp (-2 * Real.pi * Complex.I * ((x.1 w : ℂ) * (y.1 w : ℂ))) =
          Complex.exp (-2 * Real.pi * Complex.I * (x.1 w : ℂ) * (y.1 w : ℂ)) := fun w ↦ by
      congr 1; ring
    have hC_exp : ∀ w : {w : InfinitePlace F // w.IsComplex},
        Complex.exp (-2 * Real.pi * Complex.I * (2 * ((x.2 w * y.2 w).re : ℂ))) =
          Complex.exp (-4 * Real.pi * Complex.I * ((x.2 w * y.2 w).re : ℂ)) := fun w ↦ by
      congr 1; ring
    simp_rw [hR_exp, hC_exp]
    ring
  rw [hprod_eq, Measure.volume_eq_prod,
    integral_prod_mul (fun x₁ : {w : InfinitePlace F // w.IsReal} → ℝ ↦
      ∏ w, gR w (x₁ w)) (fun x₂ : {w : InfinitePlace F // w.IsComplex} → ℂ ↦
      ∏ w, gC w (x₂ w)),
    integral_fintype_prod_volume_eq_prod gR, integral_fintype_prod_volume_eq_prod gC]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [gR]
    rw [RCLike.inner_apply, conj_trivial, smul_eq_mul]
    congr 2; push_cast; ring
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [complexFourier_apply, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only [gC]; ring

/-- The canonical archimedean eigen-Gaussian `archGaussian χ ∈ 𝓢(mixedSpace F, ℂ)` attached to
a unitary `S`-local character `χ`. -/
def archGaussian {S_f : Finset (HeightOneSpectrum (𝓞 F))}
    (χ : SLocalUnitaryChar F S_f) :
    ArchSLocalTestFn F :=
  archPureTensor
    (fun w ↦ if χ.realParity w = 0 then realGaussianEven else realGaussianOdd)
    (fun w ↦ complexGaussian (χ.complexAngularFreq w))

/-- `archFourier` transforms `archGaussian χ` into `(archLocalEpsilon χ)⁻¹ • archGaussian χ⁻¹`. -/
theorem archFourier_archGaussian {S_f : Finset (HeightOneSpectrum (𝓞 F))}
    (χ : SLocalUnitaryChar F S_f) :
    archFourier (F := F) (archGaussian χ) = (archLocalEpsilon χ)⁻¹ • archGaussian χ⁻¹ := by
  rw [archGaussian, archFourier_archPureTensor]
  ext x
  rw [_root_.smul_apply, archGaussian, archPureTensor_apply, archPureTensor_apply,
    finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
    finprod_eq_prod_of_fintype, archLocalEpsilon_def, finprod_eq_prod_of_fintype,
    finprod_eq_prod_of_fintype, smul_eq_mul, mul_inv, ← Finset.prod_inv_distrib,
    ← Finset.prod_inv_distrib]
  have hR : (∏ w : {w : InfinitePlace F // w.IsReal},
      (𝓕 (if χ.realParity w = 0 then realGaussianEven else realGaussianOdd)) (x.1 w)) =
      (∏ w : {w : InfinitePlace F // w.IsReal}, (realLocalEpsilon (χ.realParity w))⁻¹) *
        ∏ w : {w : InfinitePlace F // w.IsReal},
          (if χ⁻¹.realParity w = 0 then realGaussianEven else realGaussianOdd) (x.1 w) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [SLocalUnitaryChar.realParity_inv]
    by_cases hp : χ.realParity w = 0
    · simp [hp, fourier_realGaussianEven]
    · have hp1 : χ.realParity w = 1 := by
        have hlt := ZMod.val_lt (χ.realParity w)
        have hne : (χ.realParity w).val ≠ 0 := fun h0 ↦ hp ((ZMod.val_eq_zero _).mp h0)
        exact ZMod.val_injective 2 (by change (χ.realParity w).val = 1; omega)
      simp only [hp1, one_ne_zero, ↓reduceIte, fourier_realGaussianOdd, _root_.smul_apply,
        smul_eq_mul, realLocalEpsilon_one]
      have hI : Complex.I⁻¹ = -Complex.I := inv_I
      rw [hI]
  have hC : (∏ w : {w : InfinitePlace F // w.IsComplex},
      complexFourier (complexGaussian (χ.complexAngularFreq w)) (x.2 w)) =
      (∏ w : {w : InfinitePlace F // w.IsComplex},
        (complexLocalEpsilon (χ.complexAngularFreq w))⁻¹) *
        ∏ w : {w : InfinitePlace F // w.IsComplex},
          complexGaussian (χ⁻¹.complexAngularFreq w) (x.2 w) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [complexFourier_complexGaussian, SLocalUnitaryChar.complexAngularFreq_inv,
      _root_.smul_apply, smul_eq_mul, complexLocalEpsilon_def]
    congr 1
    have hI : (Complex.I ^ (χ.complexAngularFreq w).natAbs)⁻¹ =
        (-Complex.I) ^ (χ.complexAngularFreq w).natAbs := by
      rw [← inv_pow, inv_I]
    exact hI.symm
  rw [hR, hC]
  ring

end ArchFourier

/-! ### 3. Archimedean Zeta Integral, Consistency with `SLocalChar`, and Factorization -/

section ArchZetaDef

variable {F : Type*} [Field F] [NumberField F] {S_f : Finset (HeightOneSpectrum (𝓞 F))}

/-- Local zeta weight `sgn(t)^{ε_w} * |t|^{s + i t_w - 1}` at a real place `w`. -/
@[expose] def archZetaRealWeight (χ : SLocalUnitaryChar F S_f)
    (w : {w : InfinitePlace F // w.IsReal}) (s : ℂ) (t : ℝ) : ℂ :=
  (SignType.sign t : ℂ) ^ (χ.realParity w).val *
    ((|t| : ℝ) : ℂ) ^ (s + (χ.realImagShift w : ℂ) * I - 1)

/-- Definitional formula for `archZetaRealWeight`. -/
theorem archZetaRealWeight_def (χ : SLocalUnitaryChar F S_f)
    (w : {w : InfinitePlace F // w.IsReal}) (s : ℂ) (t : ℝ) :
    archZetaRealWeight χ w s t =
      (SignType.sign t : ℂ) ^ (χ.realParity w).val *
        ((|t| : ℝ) : ℂ) ^ (s + (χ.realImagShift w : ℂ) * I - 1) :=
  rfl

/-- Local zeta weight `(z / |z|)^{k_w} * |z|^{2(s + i t_w) - 2}` at a complex place `w`. -/
@[expose] def archZetaComplexWeight (χ : SLocalUnitaryChar F S_f)
    (w : {w : InfinitePlace F // w.IsComplex}) (s : ℂ) (z : ℂ) : ℂ :=
  (z / (‖z‖ : ℂ)) ^ (χ.complexAngularFreq w) *
    ((‖z‖ : ℝ) : ℂ) ^ (2 * (s + (χ.complexImagShift w : ℂ) * I) - 2)

/-- Definitional formula for `archZetaComplexWeight`. -/
theorem archZetaComplexWeight_def (χ : SLocalUnitaryChar F S_f)
    (w : {w : InfinitePlace F // w.IsComplex}) (s : ℂ) (z : ℂ) :
    archZetaComplexWeight χ w s z =
      (z / (‖z‖ : ℂ)) ^ (χ.complexAngularFreq w) *
        ((‖z‖ : ℝ) : ℂ) ^ (2 * (s + (χ.complexImagShift w : ℂ) * I) - 2) :=
  rfl

/-- Product archimedean zeta weight on `mixedSpace F` for `χ : SLocalUnitaryChar F S_f`. -/
@[expose] def archZetaWeight (χ : SLocalUnitaryChar F S_f) (s : ℂ) (x : mixedSpace F) : ℂ :=
  (∏ᶠ w : {w : InfinitePlace F // w.IsReal}, archZetaRealWeight χ w s (x.1 w)) *
    ∏ᶠ w : {w : InfinitePlace F // w.IsComplex}, archZetaComplexWeight χ w s (x.2 w)

/-- Definitional formula for `archZetaWeight`. -/
theorem archZetaWeight_def (χ : SLocalUnitaryChar F S_f) (s : ℂ) (x : mixedSpace F) :
    archZetaWeight χ s x =
      (∏ᶠ w : {w : InfinitePlace F // w.IsReal}, archZetaRealWeight χ w s (x.1 w)) *
        ∏ᶠ w : {w : InfinitePlace F // w.IsComplex}, archZetaComplexWeight χ w s (x.2 w) :=
  rfl

/-- The archimedean product zeta integral `Z_{S_∞}(φ, χ, s)` for `φ : ArchSLocalTestFn F`. -/
@[expose] def archProductZeta (χ : SLocalUnitaryChar F S_f) (φ : ArchSLocalTestFn F) (s : ℂ) : ℂ :=
  ((2 / Real.pi : ℝ) : ℂ) ^ InfinitePlace.nrComplexPlaces F *
    ∫ x : mixedSpace F, φ x * archZetaWeight χ s x

/-- Definitional unfolding of `archProductZeta`. -/
theorem archProductZeta_def (χ : SLocalUnitaryChar F S_f) (φ : ArchSLocalTestFn F) (s : ℂ) :
    archProductZeta χ φ s =
      ((2 / Real.pi : ℝ) : ℂ) ^ InfinitePlace.nrComplexPlaces F *
        ∫ x : mixedSpace F, φ x * archZetaWeight χ s x :=
  rfl

/-- Scaling linearity of `archProductZeta` in the test function. -/
theorem archProductZeta_smul (c : ℂ) (χ : SLocalUnitaryChar F S_f)
    (φ : ArchSLocalTestFn F) (s : ℂ) :
    archProductZeta χ (c • φ) s = c * archProductZeta χ φ s := by
  rw [archProductZeta_def, archProductZeta_def]
  have h : (∫ x : mixedSpace F, (c • φ) x * archZetaWeight χ s x) =
      c * ∫ x : mixedSpace F, φ x * archZetaWeight χ s x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ ↦ by
      simp only [_root_.smul_apply, smul_eq_mul]; ring)
  rw [h]; ring

private lemma prod_infinitePlace_split_arch {M : Type*} [CommMonoid M]
    (f : InfinitePlace F → M) :
    (∏ w : InfinitePlace F, f w) =
      (∏ w : {w : InfinitePlace F // w.IsReal}, f w.1) *
        (∏ w : {w : InfinitePlace F // w.IsComplex}, f w.1) := by
  let e : {w : InfinitePlace F // w.IsReal} ⊕ {w : InfinitePlace F // w.IsComplex} ≃
      InfinitePlace F :=
    (Equiv.sumCongr (Equiv.refl _)
      (Equiv.subtypeEquivRight fun _ ↦ InfinitePlace.not_isReal_iff_isComplex.symm)).trans
      (Equiv.sumCompl fun w : InfinitePlace F ↦ w.IsReal)
  rw [← Fintype.prod_equiv e (fun x ↦ f (e x)) f (fun _ ↦ rfl), Fintype.prod_sum_type]
  congr 1

private lemma finset_prod_cpow_ofReal_nonneg {ι : Type*} (S : Finset ι)
    (f : ι → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) (z : ℂ) :
    ((∏ i ∈ S, f i : ℝ) : ℂ) ^ z = ∏ i ∈ S, ((f i : ℝ) : ℂ) ^ z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (hf a (Finset.mem_insert_self a S))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Consistency of `archZetaWeight` with `χ` and `sLocalNorm` on `(InfiniteAdeleRing F)ˣ`:
under `InfiniteAdeleRing.ringEquiv_mixedSpace F`, `archZetaWeight χ s` equals
`χ (u, 1) * |u|_{F,S}^{s - 1}`. -/
theorem archZetaWeight_ringEquiv_mixedSpace_units (χ : SLocalUnitaryChar F S_f) (s : ℂ)
    (u : (InfiniteAdeleRing F)ˣ) :
    archZetaWeight χ s
        (InfiniteAdeleRing.ringEquiv_mixedSpace F (u : InfiniteAdeleRing F)) =
      (χ (u, (1 : ∀ v : S_f, (v.1.adicCompletion F)ˣ)) : ℂ) *
        (((sLocalNorm (u, (1 : ∀ v : S_f, (v.1.adicCompletion F)ˣ)) : ℝ≥0) : ℝ) : ℂ) ^ (s - 1) := by
  let x_u : mixedSpace F := InfiniteAdeleRing.ringEquiv_mixedSpace F (u : InfiniteAdeleRing F)
  let u_S : SLocalIdele F S_f := (u, 1)
  have hnorm_uS : ((sLocalNorm u_S : ℝ≥0) : ℝ) =
      ∏ w : InfinitePlace F, completionNormalizedAbsValue w ((u : InfiniteAdeleRing F) w) := by
    rw [coe_sLocalNorm]
    simp [u_S]
  have hchar_split : (χ u_S : ℂ) =
      ∏ w : InfinitePlace F,
        (χ.infiniteComponent w (ContinuousMulEquiv.piUnits u w) : ℂ) := by
    let projInf (w₀ : InfinitePlace F) : SLocalIdele F S_f →* w₀.Completion :=
      { toFun x := (x.1 : InfiniteAdeleRing F) w₀
        map_one' := rfl
        map_mul' _ _ := rfl }
    let projFin : SLocalIdele F S_f →* (∀ v : S_f, (v.1.adicCompletion F)ˣ) :=
      { toFun x := x.2
        map_one' := rfl
        map_mul' _ _ := rfl }
    have huS_eq : u_S =
        ∏ w : InfinitePlace F,
          ofInfinitePlace (S_f := S_f) w (ContinuousMulEquiv.piUnits u w) := by
      refine Prod.ext (Units.ext ?_) ?_
      · funext w₀
        change ((u : InfiniteAdeleRing F) w₀) =
          projInf w₀ (∏ w, ofInfinitePlace w (ContinuousMulEquiv.piUnits u w))
        rw [map_prod, Finset.prod_eq_single w₀
          (fun w _ hw ↦ by dsimp [projInf]; exact coe_ofInfinitePlace_fst_of_ne (Ne.symm hw) _)
          (by simp)]
        dsimp [projInf]
        rw [coe_ofInfinitePlace_fst_self]
        rfl
      · change (1 : ∀ v : S_f, (v.1.adicCompletion F)ˣ) =
          projFin (∏ w, ofInfinitePlace w (ContinuousMulEquiv.piUnits u w))
        rw [map_prod]
        exact (Finset.prod_eq_one fun w _ ↦ ofInfinitePlace_apply_snd _ _).symm
    let toC : Circle →* ℂ :=
      { toFun := Subtype.val
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    conv_lhs => rw [huS_eq, map_prod]
    rw [show ((∏ w : InfinitePlace F,
        χ (ofInfinitePlace w (ContinuousMulEquiv.piUnits u w)) : Circle) : ℂ) =
      toC (∏ w : InfinitePlace F,
        χ (ofInfinitePlace w (ContinuousMulEquiv.piUnits u w))) from rfl, map_prod]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    change ((χ (ofInfinitePlace w (ContinuousMulEquiv.piUnits u w)) : Circle) : ℂ) = _
    rw [SLocalUnitaryChar.infiniteComponent_apply]
  have hcpow_split :
      ((∏ w : InfinitePlace F,
        completionNormalizedAbsValue w ((u : InfiniteAdeleRing F) w) : ℝ) : ℂ) ^ (s - 1) =
      (∏ w : {w : InfinitePlace F // w.IsReal},
        ((completionNormalizedAbsValue w.1 ((u : InfiniteAdeleRing F) w.1) : ℝ) : ℂ) ^ (s - 1)) *
      ∏ w : {w : InfinitePlace F // w.IsComplex},
        ((completionNormalizedAbsValue w.1 ((u : InfiniteAdeleRing F) w.1) : ℝ) : ℂ) ^ (s - 1) := by
    have hnnR : 0 ≤ ∏ w : {w : InfinitePlace F // w.IsReal},
        completionNormalizedAbsValue w.1 ((u : InfiniteAdeleRing F) w.1) :=
      Finset.prod_nonneg fun w _ ↦ by rw [completionNormalizedAbsValue_apply]; positivity
    have hnnC : 0 ≤ ∏ w : {w : InfinitePlace F // w.IsComplex},
        completionNormalizedAbsValue w.1 ((u : InfiniteAdeleRing F) w.1) :=
      Finset.prod_nonneg fun w _ ↦ by rw [completionNormalizedAbsValue_apply]; positivity
    have h1 : ((∏ w : InfinitePlace F,
        completionNormalizedAbsValue w ((u : InfiniteAdeleRing F) w) : ℝ) : ℂ) ^ (s - 1) =
        ((∏ w : {w : InfinitePlace F // w.IsReal},
          completionNormalizedAbsValue w.1 ((u : InfiniteAdeleRing F) w.1) : ℝ) : ℂ) ^ (s - 1) *
        ((∏ w : {w : InfinitePlace F // w.IsComplex},
          completionNormalizedAbsValue w.1 ((u : InfiniteAdeleRing F) w.1) : ℝ) : ℂ) ^ (s - 1) := by
      rw [prod_infinitePlace_split_arch, Complex.ofReal_mul]
      exact Complex.mul_cpow_ofReal_nonneg hnnR hnnC (s - 1)
    rw [h1]
    congr 1
    · exact finset_prod_cpow_ofReal_nonneg Finset.univ
        (fun w : {w : InfinitePlace F // w.IsReal} ↦
          completionNormalizedAbsValue w.1 ((u : InfiniteAdeleRing F) w.1))
        (fun w _ ↦ by rw [completionNormalizedAbsValue_apply]; positivity) (s - 1)
    · exact finset_prod_cpow_ofReal_nonneg Finset.univ
        (fun w : {w : InfinitePlace F // w.IsComplex} ↦
          completionNormalizedAbsValue w.1 ((u : InfiniteAdeleRing F) w.1))
        (fun w _ ↦ by rw [completionNormalizedAbsValue_apply]; positivity) (s - 1)
  rw [hnorm_uS, hcpow_split, hchar_split, prod_infinitePlace_split_arch]
  dsimp only [archZetaWeight]
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
    mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    let uw : ℝˣ := Units.mapContinuousMulEquiv (continuousMulEquivRealOfIsReal w.2)
      (ContinuousMulEquiv.piUnits u w.1)
    have hxw : x_u.1 w = (uw : ℝ) :=
      (continuousMulEquivRealOfIsReal_apply w.2 _).symm
    have huw_eq : ((u : InfiniteAdeleRing F) w.1) =
        (continuousMulEquivRealOfIsReal w.2).symm (uw : ℝ) :=
      ((continuousMulEquivRealOfIsReal w.2).symm_apply_apply _).symm
    have habs_w :
        completionNormalizedAbsValue w.1 ((u : InfiniteAdeleRing F) w.1) = |(uw : ℝ)| := by
      rw [completionNormalizedAbsValue_apply, InfinitePlace.IsReal.mult_eq_one w.2, pow_one,
        huw_eq, norm_continuousMulEquivRealOfIsReal_symm]
    have hχ_w : (χ.infiniteComponent w.1 (ContinuousMulEquiv.piUnits u w.1) : ℂ) =
        ((χ.realComponent w uw : ℂˣ) : ℂ) := by
      rw [SLocalUnitaryChar.realComponent_apply]
      congr 2
      exact ((Units.mapContinuousMulEquiv
        (continuousMulEquivRealOfIsReal w.2)).symm_apply_apply _).symm
    change archZetaRealWeight χ w s (x_u.1 w) = _
    rw [hχ_w, χ.realComponent_eq_realUnitsCharacter w, TauCeti.coe_realUnitsCharacter_apply,
      habs_w, ← hxw]
    dsimp only [archZetaRealWeight]
    have hxw_ne : x_u.1 w ≠ 0 := by rw [hxw]; exact uw.ne_zero
    have hx_ne : (‖x_u.1 w‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hxw_ne)
    rw [← Real.norm_eq_abs, show s + (χ.realImagShift w : ℂ) * I - 1 =
      (χ.realImagShift w : ℂ) * I + (s - 1) by ring,
      Complex.cpow_add _ _ hx_ne]
    ring
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    let uw : ℂˣ := Units.mapContinuousMulEquiv (continuousMulEquivComplexOfIsComplex w.2)
      (ContinuousMulEquiv.piUnits u w.1)
    have hxw : x_u.2 w = (uw : ℂ) :=
      (continuousMulEquivComplexOfIsComplex_apply w.2 _).symm
    have huw_eq : ((u : InfiniteAdeleRing F) w.1) =
        (continuousMulEquivComplexOfIsComplex w.2).symm (uw : ℂ) :=
      ((continuousMulEquivComplexOfIsComplex w.2).symm_apply_apply _).symm
    have habs_w :
        completionNormalizedAbsValue w.1 ((u : InfiniteAdeleRing F) w.1) = ‖(uw : ℂ)‖ ^ 2 := by
      rw [completionNormalizedAbsValue_apply, InfinitePlace.IsComplex.mult_eq_two w.2,
        huw_eq, norm_continuousMulEquivComplexOfIsComplex_symm]
    have hχ_w : (χ.infiniteComponent w.1 (ContinuousMulEquiv.piUnits u w.1) : ℂ) =
        ((χ.complexComponent w uw : ℂˣ) : ℂ) := by
      rw [SLocalUnitaryChar.complexComponent_apply]
      congr 2
      exact ((Units.mapContinuousMulEquiv
        (continuousMulEquivComplexOfIsComplex w.2)).symm_apply_apply _).symm
    change archZetaComplexWeight χ w s (x_u.2 w) = _
    rw [hχ_w, χ.complexComponent_eq_complexUnitsCharacter w,
      TauCeti.coe_complexUnitsCharacter_apply, habs_w, ← hxw]
    dsimp only [archZetaComplexWeight]
    have hx_pos : 0 < ‖x_u.2 w‖ := norm_pos_iff.mpr (hxw ▸ uw.ne_zero : x_u.2 w ≠ 0)
    have hx_ne : (‖x_u.2 w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    have hsq : ((‖x_u.2 w‖ ^ 2 : ℝ) : ℂ) ^ (s - 1) = (‖x_u.2 w‖ : ℂ) ^ (2 * s - 2) := by
      rw [sq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx_pos.le hx_pos.le (s - 1),
        ← Complex.cpow_add _ _ hx_ne]
      congr 1; ring
    rw [hsq,
      show 2 * (s + (χ.complexImagShift w : ℂ) * I) - 2 =
        (2 * (χ.complexImagShift w : ℂ) * I) + (2 * s - 2) by ring,
      Complex.cpow_add _ _ hx_ne]
    ring

/-- **Product factorization of `archProductZeta` on pure tensors** for `0 < s.re`:
`Z_{S_∞}(⊗ f_w, χ, s) =`
`∏_{w real} Z_ℝ(f_w, ε_w, s + i t_w) * ∏_{w complex} Z_ℂ(f_w, k_w, s + i t_w)`. -/
theorem archProductZeta_archPureTensor (χ : SLocalUnitaryChar F S_f)
    (fR : {w : InfinitePlace F // w.IsReal} → 𝓢(ℝ, ℂ))
    (fC : {w : InfinitePlace F // w.IsComplex} → 𝓢(ℂ, ℂ))
    {s : ℂ} (hs : 0 < s.re) :
    archProductZeta χ (archPureTensor fR fC) s =
      (∏ᶠ w : {w : InfinitePlace F // w.IsReal},
        realZetaIntegral (fR w) (χ.realParity w) (s + (χ.realImagShift w : ℂ) * I)) *
      ∏ᶠ w : {w : InfinitePlace F // w.IsComplex},
        complexZetaIntegral (fC w) (χ.complexAngularFreq w)
          (s + (χ.complexImagShift w : ℂ) * I) := by
  let gR : {w : InfinitePlace F // w.IsReal} → ℝ → ℂ := fun w t ↦
    fR w t * archZetaRealWeight χ w s t
  let gC : {w : InfinitePlace F // w.IsComplex} → ℂ → ℂ := fun w z ↦
    fC w z * archZetaComplexWeight χ w s z
  rw [archProductZeta_def, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  have hrew : (∫ x : mixedSpace F, archPureTensor fR fC x * archZetaWeight χ s x) =
      ∫ x : mixedSpace F,
        (∏ w : {w : InfinitePlace F // w.IsReal}, gR w (x.1 w)) *
          (∏ w : {w : InfinitePlace F // w.IsComplex}, gC w (x.2 w)) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [gR, gC, archZetaWeight]
    rw [archPureTensor_apply, finprod_eq_prod_of_fintype,
      finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
      mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [hrew, Measure.volume_eq_prod,
    integral_prod_mul (fun x₁ : {w : InfinitePlace F // w.IsReal} → ℝ ↦
      ∏ w, gR w (x₁ w)) (fun x₂ : {w : InfinitePlace F // w.IsComplex} → ℂ ↦
      ∏ w, gC w (x₂ w)),
    integral_fintype_prod_volume_eq_prod gR, integral_fintype_prod_volume_eq_prod gC]
  have h2pi : ((2 / Real.pi : ℝ) : ℂ) ^ InfinitePlace.nrComplexPlaces F =
      ∏ _w : {w : InfinitePlace F // w.IsComplex}, ((2 / Real.pi : ℝ) : ℂ) := by
    rw [Finset.prod_const, Finset.card_univ,
      show Fintype.card {w : InfinitePlace F // w.IsComplex} =
        InfinitePlace.nrComplexPlaces F from rfl]
  rw [h2pi, ← mul_assoc, mul_comm (∏ _w : {w : InfinitePlace F // w.IsComplex}, _),
    mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [realZetaIntegral_eq_full_integral _ _ (by simp [hs])]
    simp only [gR, archZetaRealWeight, mul_assoc]
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [complexZetaIntegral_def]
    simp only [gC, archZetaComplexWeight, mul_assoc]

/-- **Exact evaluation of `archProductZeta` on `archGaussian χ`**:
for `0 < s.re`, `Z_{S_∞}(archGaussian χ, χ, s) = L_{S_∞}(χ, s)`. -/
theorem archProductZeta_archGaussian (χ : SLocalUnitaryChar F S_f) {s : ℂ} (hs : 0 < s.re) :
    archProductZeta χ (archGaussian χ) s = archEulerFactor χ s := by
  rw [archGaussian, archProductZeta_archPureTensor χ _ _ hs, archEulerFactor_def]
  congr 1
  · refine finprod_congr fun w ↦ ?_
    by_cases hp : χ.realParity w = 0
    · simp only [hp, ↓reduceIte, realEulerFactor_zero]
      exact realZetaIntegral_gaussian_even (by simp [hs])
    · have hp1 : χ.realParity w = 1 := by
        have hlt := ZMod.val_lt (χ.realParity w)
        have hne : (χ.realParity w).val ≠ 0 := fun h0 ↦ hp ((ZMod.val_eq_zero _).mp h0)
        exact ZMod.val_injective 2 (by change (χ.realParity w).val = 1; omega)
      simp only [hp1, one_ne_zero, ↓reduceIte, realEulerFactor_one]
      exact realZetaIntegral_gaussian_odd (by simp [hs])
  · refine finprod_congr fun w ↦ ?_
    exact complexZetaIntegral_complexGaussian (χ.complexAngularFreq w) (by simp [hs])

end ArchZetaDef

end IdelicZeta
