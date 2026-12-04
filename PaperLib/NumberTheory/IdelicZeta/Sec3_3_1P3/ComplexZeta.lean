module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_1P3.ArchZeta

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Decay

/-!
# Complex Local Zeta Integrals, Euler Factors, and Functional Equations

This module develops Tate's local archimedean zeta theory for the complex place `ℂ` on the
canonical Mathlib Schwartz space `𝓢(ℂ, ℂ)`.

## Main declarations

- `complexEulerFactor`, `complexLocalEpsilon`, `complexLocalRho`, `complexFourierCLM`,
  `complexFourier`, `complexFourier_apply`, `complexFourier_complexFourier_apply`,
  `complexAngularAvg`, `complexZetaIntegral`, `complexZetaIntegral_eq_mellin_angularAvg`,
  `analyticOnNhd_complexZetaIntegral_re_pos`, `exists_strip_schwartz_complexZetaIntegral`,
  `complexGaussian`, `complexFourier_complexGaussian`, `complexZetaIntegral_complexGaussian`,
  `complexZetaIntegral_mul_fourier_eq`, `complexZetaIntegral_div_euler_eq_functional_eq`,
  `complexZetaIntegral_eq_rho_mul_fourier`, `complexZetaDivEuler`,
  `differentiable_complexZetaDivEuler`, `complexZetaDivEuler_eq_div_of_re_pos`,
  `complexZetaDivEuler_functional_eq`.
-/

public section

noncomputable section

open Filter Asymptotics Set Real Complex MeasureTheory SchwartzMap
open scoped Topology FourierTransform ContDiff RealInnerProductSpace LineDeriv

namespace IdelicZeta

/-! ### Part 2: Complex Place (`F_v = ℂ`) -/

/-- Local Euler factor at a complex place: `L_ℂ(k, s) = Γ_ℂ(s + |k| / 2)`. -/
def complexEulerFactor (k : ℤ) (s : ℂ) : ℂ := Complex.Gammaℂ (s + ((|k| : ℝ) : ℂ) / 2)

/-- Definitional unfolding of `complexEulerFactor`. -/
theorem complexEulerFactor_def (k : ℤ) (s : ℂ) :
    complexEulerFactor k s = Complex.Gammaℂ (s + ((|k| : ℝ) : ℂ) / 2) := by rfl

/-- At `k = 0`, `complexEulerFactor 0 s = Γ_ℂ(s)`. -/
@[simp] theorem complexEulerFactor_zero (s : ℂ) : complexEulerFactor 0 s = Complex.Gammaℂ s := by
  simp [complexEulerFactor]

/-- Negating the angular frequency leaves `complexEulerFactor` unchanged. -/
@[simp] theorem complexEulerFactor_neg (k : ℤ) (s : ℂ) :
    complexEulerFactor (-k) s = complexEulerFactor k s := by simp [complexEulerFactor]

/-- The complex Euler factor `complexEulerFactor k s` is nonzero for `0 < s.re`. -/
theorem complexEulerFactor_ne_zero_of_re_pos (k : ℤ) {s : ℂ} (hs : 0 < s.re) :
    complexEulerFactor k s ≠ 0 := by
  rw [complexEulerFactor_def, Complex.Gammaℂ_def]
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
  exact mul_ne_zero (mul_ne_zero two_ne_zero (by simp [Complex.cpow_eq_zero_iff, h2pi]))
    (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith [abs_nonneg (k : ℝ)]))

/-- The reciprocal of the complex Euler factor is entire on `ℂ`. -/
theorem differentiable_complexEulerFactor_inv (k : ℤ) :
    Differentiable ℂ (fun s ↦ (complexEulerFactor k s)⁻¹) :=
  Complex.differentiable_Gammaℂ_inv.comp (differentiable_id.add (differentiable_const _))

/-- Local epsilon factor (root number) at a complex place: `ε_ℂ(k) = i ^ |k|`. -/
def complexLocalEpsilon (k : ℤ) : ℂ := Complex.I ^ k.natAbs

/-- Definitional unfolding of `complexLocalEpsilon`. -/
theorem complexLocalEpsilon_def (k : ℤ) : complexLocalEpsilon k = Complex.I ^ k.natAbs := by rfl

/-- At `k = 0`, `complexLocalEpsilon 0 = 1`. -/
@[simp] theorem complexLocalEpsilon_zero : complexLocalEpsilon 0 = 1 := by
  simp [complexLocalEpsilon]

/-- Negating `k` preserves `complexLocalEpsilon`. -/
@[simp] theorem complexLocalEpsilon_neg (k : ℤ) :
    complexLocalEpsilon (-k) = complexLocalEpsilon k := by
  simp [complexLocalEpsilon]

/-- Multiplying `complexLocalEpsilon k` and `complexLocalEpsilon (-k)` yields `(-1) ^ k.natAbs`. -/
theorem complexLocalEpsilon_mul_neg (k : ℤ) :
    complexLocalEpsilon k * complexLocalEpsilon (-k) = (-1 : ℂ) ^ k.natAbs := by
  rw [complexLocalEpsilon_neg, complexLocalEpsilon, ← mul_pow, Complex.I_mul_I]

/-- Tate's local `ρ`-factor at a complex place:
`ρ_ℂ(k, s) = ε_ℂ(k) * L_ℂ(k, s) / L_ℂ(-k, 1 - s)`. -/
def complexLocalRho (k : ℤ) (s : ℂ) : ℂ :=
  complexLocalEpsilon k * (complexEulerFactor k s / complexEulerFactor (-k) (1 - s))

/-- Definitional unfolding of `complexLocalRho`. -/
theorem complexLocalRho_def (k : ℤ) (s : ℂ) :
    complexLocalRho k s =
      complexLocalEpsilon k * (complexEulerFactor k s / complexEulerFactor (-k) (1 - s)) := by rfl

/-- Involution identity for `complexLocalRho` where both Euler factors are nonzero. -/
theorem complexLocalRho_mul_one_sub (k : ℤ) {s : ℂ}
    (hs : complexEulerFactor k s ≠ 0) (hs' : complexEulerFactor (-k) (1 - s) ≠ 0) :
    complexLocalRho k s * complexLocalRho (-k) (1 - s) = (-1 : ℂ) ^ k.natAbs := by
  rw [complexLocalRho_def, complexLocalRho_def, neg_neg, sub_sub_cancel]
  field_simp; exact complexLocalEpsilon_mul_neg k

/-! #### Self-Dual Fourier Transform on `ℂ` -/

private def complexFourierDualEquiv : ℂ ≃L[ℝ] ℂ :=
  Complex.conjLIE.toContinuousLinearEquiv.trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero))

private lemma complexFourierDualEquiv_apply (w : ℂ) :
    complexFourierDualEquiv w = (2 : ℝ) • starRingEnd ℂ w := rfl

/-- The self-dual Fourier transform on `𝓢(ℂ, ℂ)` with respect to `ψ_ℂ(z) = exp (-4 π i Re z)` and
`d_ℂ z = 2 dx dy`, as a continuous `ℂ`-linear map. -/
def complexFourierCLM : 𝓢(ℂ, ℂ) →L[ℂ] 𝓢(ℂ, ℂ) :=
  (2 : ℂ) • (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ complexFourierDualEquiv).comp
    (SchwartzMap.fourierTransformCLM ℂ)

/-- The self-dual Fourier transform on `𝓢(ℂ, ℂ)` at the complex place. -/
def complexFourier (f : 𝓢(ℂ, ℂ)) : 𝓢(ℂ, ℂ) := complexFourierCLM f

/-- Relation between `complexFourier f` and Mathlib's Euclidean Fourier transform `𝓕 f` on `ℂ`. -/
theorem complexFourier_apply_eq_fourier (f : 𝓢(ℂ, ℂ)) (w : ℂ) :
    complexFourier f w = 2 * 𝓕 f (2 * starRingEnd ℂ w) := by
  simp only [complexFourier, complexFourierCLM, smul_apply, ContinuousLinearMap.comp_apply,
    SchwartzMap.fourierTransformCLM_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, complexFourierDualEquiv_apply, Complex.real_smul, Complex.ofReal_ofNat,
    smul_eq_mul]

/-- Integral representation of `complexFourier`:
`complexFourier f w = 2 * ∫ z : ℂ, exp (-4 π i Re (z * w)) * f z`. -/
theorem complexFourier_apply (f : 𝓢(ℂ, ℂ)) (w : ℂ) :
    complexFourier f w =
      2 * ∫ z : ℂ, Complex.exp (-4 * Real.pi * Complex.I * ((z * w).re : ℂ)) * f z := by
  rw [complexFourier_apply_eq_fourier, SchwartzMap.fourier_coe, Real.fourier_eq']
  congr 1; refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only
  have hinner : inner ℝ z (2 * starRingEnd ℂ w) = 2 * (z * w).re := by
    rw [Complex.inner]; simp only [mul_re, mul_im, conj_re, conj_im, re_ofNat, im_ofNat]; ring
  rw [hinner, smul_eq_mul]; congr 2; push_cast; ring

/-- Additivity of `complexFourier`. -/
@[simp] theorem complexFourier_add (f g : 𝓢(ℂ, ℂ)) :
    complexFourier (f + g) = complexFourier f + complexFourier g := complexFourierCLM.map_add f g

/-- Scaling linearity of `complexFourier`. -/
@[simp] theorem complexFourier_smul (c : ℂ) (f : 𝓢(ℂ, ℂ)) :
    complexFourier (c • f) = c • complexFourier f := complexFourierCLM.map_smul c f

/-- Self-duality / Fourier inversion for `complexFourier`: applying it twice reflects the input. -/
theorem complexFourier_complexFourier_apply (f : 𝓢(ℂ, ℂ)) (z : ℂ) :
    complexFourier (complexFourier f) z = f (-z) := by
  let Ff : ℂ → ℂ := ⇑(𝓕 f : 𝓢(ℂ, ℂ))
  have hfun : (complexFourier f : ℂ → ℂ) =
      fun w ↦ (2 : ℂ) • ((fun u ↦ Ff ((2 : ℝ) • u)) ∘ Complex.conjLIE) w := by
    ext w; rw [complexFourier_apply_eq_fourier]; simp [Ff, Complex.real_smul]
  rw [complexFourier_apply_eq_fourier, SchwartzMap.fourier_coe, hfun]
  have hsmul : 𝓕 (fun w ↦ (2 : ℂ) • ((fun u ↦ Ff ((2 : ℝ) • u)) ∘ Complex.conjLIE) w)
      (2 * starRingEnd ℂ z) =
      (2 : ℂ) • 𝓕 (((fun u ↦ Ff ((2 : ℝ) • u)) ∘ Complex.conjLIE)) (2 * starRingEnd ℂ z) := by
    rw [Real.fourier_eq, Real.fourier_eq, ← integral_smul]
    exact integral_congr_ae (.of_forall fun w ↦ by dsimp only; rw [smul_comm])
  rw [hsmul, Real.fourier_comp_linearIsometry,
    show Complex.conjLIE (2 * starRingEnd ℂ z) = (2 : ℝ) • z by
      simp [Complex.real_smul, map_mul, map_ofNat],
    TauCeti.fourier_comp_smul, Complex.finrank_real_complex,
    show ((2 : ℝ)⁻¹ • ((2 : ℝ) • z)) = z by rw [smul_smul]; norm_num]
  have hFF : 𝓕 Ff z = f (-z) := by
    have hinvF : 𝓕⁻ (𝓕 f) = f := FourierTransform.fourierInv_fourier_eq (E := 𝓢(ℂ, ℂ)) f
    have h1 := DFunLike.congr_fun hinvF (-z)
    rwa [SchwartzMap.fourierInv_apply_eq_fourier_neg, neg_neg, SchwartzMap.fourier_coe] at h1
  rw [hFF]; simp only [smul_eq_mul, Complex.real_smul]; norm_num; ring

private lemma complexFourier_comp_conj (f : 𝓢(ℂ, ℂ)) (w : ℂ) :
    complexFourier (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        Complex.conjLIE.toContinuousLinearEquiv f) w =
      complexFourier f (starRingEnd ℂ w) := by
  rw [complexFourier_apply_eq_fourier, complexFourier_apply_eq_fourier, SchwartzMap.fourier_coe,
    SchwartzMap.fourier_coe]
  have hfun : (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      Complex.conjLIE.toContinuousLinearEquiv f : ℂ → ℂ) = (f : ℂ → ℂ) ∘ Complex.conjLIE := rfl
  rw [hfun, Real.fourier_comp_linearIsometry]; congr 2; simp [map_mul, map_ofNat]

/-! #### Polar Radial Average in `𝓢(ℝ, ℂ)` and Complex Local Zeta Integral -/

private def complexRadialSlice (f : 𝓢(ℂ, ℂ)) (k : ℤ) (θ r : ℝ) : ℂ :=
  f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)

private lemma contDiff_complexRadialSlice (f : 𝓢(ℂ, ℂ)) (k : ℤ) (θ : ℝ) (N : ℕ) :
    ContDiff ℝ N (complexRadialSlice f k θ) := by
  have hL : ContDiff ℝ ∞ (fun r : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
    Complex.ofRealCLM.contDiff.mul contDiff_const
  exact (((f.smooth (⊤ : ℕ∞)).comp hL).mul contDiff_const).of_le (by simp)

private lemma complexRadialSlice_iteratedFDeriv (f : 𝓢(ℂ, ℂ)) (k : ℤ) (n : ℕ) (θ r : ℝ) :
    iteratedFDeriv ℝ n (complexRadialSlice f k θ) r =
      ContinuousMultilinearMap.mkPiRing ℝ (Fin n)
        (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
          iteratedFDeriv ℝ n (f : ℂ → ℂ) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            (fun _ ↦ Complex.exp ((θ : ℂ) * Complex.I))) := by
  let eθ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight eθ
  have hslice : complexRadialSlice f k θ =
      Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) • (f ∘ L) := by
    ext t; simp [complexRadialSlice, L, eθ, Complex.real_smul, mul_comm]
  rw [hslice, iteratedFDeriv_const_smul_apply
      (((f.smooth (⊤ : ℕ∞)).comp L.contDiff).contDiffAt.of_le (by simp)),
    L.iteratedFDeriv_comp_right (f.smooth (⊤ : ℕ∞)) r (by simp)]
  symm
  rw [← (iteratedFDeriv ℝ n (f : ℂ → ℂ) (L r)).compContinuousLinearMap (fun _ ↦ L)
    |>.mkPiRing_apply_one_eq_self]
  ext; simp [ContinuousMultilinearMap.mkPiRing_apply, eθ, L, smul_eq_mul, mul_comm]

private lemma norm_complexRadialSlice_iteratedFDeriv_le (f : 𝓢(ℂ, ℂ)) (k : ℤ) (n : ℕ) (θ r : ℝ) :
    ‖iteratedFDeriv ℝ n (complexRadialSlice f k θ) r‖ ≤
      ‖iteratedFDeriv ℝ n (f : ℂ → ℂ) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
  rw [complexRadialSlice_iteratedFDeriv, ContinuousMultilinearMap.norm_mkPiRing, norm_mul,
    show ‖Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 by
      rw [show (k : ℂ) * (θ : ℂ) * Complex.I = (((k * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (k * θ), one_mul]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans_eq (by simp [Complex.norm_exp_ofReal_mul_I])

private lemma continuous_complexRadialSlice_iteratedFDeriv (f : 𝓢(ℂ, ℂ)) (k : ℤ) (n : ℕ) (r : ℝ) :
    Continuous fun θ : ℝ ↦ iteratedFDeriv ℝ n (complexRadialSlice f k θ) r := by
  simp_rw [complexRadialSlice_iteratedFDeriv]
  refine (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin n) ℂ).continuous.comp
    ((by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).mul ?_)
  have h1 : Continuous fun θ : ℝ ↦
      iteratedFDeriv ℝ n (f : ℂ → ℂ) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
    ((f.smooth (⊤ : ℕ∞)).continuous_iteratedFDeriv (by simp)).comp (by fun_prop)
  exact ContinuousEval.continuous_eval.comp (h1.prodMk (continuous_pi fun _ ↦ by fun_prop))

/-- Angular Fourier average `r ↦ ∫_{-π}^{π} f(r e^{iθ}) e^{i k θ} dθ` in `𝓢(ℝ, ℂ)`. -/
def complexAngularAvg (f : 𝓢(ℂ, ℂ)) (k : ℤ) : 𝓢(ℝ, ℂ) where
  toFun r := ∫ θ in (-Real.pi)..Real.pi, complexRadialSlice f k θ r
  smooth' := contDiff_infty.2 fun N ↦ TauCeti.contDiff_intervalIntegral (μ := volume)
    (bound := fun n _ ↦ SchwartzMap.seminorm ℝ 0 n f)
    (.of_forall fun θ ↦ contDiff_complexRadialSlice f k θ N)
    (fun n _ r ↦ (continuous_complexRadialSlice_iteratedFDeriv f k n r).aestronglyMeasurable)
    (fun _ _ ↦ intervalIntegrable_const)
    (fun n _ ↦ .of_forall fun θ r ↦ (norm_complexRadialSlice_iteratedFDeriv_le f k n θ r).trans
      (by simpa using f.le_seminorm ℝ 0 n ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))
  decay' m n := by
    refine ⟨2 * Real.pi * SchwartzMap.seminorm ℝ m n f, fun r ↦ ?_⟩
    have hderiv := congrFun (TauCeti.iteratedFDeriv_intervalIntegral (μ := volume)
      (a := -Real.pi) (b := Real.pi) (N := n) (bound := fun j _ ↦ SchwartzMap.seminorm ℝ 0 j f)
      (.of_forall fun θ ↦ contDiff_complexRadialSlice f k θ n)
      (fun j _ x ↦ (continuous_complexRadialSlice_iteratedFDeriv f k j x).aestronglyMeasurable)
      (fun _ _ ↦ intervalIntegrable_const)
      (fun j _ ↦ .of_forall fun θ x ↦ (norm_complexRadialSlice_iteratedFDeriv_le f k j θ x).trans
        (by simpa using f.le_seminorm ℝ 0 j ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))
      le_rfl) r
    rw [hderiv]
    have hpt : ∀ θ : ℝ, ‖r‖ ^ m * ‖iteratedFDeriv ℝ n (complexRadialSlice f k θ) r‖ ≤
        SchwartzMap.seminorm ℝ m n f := fun θ ↦ by
      have hnorm : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = ‖r‖ := by
        rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
      calc ‖r‖ ^ m * ‖iteratedFDeriv ℝ n (complexRadialSlice f k θ) r‖
          ≤ ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ m *
              ‖iteratedFDeriv ℝ n (f : ℂ → ℂ) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
            rw [hnorm]; exact mul_le_mul_of_nonneg_left
              (norm_complexRadialSlice_iteratedFDeriv_le f k n θ r) (by positivity)
        _ ≤ _ := f.le_seminorm ℝ m n _
    calc ‖r‖ ^ m * ‖∫ θ in (-Real.pi)..Real.pi, iteratedFDeriv ℝ n (complexRadialSlice f k θ) r‖
        ≤ ‖r‖ ^ m * ∫ θ in (-Real.pi)..Real.pi,
            ‖iteratedFDeriv ℝ n (complexRadialSlice f k θ) r‖ := mul_le_mul_of_nonneg_left
          (intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos]))
          (by positivity)
      _ = ∫ θ in (-Real.pi)..Real.pi,
            ‖r‖ ^ m * ‖iteratedFDeriv ℝ n (complexRadialSlice f k θ) r‖ := by
          rw [← intervalIntegral.integral_const_mul]
      _ ≤ ∫ _ in (-Real.pi)..Real.pi, SchwartzMap.seminorm ℝ m n f :=
          intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
            (((continuous_complexRadialSlice_iteratedFDeriv f k n r).norm.const_mul
              _).intervalIntegrable _ _) intervalIntegrable_const (fun θ _ ↦ hpt θ)
      _ = 2 * Real.pi * SchwartzMap.seminorm ℝ m n f := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Pointwise evaluation of `complexAngularAvg`. -/
theorem complexAngularAvg_apply (f : 𝓢(ℂ, ℂ)) (k : ℤ) (r : ℝ) :
    complexAngularAvg f k r = ∫ θ in (-Real.pi)..Real.pi,
      f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := by rfl

/-- By `2π`-periodicity, `complexAngularAvg f k r` also equals the integral over `[0, 2π]`. -/
theorem complexAngularAvg_apply_zero_two_pi (f : 𝓢(ℂ, ℂ)) (k : ℤ) (r : ℝ) :
    complexAngularAvg f k r = ∫ θ in (0 : ℝ)..(2 * Real.pi),
      f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := by
  have hper : Function.Periodic (fun θ : ℝ ↦ complexRadialSlice f k θ r) (2 * Real.pi) := fun θ ↦ by
    simp only [complexRadialSlice, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [show Complex.exp (((θ : ℂ) + 2 * (Real.pi : ℂ)) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) by
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one],
      show Complex.exp ((k : ℂ) * ((θ : ℂ) + 2 * (Real.pi : ℂ)) * Complex.I) =
          Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) by
        rw [mul_add, add_mul, Complex.exp_add,
          show (k : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
            by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]]
  have h := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
  exact h

/-- Local zeta integral at the complex place `F_v = ℂ` for `f : 𝓢(ℂ, ℂ)` and `k : ℤ`. -/
def complexZetaIntegral (f : 𝓢(ℂ, ℂ)) (k : ℤ) (s : ℂ) : ℂ :=
  ((2 / Real.pi : ℝ) : ℂ) *
    ∫ z : ℂ, f z * ((z / (‖z‖ : ℂ)) ^ k) * ((‖z‖ : ℂ) ^ (2 * s - 2))

/-- Definitional unfolding of `complexZetaIntegral`. -/
theorem complexZetaIntegral_def (f : 𝓢(ℂ, ℂ)) (k : ℤ) (s : ℂ) :
    complexZetaIntegral f k s =
      ((2 / Real.pi : ℝ) : ℂ) *
        ∫ z : ℂ, f z * ((z / (‖z‖ : ℂ)) ^ k) * ((‖z‖ : ℂ) ^ (2 * s - 2)) := by rfl

/-- Scaling linearity of `complexZetaIntegral`. -/
theorem complexZetaIntegral_smul (c : ℂ) (f : 𝓢(ℂ, ℂ)) (k : ℤ) (s : ℂ) :
    complexZetaIntegral (c • f) k s = c * complexZetaIntegral f k s := by
  rw [complexZetaIntegral_def, complexZetaIntegral_def]
  have h : (∫ z : ℂ, (c • f) z * ((z / (‖z‖ : ℂ)) ^ k) * ((‖z‖ : ℂ) ^ (2 * s - 2))) =
      c * ∫ z : ℂ, f z * ((z / (‖z‖ : ℂ)) ^ k) * ((‖z‖ : ℂ) ^ (2 * s - 2)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ ↦ by simp only [smul_apply, smul_eq_mul]; ring)
  rw [h]; ring

/-- Double `complexFourier` reflects `complexZetaIntegral` by `(-1) ^ k.natAbs`. -/
theorem complexZetaIntegral_complexFourier_complexFourier (f : 𝓢(ℂ, ℂ)) (k : ℤ) (s : ℂ) :
    complexZetaIntegral (complexFourier (complexFourier f)) k s =
      (-1 : ℂ) ^ k.natAbs * complexZetaIntegral f k s := by
  rw [complexZetaIntegral_def, complexZetaIntegral_def]
  have hneg1 : (-1 : ℂ) ^ k = (-1 : ℂ) ^ k.natAbs := by
    rcases Int.natAbs_eq k with h | h
    · conv_lhs => rw [h]; rw [zpow_natCast]
    · conv_lhs => rw [h]; rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
  have h1 : (∫ z : ℂ, complexFourier (complexFourier f) z * ((z / (‖z‖ : ℂ)) ^ k) *
      ((‖z‖ : ℂ) ^ (2 * s - 2))) =
      (-1 : ℂ) ^ k.natAbs *
        ∫ z : ℂ, f z * ((z / (‖z‖ : ℂ)) ^ k) * ((‖z‖ : ℂ) ^ (2 * s - 2)) := by
    rw [← integral_neg_eq_self
      (fun z : ℂ ↦ f z * ((z / (‖z‖ : ℂ)) ^ k) * ((‖z‖ : ℂ) ^ (2 * s - 2))) volume,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only
    rw [complexFourier_complexFourier_apply, norm_neg, neg_div,
      neg_eq_neg_one_mul (z / (‖z‖ : ℂ)), mul_zpow, hneg1]
    have hsq : (-1 : ℂ) ^ k.natAbs * (-1 : ℂ) ^ k.natAbs = 1 := by rw [← mul_pow]; norm_num
    linear_combination -(f (-z) * (z / (‖z‖ : ℂ)) ^ k * (‖z‖ : ℂ) ^ (2 * s - 2)) * hsq
  rw [h1]; ring

private lemma continuous_complex_polarCoord_symm : Continuous Complex.polarCoord.symm :=
  Complex.equivRealProdCLM.symm.continuous.comp continuous_polarCoord_symm

private lemma integrableOn_polar_complexZetaIntegrand (f : 𝓢(ℂ, ℂ)) (k : ℤ) {s : ℂ}
    (hs : 0 < s.re) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦
        (p.1 : ℝ) • (f (Complex.polarCoord.symm p) *
          ((Complex.polarCoord.symm p / (‖Complex.polarCoord.symm p‖ : ℂ)) ^ k) *
          ((‖Complex.polarCoord.symm p‖ : ℂ) ^ (2 * s - 2))))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
  let m : ℕ := ⌈2 * s.re + 1⌉₊
  have hm : 2 * s.re + 1 ≤ (m : ℝ) := Nat.le_ceil _
  let M : ℝ := max (SchwartzMap.seminorm ℝ 0 0 f) (SchwartzMap.seminorm ℝ m 0 f)
  let radBound : ℝ → ℝ := fun r ↦
    if r ≤ 1 then M * r ^ (2 * s.re - 1) else M * r ^ (2 * s.re - 1 - m)
  have hrad_int : IntegrableOn radBound (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
    have h1 : IntegrableOn (fun r : ℝ ↦ M * r ^ (2 * s.re - 1)) (Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul M
    have h2 : IntegrableOn (fun r : ℝ ↦ M * r ^ (2 * s.re - 1 - m)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul M
    exact ⟨h1.congr_fun (fun r hr ↦ by simp [radBound, hr.2]) measurableSet_Ioc,
      h2.congr_fun (fun r (hr : 1 < r) ↦ by simp [radBound, not_le.2 hr]) measurableSet_Ioi⟩
  have hprod_int : IntegrableOn (fun p : ℝ × ℝ ↦ radBound p.1 * (1 : ℝ))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hrad_int.mul_prod (integrableOn_const (by simp))
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ ↦
        (p.1 : ℝ) • (f (Complex.polarCoord.symm p) *
          ((Complex.polarCoord.symm p / (‖Complex.polarCoord.symm p‖ : ℂ)) ^ k) *
          ((‖Complex.polarCoord.symm p‖ : ℂ) ^ (2 * s - 2))))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    have hpol : ContinuousOn Complex.polarCoord.symm (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) :=
      continuous_complex_polarCoord_symm.continuousOn
    have hne : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (‖Complex.polarCoord.symm p‖ : ℂ) ≠ 0 := fun p hp ↦ by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]; exact Complex.ofReal_ne_zero.2 hp.1.ne'
    refine ContinuousOn.smul continuousOn_fst (((f.continuous.comp_continuousOn hpol).mul
      ((hpol.div (Complex.continuous_ofReal.comp_continuousOn hpol.norm) hne).zpow₀ k
        (fun p hp ↦ Or.inl (div_ne_zero (fun h0 ↦ hne p hp (by simp [h0])) (hne p hp))))).mul
      (continuousOn_of_forall_continuousAt fun p hp ↦ ContinuousAt.comp
        (g := fun a : ℝ ↦ (a : ℂ) ^ (2 * s - 2))
        (f := fun q : ℝ × ℝ ↦ ‖Complex.polarCoord.symm q‖)
        (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]; exact hp.1.ne')))
        (continuous_norm.comp continuous_complex_polarCoord_symm).continuousAt))
  refine hprod_int.mono' (hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioo)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
  have hr : 0 < p.1 := hp.1
  have hnorm_p : ‖Complex.polarCoord.symm p‖ = p.1 := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
  have hang : ‖(Complex.polarCoord.symm p / (‖Complex.polarCoord.symm p‖ : ℂ)) ^ k‖ = 1 := by
    rw [norm_zpow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (by rw [hnorm_p]; exact hr.ne'), one_zpow]
  rw [norm_smul, norm_mul, norm_mul, hang, mul_one, hnorm_p, Real.norm_of_nonneg hr.le,
    Complex.norm_cpow_eq_rpow_re_of_pos hr, mul_one, show (2 * s - 2).re = 2 * s.re - 2 by simp]
  have hpow : p.1 * p.1 ^ (2 * s.re - 2) = p.1 ^ (2 * s.re - 1) := by
    have h1 := (Real.rpow_add hr 1 (2 * s.re - 2)).symm
    rw [Real.rpow_one] at h1; rw [h1]; congr 1; ring
  rw [show p.1 * (‖f (Complex.polarCoord.symm p)‖ * p.1 ^ (2 * s.re - 2)) =
    ‖f (Complex.polarCoord.symm p)‖ * p.1 ^ (2 * s.re - 1) by
    linear_combination ‖f (Complex.polarCoord.symm p)‖ * hpow]
  by_cases hle : p.1 ≤ 1
  · simp only [radBound, hle, ↓reduceIte]
    exact mul_le_mul_of_nonneg_right ((f.norm_le_seminorm ℝ _).trans (le_max_left _ _))
      (Real.rpow_nonneg hr.le _)
  · simp only [radBound, hle, ↓reduceIte]
    have hsem : p.1 ^ m * ‖f (Complex.polarCoord.symm p)‖ ≤ M := by
      have := f.le_seminorm ℝ m 0 (Complex.polarCoord.symm p)
      rw [hnorm_p, norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_right _ _)
    rw [show p.1 ^ (2 * s.re - 1) = p.1 ^ m * p.1 ^ (2 * s.re - 1 - m) by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr]; congr 1; ring, ← mul_assoc, mul_comm ‖f _‖]
    exact mul_le_mul_of_nonneg_right hsem (Real.rpow_nonneg hr.le _)

/-- For `f : 𝓢(ℂ, ℂ)` and `0 < s.re`, the complex local zeta integrand is integrable on `ℂ`. -/
theorem integrable_complexZetaIntegrand (f : 𝓢(ℂ, ℂ)) (k : ℤ) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun z : ℂ ↦ f z * ((z / (‖z‖ : ℂ)) ^ k) * ((‖z‖ : ℂ) ^ (2 * s - 2))) := by
  have hm_norm : Measurable (fun z : ℂ ↦ (‖z‖ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp continuous_norm.measurable
  refine ⟨((f.continuous.measurable.mul ((measurable_id.div hm_norm).pow_const k)).mul
    (hm_norm.pow_const (2 * s - 2))).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← Complex.lintegral_comp_polarCoord_symm]
  exact lt_of_eq_of_lt (setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    fun p hp ↦ by simp only [eNorm_smul, Real.eNorm_eq_ofReal hp.1.le, smul_eq_mul])
    (integrableOn_polar_complexZetaIntegrand f k hs).2

/-- Additivity of `complexZetaIntegral` in the Schwartz test function for `0 < s.re`. -/
theorem complexZetaIntegral_add (f g : 𝓢(ℂ, ℂ)) (k : ℤ) {s : ℂ} (hs : 0 < s.re) :
    complexZetaIntegral (f + g) k s = complexZetaIntegral f k s + complexZetaIntegral g k s := by
  rw [complexZetaIntegral_def, complexZetaIntegral_def, complexZetaIntegral_def, ← mul_add,
    ← integral_add (integrable_complexZetaIntegrand f k hs)
      (integrable_complexZetaIntegrand g k hs)]
  congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; simp only [add_apply]; ring)

/-- **Polar-coordinate Mellin reduction**: for `0 < s.re`, the complex local zeta integral equals
`(2 / π) * mellin (complexAngularAvg f k) (2 * s)`. -/
theorem complexZetaIntegral_eq_mellin_angularAvg (f : 𝓢(ℂ, ℂ)) (k : ℤ) {s : ℂ} (hs : 0 < s.re) :
    complexZetaIntegral f k s =
      ((2 / Real.pi : ℝ) : ℂ) * mellin (complexAngularAvg f k : ℝ → ℂ) (2 * s) := by
  rw [complexZetaIntegral_def]; congr 1
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    setIntegral_prod _ (integrableOn_polar_complexZetaIntegrand f k hs), mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    complexAngularAvg_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hpol : Complex.polarCoord.symm (r, θ) = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
  have hang : (Complex.polarCoord.symm (r, θ) / (‖Complex.polarCoord.symm (r, θ)‖ : ℂ)) ^ k =
      Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [hnorm, hpol, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne'),
      ← Complex.exp_int_mul]; congr 1; ring
  have hpow : (r : ℂ) * (r : ℂ) ^ (2 * s - 2) = (r : ℂ) ^ (2 * s - 1) := by
    have h1 := (Complex.cpow_add 1 (2 * s - 2) (Complex.ofReal_ne_zero.2 hr.ne')).symm
    rw [Complex.cpow_one] at h1; rw [h1]; congr 1; ring
  rw [hang, hnorm, hpol, Complex.real_smul]
  linear_combination (f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
    Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) * hpow

/-- The complex local zeta integral `complexZetaIntegral f k` is complex analytic on
`{s | 0 < s.re}`. -/
theorem analyticOnNhd_complexZetaIntegral_re_pos (f : 𝓢(ℂ, ℂ)) (k : ℤ) :
    AnalyticOnNhd ℂ (complexZetaIntegral f k) {s : ℂ | 0 < s.re} := fun s hs ↦ by
  have hev : complexZetaIntegral f k =ᶠ[𝓝 s]
      fun z ↦ ((2 / Real.pi : ℝ) : ℂ) * mellin (complexAngularAvg f k : ℝ → ℂ) (2 * z) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact complexZetaIntegral_eq_mellin_angularAvg f k hz
  have hre : 0 < (2 * s).re := by
    simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, Nat.ofNat_pos,
      mul_pos_iff_of_pos_left]
    exact hs
  exact (analyticAt_const.mul ((schwartz_analyticOnNhd_mellin (complexAngularAvg f k) (2 * s)
    hre).comp (analyticAt_const.mul analyticAt_id))).congr hev.symm

private lemma iteratedDeriv_comp_two_mul (m : ℕ) :
    ∀ {F : ℂ → ℂ} {s : ℂ}, AnalyticAt ℂ F (2 * s) →
      iteratedDeriv m (fun z ↦ F (2 * z)) s = (2 : ℂ) ^ m * iteratedDeriv m F (2 * s) := by
  induction m with
  | zero => intro _ _ _; simp
  | succ m ih =>
    intro F s hF
    have hderiv : deriv (fun z ↦ F (2 * z)) =ᶠ[𝓝 s] fun z ↦ (2 : ℂ) * deriv F (2 * z) := by
      have hopen : ∀ᶠ z in 𝓝 s, AnalyticAt ℂ F (2 * z) :=
        (continuous_const.mul continuous_id).continuousAt.eventually
          ((isOpen_analyticAt ℂ F).mem_nhds hF)
      filter_upwards [hopen] with z hz
      have hd : HasDerivAt (fun w : ℂ ↦ F (2 * w)) (deriv F (2 * z) * 2) z :=
        hz.differentiableAt.hasDerivAt.comp z (by simpa using (hasDerivAt_id' z).const_mul (2 : ℂ))
      rw [hd.deriv, mul_comm]
    rw [iteratedDeriv_succ', (hderiv.iteratedDeriv m).eq_of_nhds, iteratedDeriv_const_mul_field,
      ih hF.deriv, ← iteratedDeriv_succ', pow_succ']; ring

/-- **Uniform vertical Schwartz decay on strips** for the complex local zeta integral. -/
theorem exists_strip_schwartz_complexZetaIntegral (f : 𝓢(ℂ, ℂ)) (k : ℤ) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (m N : ℕ) :
    ∃ C ≥ 0, ∀ σ ∈ Icc a b, ∀ t : ℝ,
      (1 + |t|) ^ N * ‖iteratedDeriv m (complexZetaIntegral f k) (σ + t * I)‖ ≤ C := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_strip_schwartz_mellin (complexAngularAvg f k)
    (a := 2 * a) (b := 2 * b) (by linarith) (by linarith) m N
  refine ⟨(2 / Real.pi) * 2 ^ m * C₀, by positivity, fun σ hσ t ↦ ?_⟩
  have hσpos : 0 < σ := lt_of_lt_of_le ha hσ.1
  have hs : 0 < ((σ : ℂ) + (t : ℂ) * I).re := by simp [hσpos]
  have hev : complexZetaIntegral f k =ᶠ[𝓝 ((σ : ℂ) + (t : ℂ) * I)]
      fun z ↦ ((2 / Real.pi : ℝ) : ℂ) * mellin (complexAngularAvg f k : ℝ → ℂ) (2 * z) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact complexZetaIntegral_eq_mellin_angularAvg f k hz
  have han : AnalyticAt ℂ (mellin (complexAngularAvg f k : ℝ → ℂ)) (2 * ((σ : ℂ) + (t : ℂ) * I)) :=
    schwartz_analyticOnNhd_mellin (complexAngularAvg f k) _ (by simp [hσpos])
  rw [(hev.iteratedDeriv m).eq_of_nhds, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_two_mul m han,
    show 2 * ((σ : ℂ) + (t : ℂ) * I) = ((2 * σ : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I by
      push_cast; ring,
    norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg zero_le_two Real.pi_pos.le), Complex.norm_ofNat]
  have ht1 : |t| ≤ |2 * t| := by
    rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; linarith [abs_nonneg t]
  have ht : (1 + |t|) ^ N ≤ (1 + |2 * t|) ^ N := by gcongr
  calc (1 + |t|) ^ N * (2 / Real.pi * (2 ^ m *
        ‖iteratedDeriv m (mellin (complexAngularAvg f k : ℝ → ℂ))
          (((2 * σ : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I)‖))
      = 2 / Real.pi * 2 ^ m * ((1 + |t|) ^ N *
          ‖iteratedDeriv m (mellin (complexAngularAvg f k : ℝ → ℂ))
            (((2 * σ : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I)‖) := by ring
    _ ≤ 2 / Real.pi * 2 ^ m * ((1 + |2 * t|) ^ N *
          ‖iteratedDeriv m (mellin (complexAngularAvg f k : ℝ → ℂ))
            (((2 * σ : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I)‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (norm_nonneg _)) (by positivity)
    _ ≤ 2 / Real.pi * 2 ^ m * C₀ :=
        mul_le_mul_of_nonneg_left (hC₀ (2 * σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ (2 * t))
          (by positivity)

/-! #### Complex Gaussian Test Functions and Evaluations -/

private def complexGaussianBase : 𝓢(ℂ, ℂ) :=
  SchwartzMap.gaussian (V := ℂ) (b := (2 * Real.pi : ℂ)) (by simp [Real.pi_pos])

private def complexGaussianConjPow (n : ℕ) : 𝓢(ℂ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ (starRingEnd ℂ z) ^ n) complexGaussianBase

private def complexGaussianPow (n : ℕ) : 𝓢(ℂ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ z ^ n) complexGaussianBase

/-- Standard complex Gaussian `φ_k ∈ 𝓢(ℂ, ℂ)`: `conj(z)^|k| * exp(-2π‖z‖²)` for `0 ≤ k` and
`z^|k| * exp(-2π‖z‖²)` for `k < 0`. -/
def complexGaussian (k : ℤ) : 𝓢(ℂ, ℂ) :=
  if 0 ≤ k then complexGaussianConjPow k.natAbs else complexGaussianPow k.natAbs

/-- Pointwise evaluation of `complexGaussian k`. -/
theorem complexGaussian_apply (k : ℤ) (z : ℂ) :
    complexGaussian k z =
      (if 0 ≤ k then (starRingEnd ℂ z) ^ k.natAbs else z ^ k.natAbs) *
        Complex.exp (-2 * Real.pi * (‖z‖ : ℂ) ^ 2) := by
  have h1 : (fun w : ℂ ↦ (starRingEnd ℂ w) ^ k.natAbs).HasTemperateGrowth :=
    Complex.conjLIE.toContinuousLinearMap.hasTemperateGrowth.pow k.natAbs
  have h2 : (fun w : ℂ ↦ w ^ k.natAbs).HasTemperateGrowth :=
    (ContinuousLinearMap.id ℝ ℂ).hasTemperateGrowth.pow k.natAbs
  by_cases hk : 0 ≤ k <;>
    simp [complexGaussian, hk, complexGaussianConjPow, complexGaussianPow, complexGaussianBase,
      SchwartzMap.smulLeftCLM_apply_apply h1, SchwartzMap.smulLeftCLM_apply_apply h2, neg_mul]

private lemma complexFourier_complexGaussianBase :
    complexFourier complexGaussianBase = complexGaussianBase := by
  ext w
  have hfun : (complexGaussianBase : ℂ → ℂ) =
      fun z : ℂ ↦ Complex.exp (-(2 * Real.pi : ℂ) * (‖z‖ : ℂ) ^ 2) :=
    SchwartzMap.coe_gaussian (V := ℂ) (b := (2 * Real.pi : ℂ)) (by simp [Real.pi_pos])
  rw [complexFourier_apply_eq_fourier, SchwartzMap.fourier_coe, hfun,
    fourier_gaussian_innerProductSpace (b := (2 * Real.pi : ℂ)) (by simp [Real.pi_pos]),
    Complex.finrank_real_complex,
    show ‖2 * starRingEnd ℂ w‖ = 2 * ‖w‖ by rw [norm_mul, Complex.norm_ofNat, RCLike.norm_conj],
    show ((2 : ℕ) : ℂ) / 2 = 1 by norm_num, Complex.cpow_one]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [show -(Real.pi : ℂ) ^ 2 * ((2 : ℂ) * (‖w‖ : ℂ)) ^ 2 / (2 * (Real.pi : ℂ)) =
    -(2 * (Real.pi : ℂ)) * (‖w‖ : ℂ) ^ 2 by field_simp [hpi]]
  field_simp [hpi]

private lemma complexFourier_wirtinger_sub (f : 𝓢(ℂ, ℂ)) (w : ℂ) :
    complexFourier (∂_{(1 : ℂ)} f - Complex.I • ∂_{Complex.I} f) w =
      (4 * Real.pi * Complex.I * w) * complexFourier f w := by
  rw [complexFourier_apply_eq_fourier, complexFourier_apply_eq_fourier]
  have hlin : 𝓕 (∂_{(1 : ℂ)} f - Complex.I • ∂_{Complex.I} f) (2 * starRingEnd ℂ w) =
      𝓕 (∂_{(1 : ℂ)} f) (2 * starRingEnd ℂ w) -
        Complex.I * 𝓕 (∂_{Complex.I} f) (2 * starRingEnd ℂ w) := by
    rw [sub_eq_add_neg, FourierTransform.fourier_add, FourierTransform.fourier_neg,
      FourierTransform.fourier_smul]; simp [sub_eq_add_neg]
  rw [hlin, SchwartzMap.fourier_lineDerivOp_apply, SchwartzMap.fourier_lineDerivOp_apply,
    show inner ℝ (2 * starRingEnd ℂ w) (1 : ℂ) = 2 * w.re by rw [Complex.inner]; simp,
    show inner ℝ (2 * starRingEnd ℂ w) Complex.I = -2 * w.im by rw [Complex.inner]; simp]
  simp only [smul_eq_mul]
  set Fw : ℂ := 𝓕 f (2 * starRingEnd ℂ w)
  conv_rhs => rw [(Complex.re_add_im w).symm]
  push_cast; ring_nf

private lemma wirtinger_sub_complexGaussianConjPow (n : ℕ) :
    ∂_{(1 : ℂ)} (complexGaussianConjPow n) - Complex.I • ∂_{Complex.I} (complexGaussianConjPow n) =
      (-4 * (Real.pi : ℂ)) • complexGaussianConjPow (n + 1) := by
  have htg : (fun w : ℂ ↦ (starRingEnd ℂ w) ^ n).HasTemperateGrowth :=
    Complex.conjLIE.toContinuousLinearMap.hasTemperateGrowth.pow n
  have htg1 : (fun w : ℂ ↦ (starRingEnd ℂ w) ^ (n + 1)).HasTemperateGrowth :=
    Complex.conjLIE.toContinuousLinearMap.hasTemperateGrowth.pow (n + 1)
  have hfun : (complexGaussianConjPow n : ℂ → ℂ) =
      (fun w : ℂ ↦ (starRingEnd ℂ w) ^ n) * (complexGaussianBase : ℂ → ℂ) := by
    ext w; simp [complexGaussianConjPow, SchwartzMap.smulLeftCLM_apply_apply htg]
  have hbase_fd : ∀ z : ℂ, HasFDerivAt (complexGaussianBase : ℂ → ℂ)
      ((complexGaussianBase z) •
        ((-(2 * (Real.pi : ℂ))) • (Complex.ofRealCLM.comp (2 • innerSL ℝ z)))) z := fun z ↦ by
    have hsqC : HasFDerivAt (fun w : ℂ ↦ -(2 * (Real.pi : ℂ)) * (‖w‖ : ℂ) ^ 2)
        ((-(2 * (Real.pi : ℂ))) • (Complex.ofRealCLM.comp (2 • innerSL ℝ z))) z := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_pow, smul_eq_mul]
        using (Complex.ofRealCLM.hasFDerivAt.comp z
          (hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_mul (-(2 * (Real.pi : ℂ)))
    have hg : (complexGaussianBase : ℂ → ℂ) =
        fun w : ℂ ↦ Complex.exp (-(2 * (Real.pi : ℂ)) * (‖w‖ : ℂ) ^ 2) :=
      SchwartzMap.coe_gaussian (V := ℂ) (b := (2 * Real.pi : ℂ)) (by simp [Real.pi_pos])
    rw [hg]; exact hsqC.cexp
  have hd : ∀ z v : ℂ, fderiv ℝ (complexGaussianConjPow n : ℂ → ℂ) z v =
      (n : ℂ) * (starRingEnd ℂ z) ^ (n - 1) * starRingEnd ℂ v * complexGaussianBase z +
        (starRingEnd ℂ z) ^ n * (-4 * (Real.pi : ℂ) * (inner ℝ z v : ℂ)) *
          complexGaussianBase z := fun z v ↦ by
    have hbase : HasFDerivAt (fun w : ℂ ↦ starRingEnd ℂ w) (Complex.conjCLE : ℂ →L[ℝ] ℂ) z :=
      Complex.conjCLE.hasFDerivAt
    have h1 : HasFDerivAt (fun w : ℂ ↦ (starRingEnd ℂ w) ^ n)
        (((n : ℂ) * (starRingEnd ℂ z) ^ (n - 1)) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z := by
      simpa only [nsmul_eq_mul] using hbase.pow n
    rw [hfun, (h1.mul (hbase_fd z)).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
    push_cast; ring
  ext z
  rw [sub_apply, smul_apply, smul_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, hd z 1, hd z Complex.I]
  simp only [complexGaussianConjPow, SchwartzMap.smulLeftCLM_apply_apply htg1, smul_eq_mul]
  rw [show inner ℝ z (1 : ℂ) = z.re by rw [Complex.inner]; simp,
    show inner ℝ z Complex.I = z.im by rw [Complex.inner]; simp]
  set Gz : ℂ := complexGaussianBase z
  simp only [map_one, Complex.conj_I, pow_succ]
  rw [show starRingEnd ℂ z = (z.re : ℂ) - (z.im : ℂ) * Complex.I by apply Complex.ext <;> simp]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma complexGaussianConjPow_zero : complexGaussianConjPow 0 = complexGaussianBase := by
  ext z; simp [complexGaussianConjPow]

private lemma complexGaussianPow_zero : complexGaussianPow 0 = complexGaussianBase := by
  ext z; simp [complexGaussianPow]

private lemma complexFourier_complexGaussianConjPow (n : ℕ) :
    complexFourier (complexGaussianConjPow n) = ((-Complex.I) ^ n) • complexGaussianPow n := by
  induction n with
  | zero =>
    rw [complexGaussianConjPow_zero, complexGaussianPow_zero, pow_zero, one_smul,
      complexFourier_complexGaussianBase]
  | succ n ih =>
    have hF := congrArg complexFourier (wirtinger_sub_complexGaussianConjPow n)
    rw [complexFourier_smul] at hF
    have htg : (fun w : ℂ ↦ w ^ n).HasTemperateGrowth :=
      (ContinuousLinearMap.id ℝ ℂ).hasTemperateGrowth.pow n
    have htg1 : (fun w : ℂ ↦ w ^ (n + 1)).HasTemperateGrowth :=
      (ContinuousLinearMap.id ℝ ℂ).hasTemperateGrowth.pow (n + 1)
    ext w
    have hw := DFunLike.congr_fun hF w
    rw [complexFourier_wirtinger_sub, ih] at hw
    simp only [smul_apply, smul_eq_mul, complexGaussianPow,
      SchwartzMap.smulLeftCLM_apply_apply htg, SchwartzMap.smulLeftCLM_apply_apply htg1] at hw ⊢
    apply mul_left_cancel₀ (show (-4 * (Real.pi : ℂ)) ≠ 0 by simp [Real.pi_ne_zero])
    rw [← hw, pow_succ, pow_succ]; ring

/-- The complex Fourier transform sends `complexGaussian k` to
`(-I) ^ |k| • complexGaussian (-k)`. -/
theorem complexFourier_complexGaussian (k : ℤ) :
    complexFourier (complexGaussian k) = ((-Complex.I) ^ k.natAbs) • complexGaussian (-k) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hpos : 0 ≤ -k := by linarith
    simp only [complexGaussian, not_le.2 hk, ↓reduceIte, hpos, Int.natAbs_neg]
    have htg1 : (fun w : ℂ ↦ (starRingEnd ℂ w) ^ k.natAbs).HasTemperateGrowth :=
      Complex.conjLIE.toContinuousLinearMap.hasTemperateGrowth.pow k.natAbs
    have htg2 : (fun w : ℂ ↦ w ^ k.natAbs).HasTemperateGrowth :=
      (ContinuousLinearMap.id ℝ ℂ).hasTemperateGrowth.pow k.natAbs
    have hconj : complexGaussianPow k.natAbs =
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ Complex.conjLIE.toContinuousLinearEquiv
          (complexGaussianConjPow k.natAbs) := by
      ext z; simp [complexGaussianPow, complexGaussianConjPow, complexGaussianBase,
        SchwartzMap.smulLeftCLM_apply_apply htg1, SchwartzMap.smulLeftCLM_apply_apply htg2]
    ext w
    rw [hconj, complexFourier_comp_conj, complexFourier_complexGaussianConjPow]
    simp [complexGaussianPow, complexGaussianConjPow, complexGaussianBase,
      SchwartzMap.smulLeftCLM_apply_apply htg1, SchwartzMap.smulLeftCLM_apply_apply htg2]
  · simp only [complexGaussian, le_refl, neg_zero, ↓reduceIte, Int.natAbs_zero, pow_zero, one_smul]
    rw [complexGaussianConjPow_zero, complexFourier_complexGaussianBase]
  · have hneg : ¬ 0 ≤ -k := by linarith
    simp only [complexGaussian, hk.le, hneg, ↓reduceIte, Int.natAbs_neg]
    exact complexFourier_complexGaussianConjPow k.natAbs

/-- Evaluation of `complexZetaIntegral` on `complexGaussian k` gives `complexEulerFactor k s`
for `0 < s.re`. -/
theorem complexZetaIntegral_complexGaussian (k : ℤ) {s : ℂ} (hs : 0 < s.re) :
    complexZetaIntegral (complexGaussian k) k s = complexEulerFactor k s := by
  rw [complexZetaIntegral_eq_mellin_angularAvg (complexGaussian k) k hs]
  have hrad : ∀ r : ℝ, 0 < r →
      complexAngularAvg (complexGaussian k) k r =
        (2 * Real.pi : ℂ) * ((r : ℂ) ^ k.natAbs * Complex.exp (-2 * Real.pi * (r : ℂ) ^ 2)) := by
    intro r hr; rw [complexAngularAvg_apply]
    have hconst : ∀ θ : ℝ,
        complexGaussian k ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
        (r : ℂ) ^ k.natAbs * Complex.exp (-2 * Real.pi * (r : ℂ) ^ 2) := fun θ ↦ by
      rw [complexGaussian_apply, show ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]]
      by_cases hk : 0 ≤ k
      · simp only [hk, ↓reduceIte, map_mul, Complex.conj_ofReal, mul_pow,
          show starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) =
            Complex.exp (-((θ : ℂ) * Complex.I)) by rw [← Complex.exp_conj]; simp,
          ← Complex.exp_nat_mul]
        have hexp1 : Complex.exp ((k.natAbs : ℂ) * -((θ : ℂ) * Complex.I)) *
            Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) = 1 := by
          rw [← Complex.exp_add, show (k.natAbs : ℂ) = (k : ℂ) by
            rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hk],
            show (k : ℂ) * -((θ : ℂ) * Complex.I) + (k : ℂ) * (θ : ℂ) * Complex.I = 0 by ring,
            Complex.exp_zero]
        linear_combination ((r : ℂ) ^ k.natAbs * Complex.exp (-2 * Real.pi * (r : ℂ) ^ 2)) * hexp1
      · simp only [hk, ↓reduceIte, mul_pow, ← Complex.exp_nat_mul]
        have hexp1 : Complex.exp ((k.natAbs : ℂ) * ((θ : ℂ) * Complex.I)) *
            Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) = 1 := by
          rw [← Complex.exp_add, show (k.natAbs : ℂ) = -(k : ℂ) by
            rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (le_of_not_ge hk), Int.cast_neg],
            show -(k : ℂ) * ((θ : ℂ) * Complex.I) + (k : ℂ) * (θ : ℂ) * Complex.I = 0 by ring,
            Complex.exp_zero]
        linear_combination ((r : ℂ) ^ k.natAbs * Complex.exp (-2 * Real.pi * (r : ℂ) ^ 2)) * hexp1
    simp_rw [hconst]; rw [intervalIntegral.integral_const, Complex.real_smul]; push_cast; ring
  have hm1 : mellin (complexAngularAvg (complexGaussian k) k : ℝ → ℂ) (2 * s) =
      (2 * Real.pi : ℂ) *
        mellin (fun r : ℝ ↦ Complex.exp (-((2 * Real.pi : ℝ) : ℂ) * (r : ℂ) ^ 2))
          (2 * s + (k.natAbs : ℂ)) := by
    rw [mellin, mellin, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [hrad r hr, smul_eq_mul, smul_eq_mul]
    have hpow : (r : ℂ) ^ (2 * s - 1) * (r : ℂ) ^ k.natAbs =
        (r : ℂ) ^ (2 * s + (k.natAbs : ℂ) - 1) := by
      rw [← Complex.cpow_natCast (r : ℂ) k.natAbs,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hr.ne')]; congr 1; ring
    have hexp_eq : Complex.exp (-((2 * Real.pi : ℝ) : ℂ) * (r : ℂ) ^ 2) =
        Complex.exp (-2 * Real.pi * (r : ℂ) ^ 2) := by push_cast; ring_nf
    rw [hexp_eq]
    linear_combination (2 * (Real.pi : ℂ) * Complex.exp (-2 * Real.pi * (r : ℂ) ^ 2)) * hpow
  have h2s_re : 0 < (2 * s + (k.natAbs : ℂ)).re := by
    simp only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) k.natAbs]
  rw [hm1, mellin_exp_neg_const_sq Real.two_pi_pos h2s_re, complexEulerFactor_def,
    Complex.Gammaℂ_def]
  have habs : ((|k| : ℝ) : ℂ) = (k.natAbs : ℂ) := by
    have h1 : (|k| : ℝ) = (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast h1
  rw [habs, show -(2 * s + (k.natAbs : ℂ)) / 2 = -(s + (k.natAbs : ℂ) / 2) by ring,
    show (2 * s + (k.natAbs : ℂ)) / 2 = s + (k.natAbs : ℂ) / 2 by ring]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast; field_simp [hpi]

/-! #### Tate's Complex Local Functional Equation and Entire Continuation -/

private def complexRotLIE {z : ℂ} (hz : z ≠ 0) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  let u₀ : ℂ := z / (‖z‖ : ℂ)
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀, div_self (norm_ne_zero_iff.2 hz)]
  have hne : u₀ ≠ 0 := by intro h; rw [h, norm_zero] at hu₀; norm_num at hu₀
  { toFun := fun w ↦ u₀ * w, map_add' := fun _ _ ↦ mul_add _ _ _,
    map_smul' := fun r w ↦ by simp [Complex.real_smul]; ring,
    invFun := fun w ↦ u₀⁻¹ * w,
    left_inv := fun w ↦ by simp [← mul_assoc, inv_mul_cancel₀ hne],
    right_inv := fun w ↦ by simp [← mul_assoc, mul_inv_cancel₀ hne],
    norm_map' := fun w ↦ by change ‖u₀ * w‖ = ‖w‖; rw [norm_mul, hu₀, one_mul] }

private lemma mul_eq_norm_smul_complexRotLIE {z : ℂ} (hz : z ≠ 0) (u : ℂ) :
    z * u = ‖z‖ • complexRotLIE hz u := by
  change z * u = ‖z‖ • ((z / (‖z‖ : ℂ)) * u)
  rw [Complex.real_smul]; field_simp [Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)]

private lemma integral_comp_mul_left_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℂ → E} (z : ℂ) (hz : z ≠ 0) :
    ∫ u : ℂ, F (z * u) = ((‖z‖ ^ 2)⁻¹ : ℝ) • ∫ w : ℂ, F w := by
  simp_rw [mul_eq_norm_smul_complexRotLIE hz]
  rw [(complexRotLIE hz).measurePreserving.integral_comp
      (complexRotLIE hz).toHomeomorph.measurableEmbedding (fun v ↦ F (‖z‖ • v)),
    Measure.integral_comp_smul volume F ‖z‖, Complex.finrank_real_complex,
    abs_of_nonneg (inv_nonneg.2 (sq_nonneg ‖z‖))]

private lemma integrable_comp_mul_left_complex {F : ℂ → ℝ} {z : ℂ} (hz : z ≠ 0)
    (hF : Integrable F volume) : Integrable (fun u : ℂ ↦ F (z * u)) volume := by
  simp_rw [mul_eq_norm_smul_complexRotLIE hz]
  exact ((complexRotLIE hz).measurePreserving.integrable_comp_emb
    (complexRotLIE hz).toHomeomorph.measurableEmbedding).2 (hF.comp_smul (norm_ne_zero_iff.2 hz))

private lemma integral_mul_complexFourier_comp_mul (f g : 𝓢(ℂ, ℂ)) (u : ℂ) :
    ∫ z : ℂ, f z * complexFourier g (z * u) = ∫ w : ℂ, g w * complexFourier f (w * u) := by
  let K : ℂ → ℂ → ℂ := fun z w ↦
    2 * Complex.exp (-4 * Real.pi * Complex.I * ((z * w * u).re : ℂ)) * (f z * g w)
  have hint : Integrable (Function.uncurry K) (volume.prod volume) := by
    refine ((f.integrable.norm.mul_prod g.integrable.norm).const_mul 2).mono'
      (by fun_prop : Continuous (Function.uncurry K)).aestronglyMeasurable
      (.of_forall fun ⟨z, w⟩ ↦ ?_)
    have hexp : ‖Complex.exp (-4 * Real.pi * Complex.I * ((z * w * u).re : ℂ))‖ = 1 := by
      rw [show -4 * Real.pi * Complex.I * ((z * w * u).re : ℂ) =
          (((-4 * Real.pi * (z * w * u).re : ℝ) : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    change ‖2 * Complex.exp (-4 * Real.pi * Complex.I * ((z * w * u).re : ℂ)) * (f z * g w)‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_ofNat, hexp, mul_one, norm_mul]
  have h1 : ∀ z : ℂ, f z * complexFourier g (z * u) = ∫ w : ℂ, K z w := fun z ↦ by
    rw [complexFourier_apply, ← mul_assoc, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun w ↦ by
      dsimp only [K]; rw [show w * (z * u) = z * w * u by ring]; ring)
  have h2 : ∀ w : ℂ, g w * complexFourier f (w * u) = ∫ z : ℂ, K z w := fun w ↦ by
    rw [complexFourier_apply, ← mul_assoc, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z ↦ by
      dsimp only [K]; rw [show z * (w * u) = z * w * u by ring]; ring)
  simp_rw [h1, h2]; exact integral_integral_swap hint

private lemma complexZetaIntegral_mul_fourier_eq_pairing (f g : 𝓢(ℂ, ℂ)) (k : ℤ) {s : ℂ}
    (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    complexZetaIntegral f k s * complexZetaIntegral (complexFourier g) (-k) (1 - s) =
      ((2 / Real.pi : ℝ) : ℂ) ^ 2 *
        ∫ u : ℂ, ((u / (‖u‖ : ℂ)) ^ (-k)) * ((‖u‖ : ℂ) ^ (-2 * s)) *
          (∫ z : ℂ, f z * complexFourier g (z * u)) := by
  have hs' : 0 < (1 - s).re := by simp; linarith
  have hm_norm : Measurable (fun z : ℂ ↦ (‖z‖ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp continuous_norm.measurable
  have hχ'm : Measurable (fun z : ℂ ↦ (z / (‖z‖ : ℂ)) ^ (-k)) :=
    (measurable_id.div hm_norm).pow_const (-k)
  have hF_int : Integrable (fun z : ℂ ↦ f z * ((z / (‖z‖ : ℂ)) ^ k) *
      ((‖z‖ : ℂ) ^ ((2 : ℕ) * s - (2 : ℕ)))) volume := by
    simpa only [Nat.cast_ofNat] using integrable_complexZetaIntegrand f k hs₀
  have hG_int : Integrable (fun w : ℂ ↦ complexFourier g w * ((w / (‖w‖ : ℂ)) ^ (-k)) *
      ((‖w‖ : ℂ) ^ (-(2 : ℕ) * s))) volume := by
    simpa only [Nat.cast_ofNat, show -(2 : ℂ) * s = 2 * (1 - s) - 2 by ring] using
      integrable_complexZetaIntegrand (complexFourier g) (-k) hs'
  have hmain := tate_fubini_pairing (K := ℂ) (μ := volume) (d := 2)
    (compl_mem_ae_iff.2 (by simp : volume ({0} : Set ℂ) = 0))
    (fun z hz ↦ integral_comp_mul_left_complex z hz)
    (fun hz hH ↦ integrable_comp_mul_left_complex hz hH)
    f.continuous (complexFourier g).continuous hχ'm
    (fun z hz ↦ by simp [div_self (norm_ne_zero_iff.2 hz)])
    (fun z hz ↦ by simp [div_self (norm_ne_zero_iff.2 hz)])
    (fun z u hz _ ↦ by
      have hz' : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
      simp only [norm_mul, Complex.ofReal_mul, mul_div_mul_comm, mul_zpow, zpow_neg, mul_inv]
      rw [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero k (div_ne_zero hz hz')), one_mul])
    hF_int hG_int
  rw [complexZetaIntegral_def, complexZetaIntegral_def]
  have hmain' : (∫ z : ℂ, f z * ((z / (‖z‖ : ℂ)) ^ k) * ((‖z‖ : ℂ) ^ (2 * s - 2))) *
      (∫ w : ℂ, complexFourier g w * ((w / (‖w‖ : ℂ)) ^ (-k)) * ((‖w‖ : ℂ) ^ (2 * (1 - s) - 2))) =
      ∫ u : ℂ, ((u / (‖u‖ : ℂ)) ^ (-k)) * ((‖u‖ : ℂ) ^ (-2 * s)) *
        (∫ z : ℂ, f z * complexFourier g (z * u)) := by
    simpa only [Nat.cast_ofNat, show 2 * (1 - s) - 2 = -2 * s by ring] using hmain
  linear_combination ((2 / Real.pi : ℝ) : ℂ) ^ 2 * hmain'

/-- **Tate's Fubini pairing symmetry for the complex place**: on `0 < s.re < 1`,
`Z_ℂ(f, k, s) * Z_ℂ(complexFourier g, -k, 1 - s) =`
`Z_ℂ(g, k, s) * Z_ℂ(complexFourier f, -k, 1 - s)`. -/
theorem complexZetaIntegral_mul_fourier_eq (f g : 𝓢(ℂ, ℂ)) (k : ℤ) {s : ℂ}
    (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    complexZetaIntegral f k s * complexZetaIntegral (complexFourier g) (-k) (1 - s) =
      complexZetaIntegral g k s * complexZetaIntegral (complexFourier f) (-k) (1 - s) := by
  rw [complexZetaIntegral_mul_fourier_eq_pairing f g k hs₀ hs₁,
    complexZetaIntegral_mul_fourier_eq_pairing g f k hs₀ hs₁]
  congr 1; exact integral_congr_ae (.of_forall fun u ↦ by
    dsimp only; rw [integral_mul_complexFourier_comp_mul f g u])

/-- **Complex local functional equation**: for `f : 𝓢(ℂ, ℂ)`, `k : ℤ`, and `0 < s.re < 1`,
`Z_ℂ(f, k, s) / L_ℂ(k, s) = ε_ℂ(k) * (Z_ℂ(complexFourier f, -k, 1 - s) / L_ℂ(-k, 1 - s))`. -/
theorem complexZetaIntegral_div_euler_eq_functional_eq (f : 𝓢(ℂ, ℂ)) (k : ℤ) {s : ℂ}
    (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    complexZetaIntegral f k s / complexEulerFactor k s =
      complexLocalEpsilon k *
        (complexZetaIntegral (complexFourier f) (-k) (1 - s) /
          complexEulerFactor (-k) (1 - s)) := by
  have hs' : 0 < (1 - s).re := by simp; linarith
  have hLs := complexEulerFactor_ne_zero_of_re_pos k hs₀
  have hLs' := complexEulerFactor_ne_zero_of_re_pos (-k) hs'
  have hpair := complexZetaIntegral_mul_fourier_eq f (complexGaussian k) k hs₀ hs₁
  rw [complexFourier_complexGaussian, complexZetaIntegral_smul,
    complexZetaIntegral_complexGaussian k hs₀,
    complexZetaIntegral_complexGaussian (-k) hs'] at hpair
  rw [← mul_div_assoc, div_eq_div_iff hLs hLs', complexLocalEpsilon_def]
  have hI : Complex.I ^ k.natAbs * (-Complex.I) ^ k.natAbs = 1 := by
    rw [← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow]
  linear_combination Complex.I ^ k.natAbs * hpair -
    complexZetaIntegral f k s * complexEulerFactor (-k) (1 - s) * hI

/-- Tate's `ρ`-factor form of the complex local functional equation on `0 < s.re < 1`. -/
theorem complexZetaIntegral_eq_rho_mul_fourier (f : 𝓢(ℂ, ℂ)) (k : ℤ) {s : ℂ}
    (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    complexZetaIntegral f k s =
      complexLocalRho k s * complexZetaIntegral (complexFourier f) (-k) (1 - s) := by
  have hfe := complexZetaIntegral_div_euler_eq_functional_eq f k hs₀ hs₁
  rw [div_eq_iff (complexEulerFactor_ne_zero_of_re_pos k hs₀)] at hfe
  rw [hfe, complexLocalRho_def]; ring

/-- Entire normalized complex local zeta quotient `Z_ℂ(f, k, s) / L_ℂ(k, s)`, extended to all of
`ℂ` via the functional equation. -/
def complexZetaDivEuler (f : 𝓢(ℂ, ℂ)) (k : ℤ) (s : ℂ) : ℂ :=
  if 0 < s.re then complexZetaIntegral f k s / complexEulerFactor k s
  else complexLocalEpsilon k *
    (complexZetaIntegral (complexFourier f) (-k) (1 - s) / complexEulerFactor (-k) (1 - s))

/-- On `{s | 0 < s.re}`, `complexZetaDivEuler f k s` equals `Z_ℂ(f, k, s) / L_ℂ(k, s)`. -/
theorem complexZetaDivEuler_eq_div_of_re_pos (f : 𝓢(ℂ, ℂ)) (k : ℤ) {s : ℂ} (hs : 0 < s.re) :
    complexZetaDivEuler f k s = complexZetaIntegral f k s / complexEulerFactor k s := by
  simp [complexZetaDivEuler, hs]

/-- On `{s | s.re < 1}`, `complexZetaDivEuler f k s` equals the reflected functional-equation
branch. -/
theorem complexZetaDivEuler_eq_reflected_of_re_lt_one (f : 𝓢(ℂ, ℂ)) (k : ℤ) {s : ℂ}
    (hs : s.re < 1) :
    complexZetaDivEuler f k s =
      complexLocalEpsilon k *
        (complexZetaIntegral (complexFourier f) (-k) (1 - s) /
          complexEulerFactor (-k) (1 - s)) := by
  by_cases h0 : 0 < s.re
  · rw [complexZetaDivEuler_eq_div_of_re_pos f k h0]
    exact complexZetaIntegral_div_euler_eq_functional_eq f k h0 hs
  · simp [complexZetaDivEuler, h0]

/-- **Entire continuation of `Z_ℂ(f, k, s) / L_ℂ(k, s)`**: `complexZetaDivEuler f k` is entire. -/
theorem differentiable_complexZetaDivEuler (f : 𝓢(ℂ, ℂ)) (k : ℤ) :
    Differentiable ℂ (complexZetaDivEuler f k) := by
  unfold complexZetaDivEuler
  exact differentiable_piecewise_re_pos
    (fun s hs ↦ by
      simpa only [div_eq_mul_inv] using
        (analyticOnNhd_complexZetaIntegral_re_pos f k s hs).differentiableAt.mul
          (differentiable_complexEulerFactor_inv k s))
    (fun s hs ↦ by
      simpa only [div_eq_mul_inv] using
        (analyticOnNhd_complexZetaIntegral_re_pos (complexFourier f) (-k) s hs).differentiableAt.mul
          (differentiable_complexEulerFactor_inv (-k) s))
    fun z hz₀ hz₁ ↦ complexZetaIntegral_div_euler_eq_functional_eq f k hz₀ hz₁

/-- `complexZetaDivEuler f k` is analytic on all of `ℂ`. -/
theorem analyticOnNhd_complexZetaDivEuler (f : 𝓢(ℂ, ℂ)) (k : ℤ) :
    AnalyticOnNhd ℂ (complexZetaDivEuler f k) Set.univ :=
  (differentiable_complexZetaDivEuler f k).differentiableOn.analyticOnNhd isOpen_univ

/-- **Global functional equation on all of `ℂ`** for the entire normalized complex zeta quotient. -/
theorem complexZetaDivEuler_functional_eq (f : 𝓢(ℂ, ℂ)) (k : ℤ) (s : ℂ) :
    complexZetaDivEuler f k s =
      complexLocalEpsilon k * complexZetaDivEuler (complexFourier f) (-k) (1 - s) := by
  by_cases hs1 : s.re < 1
  · rw [complexZetaDivEuler_eq_reflected_of_re_lt_one f k hs1,
      complexZetaDivEuler_eq_div_of_re_pos (complexFourier f) (-k) (by simp; linarith)]
  · push Not at hs1
    rw [complexZetaDivEuler_eq_div_of_re_pos f k (lt_of_lt_of_le zero_lt_one hs1),
      complexZetaDivEuler_eq_reflected_of_re_lt_one (complexFourier f) (-k) (by simp; linarith),
      neg_neg, sub_sub_cancel, complexZetaIntegral_complexFourier_complexFourier]
    have hmul : complexLocalEpsilon k * (complexLocalEpsilon (-k) * (-1 : ℂ) ^ k.natAbs) = 1 := by
      rw [← mul_assoc, complexLocalEpsilon_mul_neg, ← mul_pow]; norm_num
    linear_combination -(complexZetaIntegral f k s / complexEulerFactor k s) * hmul

end IdelicZeta
