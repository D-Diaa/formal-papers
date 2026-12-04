module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.RhoFactor
public import PaperLib.NumberTheory.LFunctions.ComplexGammaFactor
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Complex.Wirtinger.Schwartz

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Complex Archimedean Local Zeta Integrals, Functional Equation, and Residues

Tate's local zeta theory at a complex archimedean place `ℂ` for Schwartz test functions
`f : 𝓢(ℂ, ℂ)` and angular weights `r : ℤ`:

* **Measure, Tate Fourier transforms, and Wirtinger operators**: `complexHaarAdd` (`2 • volume`),
  `complexTateFourier` / `complexTateFourierPlus` (kernels `e^{∓4πi Re(zw)}`), Fourier inversion at
  `0`, `wirtingerZCLM` / `wirtingerZBarCLM`, `complexLocalZeta`, and `complexLocalZetaMeromorphic`.
* **Wirtinger–Fourier intertwining & moment identities**: `complexTateFourier_wirtingerZCLM`,
  `complexTateFourier_wirtingerZBarCLM`, `integral_pow_mul_conj_pow_complexTateFourier`, and pole
  evaluations `complexLocalZeta_fourier_at_pole_nonneg` / `nonpos` (plus `complexTateFourierPlus`
  versions).
* **Integrability, holomorphy & functional equation**: `integrable_complexLocalZeta`,
  `differentiableOn_complexLocalZeta`, `analyticAt_complexLocalZeta_one_sub`,
  `complexLocalZeta_eq_rhoComplexFourier_mul_fourier`, and
  `complexLocalZeta_eq_rhoComplex_mul_fourierPlus`.
* **Residue factorization & continuous residue operators**:
  `meromorphicAt_complexLocalZetaMeromorphic`, `residue_complexLocalZetaMeromorphic_eq_mul`,
  `residue_complexLocalZetaMeromorphic_nonneg`, `residue_complexLocalZetaMeromorphic_nonpos`, and
  `complexLocalZetaResidueCLM : 𝓢(ℂ, ℂ) →L[ℂ] ℂ`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform LineDeriv Real SchwartzMap

namespace TauCeti.IdelicZeta

open PaperLib.IdelicZeta

/-! ### Self-dual Haar measure, Tate Fourier transforms, and Wirtinger operators -/

/-- Self-dual additive Haar measure `|dz ∧ dz̄| = 2 dx dy` on `ℂ`. -/
def complexHaarAdd : Measure ℂ := (2 : ℝ≥0∞) • volume

/-- Defining formula for `complexHaarAdd`. -/
theorem complexHaarAdd_def : complexHaarAdd = (2 : ℝ≥0∞) • volume := rfl

/-- `complexHaarAdd` is an `SFinite` measure on `ℂ`. -/
instance instSFinite_complexHaarAdd : SFinite complexHaarAdd := by
  unfold complexHaarAdd; infer_instance

/-- The `ℝ`-linear equivalence `w ↦ 2 * conj w` on `ℂ`. -/
def complexTwoConjCLE : ℂ ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)).trans Complex.conjCLE

@[simp]
theorem complexTwoConjCLE_apply (w : ℂ) : complexTwoConjCLE w = 2 * starRingEnd ℂ w := by
  simp [complexTwoConjCLE, Complex.real_smul, map_ofNat]

/-- Complex Tate Fourier transform `f ↦ (w ↦ 2 * (𝓕 f) (2 * conj w))` as a `ℂ`-CLM on `𝓢(ℂ, ℂ)`. -/
def complexTateFourierCLM : 𝓢(ℂ, ℂ) →L[ℂ] 𝓢(ℂ, ℂ) :=
  (2 : ℂ) • ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ complexTwoConjCLE).comp
    (SchwartzMap.fourierTransformCLM ℂ))

/-- Complex Tate Fourier transform on `𝓢(ℂ, ℂ)` with kernel `e^{-4πi Re(zw)}`. -/
def complexTateFourier (f : 𝓢(ℂ, ℂ)) : 𝓢(ℂ, ℂ) := complexTateFourierCLM f

/-- Defining relation `complexTateFourierCLM f = complexTateFourier f`. -/
theorem complexTateFourierCLM_apply (f : 𝓢(ℂ, ℂ)) :
    complexTateFourierCLM f = complexTateFourier f := rfl

/-- Defining pointwise formula for `complexTateFourier`. -/
theorem complexTateFourier_apply (f : 𝓢(ℂ, ℂ)) (w : ℂ) :
    complexTateFourier f w = 2 * (𝓕 f) (2 * starRingEnd ℂ w) := by
  simp [complexTateFourier, complexTateFourierCLM]

/-- Integral representation of `complexTateFourier` against `complexHaarAdd`:
`(complexTateFourier f) w = ∫ z, f z * exp (-4πi Re(z * w)) ∂complexHaarAdd`. -/
theorem complexTateFourier_apply_eq_integral (f : 𝓢(ℂ, ℂ)) (w : ℂ) :
    complexTateFourier f w =
      ∫ z : ℂ, f z * Complex.exp (-4 * Real.pi * Complex.I * ((z * w).re : ℂ))
        ∂complexHaarAdd := by
  rw [complexTateFourier_apply, SchwartzMap.fourier_coe, Real.fourier_eq, complexHaarAdd,
    integral_smul_measure, ENNReal.toReal_ofNat, Complex.real_smul, ← integral_const_mul]
  have hpt : ∀ z : ℂ, (2 : ℂ) * (Real.fourierChar (-inner ℝ z (2 * starRingEnd ℂ w)) • f z) =
      (2 : ℂ) * (f z * Complex.exp (-4 * Real.pi * Complex.I * ((z * w).re : ℂ))) := fun z ↦ by
    simp only [Real.fourierChar_apply, Circle.smul_def, smul_eq_mul, Complex.inner]
    have hre : (2 * starRingEnd ℂ w * starRingEnd ℂ z).re = 2 * (z * w).re := by
      rw [show 2 * starRingEnd ℂ w * starRingEnd ℂ z = ((2 : ℝ) : ℂ) * starRingEnd ℂ (z * w) by
        rw [map_mul]; push_cast; ring, Complex.re_ofReal_mul, Complex.conj_re]
    rw [hre]; push_cast; ring_nf
  simpa [integral_const_mul] using integral_congr_ae (μ := (volume : Measure ℂ)) (.of_forall hpt)

/-- Tate's `e^{+2πi Tr_{ℂ/ℝ}(zw)}` Fourier transform as a `ℂ`-CLM on `𝓢(ℂ, ℂ)`. -/
def complexTateFourierPlusCLM : 𝓢(ℂ, ℂ) →L[ℂ] 𝓢(ℂ, ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := ℂ)).toContinuousLinearEquiv).comp complexTateFourierCLM

/-- Complex Tate Fourier transform on `𝓢(ℂ, ℂ)` with Tate's `e^{+4πi Re(zw)}` kernel. -/
def complexTateFourierPlus (f : 𝓢(ℂ, ℂ)) : 𝓢(ℂ, ℂ) := complexTateFourierPlusCLM f

/-- Defining relation `complexTateFourierPlusCLM f = complexTateFourierPlus f`. -/
theorem complexTateFourierPlusCLM_apply (f : 𝓢(ℂ, ℂ)) :
    complexTateFourierPlusCLM f = complexTateFourierPlus f := rfl

/-- Defining pointwise relation `complexTateFourierPlus f w = complexTateFourier f (-w)`. -/
theorem complexTateFourierPlus_apply (f : 𝓢(ℂ, ℂ)) (w : ℂ) :
    complexTateFourierPlus f w = complexTateFourier f (-w) := rfl

/-- Integral representation of `complexTateFourierPlus` against `complexHaarAdd`. -/
theorem complexTateFourierPlus_apply_eq_integral (f : 𝓢(ℂ, ℂ)) (w : ℂ) :
    complexTateFourierPlus f w =
      ∫ z : ℂ, f z * Complex.exp (4 * Real.pi * Complex.I * ((z * w).re : ℂ))
        ∂complexHaarAdd := by
  rw [complexTateFourierPlus_apply, complexTateFourier_apply_eq_integral]
  exact integral_congr_ae (.of_forall fun z ↦ by simp only [mul_neg, neg_re, ofReal_neg]; ring_nf)

/-- Fourier inversion at the origin for `complexTateFourier`:
`∫ w, complexTateFourier f w ∂complexHaarAdd = f 0`. -/
theorem integral_complexTateFourier_eq_apply_zero (f : 𝓢(ℂ, ℂ)) :
    ∫ w : ℂ, complexTateFourier f w ∂complexHaarAdd = f 0 := by
  rw [complexHaarAdd, integral_smul_measure, ENNReal.toReal_ofNat, Complex.real_smul]
  have h1 : ∫ w : ℂ, complexTateFourier f w = 2 * ∫ w : ℂ, (𝓕 f) (2 * starRingEnd ℂ w) := by
    simp_rw [complexTateFourier_apply]; exact integral_const_mul 2 _
  have h2 : ∫ w : ℂ, (𝓕 f) (2 * starRingEnd ℂ w) = ∫ w : ℂ, (𝓕 f) ((2 : ℝ) • w) :=
    (integral_congr_ae (.of_forall fun w ↦ by simp [Complex.real_smul])).trans
      (Complex.conjLIE.measurePreserving.integral_comp
        Complex.conjLIE.toHomeomorph.measurableEmbedding (fun w : ℂ ↦ (𝓕 f) ((2 : ℝ) • w)))
  have hsmul := Measure.integral_comp_smul (volume : Measure ℂ) (fun w : ℂ ↦ (𝓕 f) w) (2 : ℝ)
  have hinv : ∫ w : ℂ, (𝓕 f) w = f 0 := by
    have h := congrArg (fun g : 𝓢(ℂ, ℂ) ↦ g 0)
      (FourierTransform.fourierInv_fourier_eq (E := 𝓢(ℂ, ℂ)) (F := 𝓢(ℂ, ℂ)) f)
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at h
    simpa [SchwartzMap.fourier_coe] using h
  rw [h1, h2, hsmul, Complex.finrank_real_complex, hinv, Complex.real_smul]; norm_num; ring

/-- Fourier inversion at the origin for `complexTateFourierPlus`. -/
theorem integral_complexTateFourierPlus_eq_apply_zero (f : 𝓢(ℂ, ℂ)) :
    ∫ w : ℂ, complexTateFourierPlus f w ∂complexHaarAdd = f 0 := by
  rw [show ∫ w : ℂ, complexTateFourierPlus f w ∂complexHaarAdd =
      ∫ w : ℂ, complexTateFourier f w ∂complexHaarAdd by
      rw [complexHaarAdd, integral_smul_measure, integral_smul_measure]; congr 1
      simpa [complexTateFourierPlus_apply] using
        MeasureTheory.integral_neg_eq_self (fun w : ℂ ↦ complexTateFourier f w) volume,
    integral_complexTateFourier_eq_apply_zero]

/-- Wirtinger derivative `∂_z = (1/2) (∂_1 - i ∂_i)` as a continuous `ℂ`-linear operator. -/
def wirtingerZCLM : 𝓢(ℂ, ℂ) →L[ℂ] 𝓢(ℂ, ℂ) :=
  (1 / 2 : ℂ) • (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℂ, ℂ) (1 : ℂ) -
    Complex.I • LineDeriv.lineDerivOpCLM ℂ 𝓢(ℂ, ℂ) Complex.I)

/-- Conjugate Wirtinger derivative `∂_{z̄} = (1/2) (∂_1 + i ∂_i)` as a `ℂ`-linear operator. -/
def wirtingerZBarCLM : 𝓢(ℂ, ℂ) →L[ℂ] 𝓢(ℂ, ℂ) :=
  (1 / 2 : ℂ) • (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℂ, ℂ) (1 : ℂ) +
    Complex.I • LineDeriv.lineDerivOpCLM ℂ 𝓢(ℂ, ℂ) Complex.I)

/-- Defining action of `wirtingerZCLM` in terms of directional derivatives. -/
theorem wirtingerZCLM_apply_eq (f : 𝓢(ℂ, ℂ)) :
    wirtingerZCLM f = (1 / 2 : ℂ) • (∂_{(1 : ℂ)} f - Complex.I • ∂_{Complex.I} f) := by
  simp [wirtingerZCLM]

/-- Defining action of `wirtingerZBarCLM` in terms of directional derivatives. -/
theorem wirtingerZBarCLM_apply_eq (f : 𝓢(ℂ, ℂ)) :
    wirtingerZBarCLM f = (1 / 2 : ℂ) • (∂_{(1 : ℂ)} f + Complex.I • ∂_{Complex.I} f) := by
  simp [wirtingerZBarCLM]

/-- `wirtingerZCLM` agrees with `SchwartzMap.wirtingerDerivCLM ℂ`. -/
theorem wirtingerZCLM_eq_wirtingerDerivCLM : wirtingerZCLM = SchwartzMap.wirtingerDerivCLM ℂ := by
  ext f z; rw [wirtingerZCLM_apply_eq, SchwartzMap.wirtingerDerivCLM_eq]
  simp only [smul_apply, sub_apply, add_apply, smul_eq_mul]; ring

/-- `wirtingerZBarCLM` agrees with `SchwartzMap.conjWirtingerDerivCLM ℂ`. -/
theorem wirtingerZBarCLM_eq_conjWirtingerDerivCLM :
    wirtingerZBarCLM = SchwartzMap.conjWirtingerDerivCLM ℂ := by
  ext f z; rw [wirtingerZBarCLM_apply_eq, SchwartzMap.conjWirtingerDerivCLM_eq]
  simp only [smul_apply, add_apply, smul_eq_mul]; ring

/-- Complex archimedean local zeta integral `Z(f, c_{r, s})`. -/
def complexLocalZeta (f : 𝓢(ℂ, ℂ)) (r : ℤ) (s : ℂ) : ℂ :=
  ∫ z : ℂ, f z * Complex.archimedeanChar (s - 1) r z ∂complexHaarAdd

/-- Defining formula for `complexLocalZeta`. -/
theorem complexLocalZeta_def (f : 𝓢(ℂ, ℂ)) (r : ℤ) (s : ℂ) :
    complexLocalZeta f r s =
      ∫ z : ℂ, f z * Complex.archimedeanChar (s - 1) r z ∂complexHaarAdd := rfl

/-- Meromorphic continuation `ρ_ℂ^𝓕(r, s) * Z(complexTateFourier f, -r, 1 - s)`. -/
def complexLocalZetaMeromorphic (f : 𝓢(ℂ, ℂ)) (r : ℤ) (s : ℂ) : ℂ :=
  rhoComplexFourier r s * complexLocalZeta (complexTateFourier f) (-r) (1 - s)

/-- Defining formula for `complexLocalZetaMeromorphic`. -/
theorem complexLocalZetaMeromorphic_def (f : 𝓢(ℂ, ℂ)) (r : ℤ) (s : ℂ) :
    complexLocalZetaMeromorphic f r s =
      rhoComplexFourier r s * complexLocalZeta (complexTateFourier f) (-r) (1 - s) := rfl

/-- Sign relation between `complexLocalZeta (complexTateFourierPlus f)` and
`complexLocalZeta (complexTateFourier f)`: they differ by `(-1)^|r|`. -/
theorem complexLocalZeta_fourierPlus_eq (f : 𝓢(ℂ, ℂ)) (r : ℤ) (s : ℂ) :
    complexLocalZeta (complexTateFourierPlus f) r s =
      (-1 : ℂ) ^ r.natAbs * complexLocalZeta (complexTateFourier f) r s := by
  have hchar : ∀ z : ℂ, Complex.archimedeanChar (s - 1) r (-z) =
      (-1 : ℂ) ^ r.natAbs * Complex.archimedeanChar (s - 1) r z := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; simp
    · rw [show -z = (-1 : ℂ) * z by ring, Complex.archimedeanChar_mul _ _ (by norm_num) hz,
        Complex.archimedeanChar_of_norm_eq_one _ _ (by simp)]
      congr 1
      cases Int.natAbs_eq r with
      | inl h => conv_lhs => rw [h]; rw [zpow_natCast]
      | inr h => conv_lhs => rw [h]; rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
  unfold complexLocalZeta
  rw [complexHaarAdd, integral_smul_measure, integral_smul_measure]
  have h1 : ∫ z : ℂ, complexTateFourierPlus f z * Complex.archimedeanChar (s - 1) r z =
      ∫ z : ℂ, complexTateFourier f z * Complex.archimedeanChar (s - 1) r (-z) := by
    simpa [complexTateFourierPlus_apply] using MeasureTheory.integral_neg_eq_self
      (fun z : ℂ ↦ complexTateFourier f z * Complex.archimedeanChar (s - 1) r (-z))
      (volume : Measure ℂ)
  have h2 : ∫ z : ℂ, complexTateFourier f z * Complex.archimedeanChar (s - 1) r (-z) =
      (-1 : ℂ) ^ r.natAbs *
        ∫ z : ℂ, complexTateFourier f z * Complex.archimedeanChar (s - 1) r z := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z ↦ by dsimp; rw [hchar]; ring)
  rw [h1, h2, Complex.real_smul, Complex.real_smul]; ring

/-- Equivalence of `complexLocalZetaMeromorphic` with Tate's `e^{+4πi Re(zw)}` convention. -/
theorem complexLocalZetaMeromorphic_eq_fourierPlus (f : 𝓢(ℂ, ℂ)) (r : ℤ) (s : ℂ) :
    complexLocalZetaMeromorphic f r s =
      rhoComplex r s * complexLocalZeta (complexTateFourierPlus f) (-r) (1 - s) := by
  rw [complexLocalZetaMeromorphic, complexLocalZeta_fourierPlus_eq, Int.natAbs_neg,
    rhoComplexFourier_eq_neg_one_pow_mul_rhoComplex]; ring

/-! ### Wirtinger–Fourier intertwining and moment identities -/

/-- Wirtinger–Fourier intertwining for `∂_z`:
`complexTateFourier (wirtingerZCLM f) w = (2πi * w) * complexTateFourier f w`. -/
theorem complexTateFourier_wirtingerZCLM (f : 𝓢(ℂ, ℂ)) (w : ℂ) :
    complexTateFourier (wirtingerZCLM f) w =
      (2 * Real.pi * Complex.I * w) * complexTateFourier f w := by
  rw [complexTateFourier_apply, wirtingerZCLM_eq_wirtingerDerivCLM,
    SchwartzMap.fourier_wirtingerDerivCLM_apply, complexTateFourier_apply]
  simp only [smul_eq_mul, map_mul, map_ofNat, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring

/-- Wirtinger–Fourier intertwining for `∂_{z̄}`:
`complexTateFourier (wirtingerZBarCLM f) w = (2πi * conj w) * complexTateFourier f w`. -/
theorem complexTateFourier_wirtingerZBarCLM (f : 𝓢(ℂ, ℂ)) (w : ℂ) :
    complexTateFourier (wirtingerZBarCLM f) w =
      (2 * Real.pi * Complex.I * starRingEnd ℂ w) * complexTateFourier f w := by
  rw [complexTateFourier_apply, wirtingerZBarCLM_eq_conjWirtingerDerivCLM,
    SchwartzMap.fourier_conjWirtingerDerivCLM_apply, complexTateFourier_apply]
  simp only [smul_eq_mul]; ring

/-- Wirtinger–Fourier intertwining for `∂_z` under `complexTateFourierPlus`. -/
theorem complexTateFourierPlus_wirtingerZCLM (f : 𝓢(ℂ, ℂ)) (w : ℂ) :
    complexTateFourierPlus (wirtingerZCLM f) w =
      -(2 * Real.pi * Complex.I * w) * complexTateFourierPlus f w := by
  rw [complexTateFourierPlus_apply, complexTateFourier_wirtingerZCLM, complexTateFourierPlus_apply]
  ring

/-- Wirtinger–Fourier intertwining for `∂_{z̄}` under `complexTateFourierPlus`. -/
theorem complexTateFourierPlus_wirtingerZBarCLM (f : 𝓢(ℂ, ℂ)) (w : ℂ) :
    complexTateFourierPlus (wirtingerZBarCLM f) w =
      -(2 * Real.pi * Complex.I * starRingEnd ℂ w) * complexTateFourierPlus f w := by
  rw [complexTateFourierPlus_apply, complexTateFourier_wirtingerZBarCLM,
    complexTateFourierPlus_apply, map_neg]; ring

/-- Iterated Wirtinger–Fourier intertwining for `∂_z^a`. -/
theorem complexTateFourier_wirtingerZCLM_pow (f : 𝓢(ℂ, ℂ)) (a : ℕ) (w : ℂ) :
    complexTateFourier ((wirtingerZCLM ^ a) f) w =
      (2 * Real.pi * Complex.I * w) ^ a * complexTateFourier f w := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      complexTateFourier_wirtingerZCLM, ih, pow_succ']; ring

/-- Iterated Wirtinger–Fourier intertwining for `∂_{z̄}^b`. -/
theorem complexTateFourier_wirtingerZBarCLM_pow (f : 𝓢(ℂ, ℂ)) (b : ℕ) (w : ℂ) :
    complexTateFourier ((wirtingerZBarCLM ^ b) f) w =
      (2 * Real.pi * Complex.I * starRingEnd ℂ w) ^ b * complexTateFourier f w := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      complexTateFourier_wirtingerZBarCLM, ih, pow_succ']; ring

/-- Moment identity for `complexTateFourier`:
`∫ w, w^a * (conj w)^b * complexTateFourier f w ∂complexHaarAdd =
  (2πi)^{-(a+b)} * (∂_z^a ∂_{z̄}^b f)(0)`. -/
theorem integral_pow_mul_conj_pow_complexTateFourier (f : 𝓢(ℂ, ℂ)) (a b : ℕ) :
    ∫ w : ℂ, w ^ a * (starRingEnd ℂ w) ^ b * complexTateFourier f w ∂complexHaarAdd =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ (a + b) *
        ((wirtingerZCLM ^ a) ((wirtingerZBarCLM ^ b) f)) 0 := by
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hpt : ∀ w : ℂ, w ^ a * (starRingEnd ℂ w) ^ b * complexTateFourier f w =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ (a + b) *
        complexTateFourier ((wirtingerZCLM ^ a) ((wirtingerZBarCLM ^ b) f)) w := fun w ↦ by
    rw [complexTateFourier_wirtingerZCLM_pow, complexTateFourier_wirtingerZBarCLM_pow,
      mul_pow (2 * Real.pi * Complex.I : ℂ) w a,
      mul_pow (2 * Real.pi * Complex.I : ℂ) (starRingEnd ℂ w) b, inv_pow, pow_add]
    field_simp [h2piI]
  simp_rw [hpt]
  rw [integral_const_mul, integral_complexTateFourier_eq_apply_zero]

/-- Moment identity for `complexTateFourierPlus`. -/
theorem integral_pow_mul_conj_pow_complexTateFourierPlus (f : 𝓢(ℂ, ℂ)) (a b : ℕ) :
    ∫ w : ℂ, w ^ a * (starRingEnd ℂ w) ^ b * complexTateFourierPlus f w ∂complexHaarAdd =
      (-1 : ℂ) ^ (a + b) * (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ (a + b) *
        ((wirtingerZCLM ^ a) ((wirtingerZBarCLM ^ b) f)) 0 := by
  have hcomp : ∫ w : ℂ, w ^ a * (starRingEnd ℂ w) ^ b * complexTateFourierPlus f w ∂complexHaarAdd =
      (-1 : ℂ) ^ (a + b) *
        ∫ w : ℂ, w ^ a * (starRingEnd ℂ w) ^ b * complexTateFourier f w ∂complexHaarAdd := by
    rw [complexHaarAdd, integral_smul_measure, integral_smul_measure,
      show ∫ w : ℂ, w ^ a * (starRingEnd ℂ w) ^ b * complexTateFourierPlus f w =
        ∫ w : ℂ, (-w) ^ a * (starRingEnd ℂ (-w)) ^ b * complexTateFourier f w by
        simpa [complexTateFourierPlus_apply] using MeasureTheory.integral_neg_eq_self
          (fun w : ℂ ↦ (-w) ^ a * (starRingEnd ℂ (-w)) ^ b * complexTateFourier f w)
          (volume : Measure ℂ),
      show ∫ w : ℂ, (-w) ^ a * (starRingEnd ℂ (-w)) ^ b * complexTateFourier f w =
        (-1 : ℂ) ^ (a + b) * ∫ w : ℂ, w ^ a * (starRingEnd ℂ w) ^ b * complexTateFourier f w by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun w ↦ by
          dsimp; rw [map_neg, neg_eq_neg_one_mul w, neg_eq_neg_one_mul (starRingEnd ℂ w),
            mul_pow, mul_pow, pow_add]; ring),
      Complex.real_smul, Complex.real_smul]; ring
  rw [hcomp, integral_pow_mul_conj_pow_complexTateFourier]; ring

private lemma compl_singleton_zero_mem_ae_complexHaarAdd :
    ({(0 : ℂ)} : Set ℂ)ᶜ ∈ ae complexHaarAdd := by
  rw [complexHaarAdd, mem_ae_iff, compl_compl, smul_apply, measure_singleton, smul_zero]

private lemma complexLocalZeta_eq_moment (g : 𝓢(ℂ, ℂ)) (p q : ℕ) :
    complexLocalZeta g ((p : ℤ) - q) (1 + (((p : ℤ) + q : ℤ) : ℂ) / 2) =
      ∫ w : ℂ, w ^ p * (starRingEnd ℂ w) ^ q * g w ∂complexHaarAdd := by
  unfold complexLocalZeta; refine integral_congr_ae ?_
  filter_upwards [compl_singleton_zero_mem_ae_complexHaarAdd] with w hw
  rw [add_sub_cancel_left, Complex.archimedeanChar_of_int_exponents p q hw, zpow_natCast,
    zpow_natCast]; ring

/-- Evaluation of `complexLocalZeta (complexTateFourier f) (-r)` at `1 + r / 2 + m` in terms of
Wirtinger derivatives at `0`. -/
theorem complexLocalZeta_fourier_at_pole_nonneg (f : 𝓢(ℂ, ℂ)) (r m : ℕ) :
    complexLocalZeta (complexTateFourier f) (-(r : ℤ)) (1 + (r : ℂ) / 2 + m) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ (2 * m + r) *
        ((wirtingerZCLM ^ m) ((wirtingerZBarCLM ^ (r + m)) f)) 0 := by
  have h := complexLocalZeta_eq_moment (complexTateFourier f) m (r + m)
  rw [show (m : ℤ) - (r + m : ℕ) = -(r : ℤ) by push_cast; ring,
    show (1 : ℂ) + (((m : ℤ) + (r + m : ℕ) : ℤ) : ℂ) / 2 = 1 + (r : ℂ) / 2 + m by push_cast; ring]
    at h
  rw [h, integral_pow_mul_conj_pow_complexTateFourier, show m + (r + m) = 2 * m + r by omega]

/-- Evaluation of `complexLocalZeta (complexTateFourier f) r` at `1 + r / 2 + m` in terms of
Wirtinger derivatives at `0`. -/
theorem complexLocalZeta_fourier_at_pole_nonpos (f : 𝓢(ℂ, ℂ)) (r m : ℕ) :
    complexLocalZeta (complexTateFourier f) (r : ℤ) (1 + (r : ℂ) / 2 + m) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ (2 * m + r) *
        ((wirtingerZCLM ^ (r + m)) ((wirtingerZBarCLM ^ m) f)) 0 := by
  have h := complexLocalZeta_eq_moment (complexTateFourier f) (r + m) m
  rw [show ((r + m : ℕ) : ℤ) - m = (r : ℤ) by push_cast; ring,
    show (1 : ℂ) + ((((r + m : ℕ) : ℤ) + m : ℤ) : ℂ) / 2 = 1 + (r : ℂ) / 2 + m by push_cast; ring]
    at h
  rw [h, integral_pow_mul_conj_pow_complexTateFourier, show r + m + m = 2 * m + r by omega]

/-- Evaluation of `complexLocalZeta (complexTateFourierPlus f) (-r)` at `1 + r / 2 + m`. -/
theorem complexLocalZeta_fourierPlus_at_pole_nonneg (f : 𝓢(ℂ, ℂ)) (r m : ℕ) :
    complexLocalZeta (complexTateFourierPlus f) (-(r : ℤ)) (1 + (r : ℂ) / 2 + m) =
      (-1 : ℂ) ^ r * (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ (2 * m + r) *
        ((wirtingerZCLM ^ m) ((wirtingerZBarCLM ^ (r + m)) f)) 0 := by
  rw [complexLocalZeta_fourierPlus_eq, Int.natAbs_neg, Int.natAbs_natCast,
    complexLocalZeta_fourier_at_pole_nonneg]; ring

/-- Evaluation of `complexLocalZeta (complexTateFourierPlus f) r` at `1 + r / 2 + m`. -/
theorem complexLocalZeta_fourierPlus_at_pole_nonpos (f : 𝓢(ℂ, ℂ)) (r m : ℕ) :
    complexLocalZeta (complexTateFourierPlus f) (r : ℤ) (1 + (r : ℂ) / 2 + m) =
      (-1 : ℂ) ^ r * (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ (2 * m + r) *
        ((wirtingerZCLM ^ (r + m)) ((wirtingerZBarCLM ^ m) f)) 0 := by
  rw [complexLocalZeta_fourierPlus_eq, Int.natAbs_natCast,
    complexLocalZeta_fourier_at_pole_nonpos]; ring

/-! ### Integrability and holomorphy of `complexLocalZeta` on `Re(s) > 0` -/

private lemma norm_archimedeanChar_sub_one (r : ℤ) (s : ℂ) {z : ℂ} (hz : z ≠ 0) :
    ‖Complex.archimedeanChar (s - 1) r z‖ = ‖z‖ ^ (2 * s.re - 2) := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [Complex.archimedeanChar_of_ne_zero _ _ hz, norm_mul, norm_zpow, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne', one_zpow, mul_one,
    Complex.norm_cpow_eq_rpow_re_of_pos (sq_pos_of_pos hnorm_pos),
    ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hnorm_pos.le]
  congr 1; simp only [Nat.cast_ofNat, sub_re, one_re]; ring

private lemma measurable_archimedeanChar (t : ℂ) (r : ℤ) :
    Measurable (Complex.archimedeanChar t r) := by
  have hcontOn : ContinuousOn (Complex.archimedeanChar t r) ({(0 : ℂ)} : Set ℂ)ᶜ := fun z hz ↦ by
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have h1 : ContinuousAt (fun w : ℂ ↦ ((‖w‖ ^ 2 : ℝ) : ℂ) ^ t) z :=
      ContinuousAt.comp (g := fun u : ℂ ↦ u ^ t) (continuousAt_cpow_const
        (Or.inl (by rw [Complex.ofReal_re]; exact sq_pos_of_pos hnorm_pos)))
        (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).continuousAt
    have h2 : ContinuousAt (fun w : ℂ ↦ (w / (‖w‖ : ℂ)) ^ r) z :=
      (continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
        (ofReal_ne_zero.mpr hnorm_pos.ne')).zpow₀ r
        (Or.inl (div_ne_zero hz (ofReal_ne_zero.mpr hnorm_pos.ne')))
    exact (h1.mul h2).continuousWithinAt.congr_of_eventuallyEq
      (Filter.Eventually.mono self_mem_nhdsWithin fun w hw ↦
        Complex.archimedeanChar_of_ne_zero t r hw) (Complex.archimedeanChar_of_ne_zero t r hz)
  exact hcontOn.measurable_of_countable_compl (by simp)

private lemma norm_cos_add_sin_mul_I (θ : ℝ) :
    ‖(Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I‖ = 1 := by
  rw [show (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I = Complex.exp (θ * Complex.I) by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin], Complex.norm_exp_ofReal_mul_I]

private lemma cos_add_sin_mul_I_ne_zero (θ : ℝ) :
    (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
  have h := norm_cos_add_sin_mul_I θ; rw [h0, norm_zero] at h; exact zero_ne_one h

private def angularAvg (f : 𝓢(ℂ, ℂ)) (r : ℤ) (ρ : ℝ) : ℂ :=
  ∫ θ in Ioo (-Real.pi) Real.pi,
    f ((ρ : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) *
      (Real.cos θ + Real.sin θ * Complex.I) ^ r

private lemma continuous_angularIntegrand (f : 𝓢(ℂ, ℂ)) (r : ℤ) (ρ : ℝ) :
    Continuous (fun θ : ℝ ↦
      f ((ρ : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) *
        (Real.cos θ + Real.sin θ * Complex.I) ^ r) := by
  have hunit : Continuous (fun θ : ℝ ↦ (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp Real.continuous_cos).add
      ((Complex.continuous_ofReal.comp Real.continuous_sin).mul continuous_const)
  exact (f.continuous.comp (continuous_const.mul hunit)).mul
    (hunit.zpow₀ r fun θ ↦ Or.inl (cos_add_sin_mul_I_ne_zero θ))

private lemma continuous_angularAvg (f : 𝓢(ℂ, ℂ)) (r : ℤ) : Continuous (angularAvg f r) := by
  refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ SchwartzMap.seminorm ℝ 0 0 f)
    (fun ρ ↦ (continuous_angularIntegrand f r ρ).aestronglyMeasurable)
    (fun ρ ↦ .of_forall fun θ ↦ ?_) (integrable_const _) (.of_forall fun θ ↦ ?_)
  · rw [norm_mul, norm_zpow, norm_cos_add_sin_mul_I, one_zpow, mul_one]
    simpa using SchwartzMap.le_seminorm ℝ 0 0 f ((ρ : ℂ) * (Real.cos θ + Real.sin θ * Complex.I))
  · exact (f.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const

private lemma angularAvg_isBigO_rpow_atTop (f : 𝓢(ℂ, ℂ)) (r : ℤ) (a : ℝ) :
    angularAvg f r =O[atTop] (fun ρ : ℝ ↦ ρ ^ (-a)) := by
  set k : ℕ := ⌈max a 0⌉₊
  have hka : a ≤ (k : ℝ) := (le_max_left a 0).trans (Nat.le_ceil _)
  refine Asymptotics.isBigO_iff.mpr ⟨2 * Real.pi * SchwartzMap.seminorm ℝ k 0 f, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with ρ hρ
  have hρ0 : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  have hpt : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
      ‖f ((ρ : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) *
        (Real.cos θ + Real.sin θ * Complex.I) ^ r‖ ≤
        SchwartzMap.seminorm ℝ k 0 f * ρ ^ (-(k : ℝ)) := fun θ _ ↦ by
    have hznorm : ‖(ρ : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)‖ = ρ := by
      rw [norm_mul, norm_cos_add_sin_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    have hsem := SchwartzMap.le_seminorm ℝ k 0 f ((ρ : ℂ) * (Real.cos θ + Real.sin θ * Complex.I))
    rw [hznorm, norm_iteratedFDeriv_zero] at hsem
    rw [norm_mul, norm_zpow, norm_cos_add_sin_mul_I, one_zpow, mul_one, Real.rpow_neg hρ0.le,
      Real.rpow_natCast, ← div_eq_mul_inv]
    exact (le_div_iff₀ (pow_pos hρ0 k)).mpr (by linarith)
  have hbound : ‖angularAvg f r ρ‖ ≤
      (2 * Real.pi * SchwartzMap.seminorm ℝ k 0 f) * ρ ^ (-(k : ℝ)) := by
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
      (((continuous_angularIntegrand f r ρ).norm.continuousOn.integrableOn_Icc).mono_set
        Ioo_subset_Icc_self) (integrableOn_const (by simp)) measurableSet_Ioo hpt).trans_eq ?_)
    rw [setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]; ring
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hρ0.le _)]
  exact hbound.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hρ (by linarith))
    (mul_nonneg (by positivity) (apply_nonneg _ _)))

private lemma angularAvg_isBigO_one_nhdsGT (f : 𝓢(ℂ, ℂ)) (r : ℤ) :
    angularAvg f r =O[𝓝[>] (0 : ℝ)] (fun ρ : ℝ ↦ ρ ^ (-(0 : ℝ))) :=
  Asymptotics.isBigO_iff.mpr ⟨‖angularAvg f r 0‖ + 1,
    Filter.Eventually.mono (nhdsWithin_le_nhds
      ((continuous_angularAvg f r).continuousAt.norm.eventually (ge_mem_nhds (lt_add_one _))))
      fun _ hρ ↦ by simpa using hρ⟩

/-- **Integrability of `complexLocalZeta`** on `Re(s) > 0`. -/
theorem integrable_complexLocalZeta {f : 𝓢(ℂ, ℂ)} (r : ℤ) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun z : ℂ ↦ f z * Complex.archimedeanChar (s - 1) r z) complexHaarAdd := by
  rw [complexHaarAdd]
  refine Integrable.smul_measure ⟨f.continuous.aestronglyMeasurable.mul
    (measurable_archimedeanChar _ _).aestronglyMeasurable, ?_⟩ ENNReal.ofNat_ne_top
  rw [hasFiniteIntegral_iff_norm, ← Complex.lintegral_comp_polarCoord_symm]
  set k : ℕ := ⌈max (2 * s.re + 1) 0⌉₊
  have hks : 2 * s.re + 1 ≤ (k : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  set C : ℝ := SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ k 0 f
  have hC0 : 0 ≤ SchwartzMap.seminorm ℝ 0 0 f := apply_nonneg _ _
  have hCk : 0 ≤ SchwartzMap.seminorm ℝ k 0 f := apply_nonneg _ _
  have hbound : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • ENNReal.ofReal ‖f (Complex.polarCoord.symm p) *
          Complex.archimedeanChar (s - 1) r (Complex.polarCoord.symm p)‖ ≤
      ENNReal.ofReal (C * (if p.1 ≤ 1 then p.1 ^ (2 * s.re - 1)
        else p.1 ^ (2 * s.re - 1 - k))) * 1 := fun p hp ↦ by
    have hr : 0 < p.1 := hp.1
    have hnormz : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
    have hz : Complex.polarCoord.symm p ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hnormz; exact hr.ne' hnormz.symm
    rw [smul_eq_mul, mul_one, ← ENNReal.ofReal_mul hr.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, norm_archimedeanChar_sub_one r s hz, hnormz, ← mul_assoc, mul_comm p.1, mul_assoc,
      show p.1 * p.1 ^ (2 * s.re - 2) = p.1 ^ (2 * s.re - 1) by
        nth_rewrite 1 [← Real.rpow_one p.1]; rw [← Real.rpow_add hr]; congr 1; ring]
    split_ifs with hle
    · have h0 := SchwartzMap.le_seminorm ℝ 0 0 f (Complex.polarCoord.symm p)
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
      exact mul_le_mul_of_nonneg_right (h0.trans (le_add_of_nonneg_right hCk))
        (Real.rpow_nonneg hr.le _)
    · have hfk := SchwartzMap.le_seminorm ℝ k 0 f (Complex.polarCoord.symm p)
      rw [hnormz, norm_iteratedFDeriv_zero] at hfk
      have hfk' : ‖f (Complex.polarCoord.symm p)‖ ≤ C * p.1 ^ (-(k : ℝ)) := by
        rw [Real.rpow_neg hr.le, Real.rpow_natCast, ← div_eq_mul_inv]
        exact (le_div_iff₀ (pow_pos hr k)).mpr (by linarith [hfk.trans (le_add_of_nonneg_left hC0)])
      exact (mul_le_mul_of_nonneg_right hfk' (Real.rpow_nonneg hr.le _)).trans_eq
        (by rw [mul_assoc, ← Real.rpow_add hr]; congr 2; ring)
  refine lt_of_le_of_lt (setLIntegral_mono_ae' (μ := (volume : Measure (ℝ × ℝ)))
    polarCoord.open_target.measurableSet (.of_forall hbound)) ?_
  have hmeas : Measurable (fun ρ : ℝ ↦
      ENNReal.ofReal (C * (if ρ ≤ 1 then ρ ^ (2 * s.re - 1) else ρ ^ (2 * s.re - 1 - k)))) :=
    (measurable_const.mul (Measurable.ite measurableSet_Iic
      (measurable_id.pow_const _) (measurable_id.pow_const _))).ennreal_ofReal
  rw [show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
    Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
    lintegral_prod_mul hmeas.aemeasurable aemeasurable_const]
  simp only [lintegral_const, one_mul, Measure.restrict_apply_univ]
  refine ENNReal.mul_lt_top ?_ (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  have hint_rad : IntegrableOn
      (fun ρ : ℝ ↦ C * (if ρ ≤ 1 then ρ ^ (2 * s.re - 1) else ρ ^ (2 * s.re - 1 - k)))
      (Ioi (0 : ℝ)) := by
    rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm, integrableOn_union]
    refine ⟨?_, ?_⟩
    · have h1 : IntegrableOn (fun ρ : ℝ ↦ C * ρ ^ (2 * s.re - 1)) (Ioc 0 1) := by
        rw [integrableOn_Ioc_iff_integrableOn_Ioo]
        exact ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
          (by linarith)).const_mul C
      exact h1.congr_fun (fun ρ hρ ↦ by simp [hρ.2]) measurableSet_Ioc
    · have h2 : IntegrableOn (fun ρ : ℝ ↦ C * ρ ^ (2 * s.re - 1 - k)) (Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (a := 2 * s.re - 1 - k) (c := 1)
          (by linarith) zero_lt_one).const_mul C
      exact h2.congr_fun (fun ρ hρ ↦ by simp [not_le.mpr hρ]) measurableSet_Ioi
  have hfin := hint_rad.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm] at hfin
  refine lt_of_le_of_lt (le_of_eq (setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_)) hfin
  rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg hC0 hCk)
    (by split_ifs <;> exact Real.rpow_nonneg hρ.le _))]

private lemma ofReal_sq_cpow {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ) :
    ((ρ ^ 2 : ℝ) : ℂ) ^ w = (ρ : ℂ) ^ (2 * w) := by
  rw [Complex.ofReal_pow]
  have harg : (ρ : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hρ.le
  exact (Complex.cpow_nat_mul' (n := 2) (by rw [harg]; simp [Real.pi_pos])
    (by rw [harg]; simp [Real.pi_pos.le]) w).symm

private lemma complexLocalZeta_eq_two_mul_mellin (f : 𝓢(ℂ, ℂ)) (r : ℤ) {s : ℂ} (hs : 0 < s.re) :
    complexLocalZeta f r s = 2 * mellin (angularAvg f r) (2 * s) := by
  have hint : Integrable (fun z : ℂ ↦ f z * Complex.archimedeanChar (s - 1) r z) volume :=
    (integrable_smul_measure (by norm_num) ENNReal.ofNat_ne_top).mp
      (integrable_complexLocalZeta (f := f) r hs)
  have hpolar_int : Integrable
      (fun p : ℝ × ℝ ↦ p.1 • (f (Complex.polarCoord.symm p) *
        Complex.archimedeanChar (s - 1) r (Complex.polarCoord.symm p)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ]
    refine ⟨(continuous_fst.measurable.smul
      ((f.continuous.measurable.mul (measurable_archimedeanChar _ _)).comp
        (Complex.equivRealProdCLM.symm.continuous.comp
          continuous_polarCoord_symm).measurable)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm, show Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi =
      polarCoord.target from rfl]
    have hcongr : ∫⁻ p in polarCoord.target,
        ENNReal.ofReal ‖p.1 • (f (Complex.polarCoord.symm p) *
          Complex.archimedeanChar (s - 1) r (Complex.polarCoord.symm p))‖ =
      ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
        ENNReal.ofReal ‖f (Complex.polarCoord.symm p) *
          Complex.archimedeanChar (s - 1) r (Complex.polarCoord.symm p)‖ :=
      setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ by
        rw [norm_smul, Real.norm_of_nonneg hp.1.le, ENNReal.ofReal_mul hp.1.le, smul_eq_mul]
    have hfin := hint.hasFiniteIntegral; rw [hasFiniteIntegral_iff_norm] at hfin
    rw [hcongr, Complex.lintegral_comp_polarCoord_symm
      (fun z : ℂ ↦ ENNReal.ofReal ‖f z * Complex.archimedeanChar (s - 1) r z‖)]
    exact hfin
  unfold complexLocalZeta
  rw [complexHaarAdd, integral_smul_measure, ENNReal.toReal_ofNat, Complex.real_smul]
  norm_cast; congr 1
  rw [← Complex.integral_comp_polarCoord_symm,
    show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
    Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, integral_prod _ hpolar_int, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ ?_
  rw [smul_eq_mul, angularAvg, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ.ne'
  rw [Complex.polarCoord_symm_apply,
    Complex.archimedeanChar_mul _ _ hρc (cos_add_sin_mul_I_ne_zero θ),
    Complex.archimedeanChar_of_pos_real _ _ hρ,
    Complex.archimedeanChar_of_norm_eq_one _ _ (norm_cos_add_sin_mul_I θ),
    Complex.real_smul, ofReal_sq_cpow hρ,
    show (ρ : ℂ) * (f ((ρ : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) *
      ((ρ : ℂ) ^ (2 * (s - 1)) * (Real.cos θ + Real.sin θ * Complex.I) ^ r)) =
      ((ρ : ℂ) * (ρ : ℂ) ^ (2 * (s - 1))) * (f ((ρ : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) *
        (Real.cos θ + Real.sin θ * Complex.I) ^ r) by ring,
    show (ρ : ℂ) * (ρ : ℂ) ^ (2 * (s - 1)) = (ρ : ℂ) ^ (2 * s - 1) by
      nth_rewrite 1 [← Complex.cpow_one (ρ : ℂ)]; rw [← Complex.cpow_add _ _ hρc]; congr 1; ring]

/-- **Holomorphy of `complexLocalZeta`** on the right half-plane `{s | 0 < s.re}`. -/
theorem differentiableOn_complexLocalZeta (f : 𝓢(ℂ, ℂ)) (r : ℤ) :
    DifferentiableOn ℂ (complexLocalZeta f r) {s | 0 < s.re} := fun s (hs : 0 < s.re) ↦ by
  have hme : DifferentiableAt ℂ (mellin (angularAvg f r)) (2 * s) :=
    mellin_differentiableAt_of_isBigO_rpow (a := 2 * s.re + 1) (b := 0)
      ((continuous_angularAvg f r).continuousOn.locallyIntegrableOn measurableSet_Ioi)
      (angularAvg_isBigO_rpow_atTop f r _) (by simp)
      (angularAvg_isBigO_one_nhdsGT f r) (by simp; linarith)
  refine (((hme.comp s (differentiableAt_id.const_mul 2)).const_mul 2).congr_of_eventuallyEq
    ?_).differentiableWithinAt
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
  exact complexLocalZeta_eq_two_mul_mellin f r hz

/-- Analyticity of `s ↦ complexLocalZeta f r (1 - s)` at every point `s` with `s.re < 1`. -/
theorem analyticAt_complexLocalZeta_one_sub (f : 𝓢(ℂ, ℂ)) (r : ℤ) {s : ℂ} (hs : s.re < 1) :
    AnalyticAt ℂ (fun z : ℂ ↦ complexLocalZeta f r (1 - z)) s :=
  ((differentiableOn_complexLocalZeta f r).analyticAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show 0 < (1 - s).re by simp [sub_re]; linarith))).comp
    (analyticAt_const.sub analyticAt_id)

/-! ### Complex local functional equation (Tate's thesis at a complex place) -/

private def stdComplexGaussian : 𝓢(ℂ, ℂ) :=
  SchwartzMap.gaussian (V := ℂ) (b := (2 * Real.pi : ℂ)) (by simp [Real.pi_pos])

@[simp]
private lemma stdComplexGaussian_apply (z : ℂ) :
    stdComplexGaussian z = Complex.exp (-(2 * Real.pi : ℂ) * (‖z‖ : ℂ) ^ 2) := by
  simp [stdComplexGaussian, SchwartzMap.gaussian_apply]

private lemma complexTateFourier_stdComplexGaussian (w : ℂ) :
    complexTateFourier stdComplexGaussian w = stdComplexGaussian w := by
  rw [complexTateFourier_apply, SchwartzMap.fourier_coe]
  have hcoe : (stdComplexGaussian : ℂ → ℂ) = fun z : ℂ ↦
      Complex.exp (-(2 * Real.pi : ℂ) * (‖z‖ : ℂ) ^ 2) := funext stdComplexGaussian_apply
  rw [hcoe, fourier_gaussian_innerProductSpace (by simp [Real.pi_pos]),
    Complex.finrank_real_complex]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show ((Real.pi : ℂ) / (2 * Real.pi : ℂ)) ^ (((2 : ℕ) : ℂ) / 2) = (2 : ℂ)⁻¹ by
      rw [Nat.cast_ofNat, div_self two_ne_zero, Complex.cpow_one, mul_comm (2 : ℂ),
        div_mul_eq_div_div, div_self hpi, one_div],
    norm_mul, Complex.norm_ofNat, Complex.norm_conj,
    show -(Real.pi : ℂ) ^ 2 * ((2 * ‖w‖ : ℝ) : ℂ) ^ 2 / (2 * Real.pi : ℂ) =
      -(2 * Real.pi : ℂ) * (‖w‖ : ℂ) ^ 2 by push_cast; field_simp [hpi],
    ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]

private lemma fderiv_stdComplexGaussian (z v : ℂ) :
    fderiv ℝ (stdComplexGaussian : ℂ → ℂ) z v =
      -(4 * Real.pi : ℂ) * (inner ℝ z v : ℂ) * stdComplexGaussian z := by
  have hnorm : HasFDerivAt (fun x : ℂ ↦ ‖x‖ ^ 2) (2 • innerSL ℝ z) z := by
    have h := (hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)
    rw [show (fun t : ℂ ↦ inner ℝ (id t) (id t)) = fun x : ℂ ↦ ‖x‖ ^ 2 from
      funext real_inner_self_eq_norm_sq] at h
    convert h using 1; ext u; simp [two_smul, real_inner_comm]
  have hmul : HasFDerivAt (fun x : ℂ ↦ -(2 * Real.pi : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ))
      (-(2 * Real.pi : ℂ) • (Complex.ofRealCLM.comp (2 • innerSL ℝ z))) z :=
    (Complex.ofRealCLM.hasFDerivAt.comp z hnorm).const_smul (-(2 * Real.pi : ℂ))
  have hexp := ((Complex.hasDerivAt_exp (-(2 * Real.pi : ℂ) *
    ((‖z‖ ^ 2 : ℝ) : ℂ))).hasFDerivAt.restrictScalars ℝ).comp z hmul
  rw [show (stdComplexGaussian : ℂ → ℂ) = Complex.exp ∘ fun x : ℂ ↦
      -(2 * Real.pi : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) by ext x; simp [stdComplexGaussian_apply],
    hexp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, smul_eq_mul, Function.comp_apply]
  push_cast; ring

private lemma wirtingerZCLM_stdComplexGaussian (z : ℂ) :
    wirtingerZCLM stdComplexGaussian z =
      -(2 * Real.pi : ℂ) * starRingEnd ℂ z * stdComplexGaussian z := by
  rw [wirtingerZCLM_apply_eq]
  simp only [smul_apply, sub_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul,
    fderiv_stdComplexGaussian]
  rw [show (inner ℝ z (1 : ℂ) : ℂ) = (z.re : ℂ) by simp [Complex.inner],
    show (inner ℝ z Complex.I : ℂ) = (z.im : ℂ) by simp [Complex.inner],
    show starRingEnd ℂ z = (z.re : ℂ) - (z.im : ℂ) * Complex.I by apply Complex.ext <;> simp]
  ring

private lemma wirtingerZBarCLM_stdComplexGaussian (z : ℂ) :
    wirtingerZBarCLM stdComplexGaussian z =
      -(2 * Real.pi : ℂ) * z * stdComplexGaussian z := by
  rw [wirtingerZBarCLM_apply_eq]
  simp only [smul_apply, add_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul,
    fderiv_stdComplexGaussian]
  rw [show (inner ℝ z (1 : ℂ) : ℂ) = (z.re : ℂ) by simp [Complex.inner],
    show (inner ℝ z Complex.I : ℂ) = (z.im : ℂ) by simp [Complex.inner],
    show (1 / 2 : ℂ) * (-(4 * Real.pi : ℂ) * (z.re : ℂ) * stdComplexGaussian z +
      Complex.I * (-(4 * Real.pi : ℂ) * (z.im : ℂ) * stdComplexGaussian z)) =
      -(2 * Real.pi : ℂ) * ((z.re : ℂ) + (z.im : ℂ) * Complex.I) * stdComplexGaussian z by ring,
    Complex.re_add_im]

private lemma wirtingerZCLM_pow_stdComplexGaussian (k : ℕ) (z : ℂ) :
    ((wirtingerZCLM ^ k) stdComplexGaussian) z =
      (-(2 * Real.pi : ℂ)) ^ k * (starRingEnd ℂ z) ^ k * stdComplexGaussian z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    have hfun : (((wirtingerZCLM ^ k) stdComplexGaussian : 𝓢(ℂ, ℂ)) : ℂ → ℂ) = fun x : ℂ ↦
        ((-(2 * Real.pi : ℂ)) ^ k * (starRingEnd ℂ x) ^ k) • stdComplexGaussian x := by
      ext x; simp [ih x, smul_eq_mul]
    have hfd := (((hasDerivAt_pow k (starRingEnd ℂ z)).hasFDerivAt.restrictScalars ℝ).comp z
      Complex.conjCLE.hasFDerivAt).const_smul ((-(2 * Real.pi : ℂ)) ^ k)
    have hconj_eq : (fun x : ℂ ↦ (-(2 * Real.pi : ℂ)) ^ k * (starRingEnd ℂ x) ^ k) =
        (-(2 * Real.pi : ℂ)) ^ k • ((fun u : ℂ ↦ u ^ k) ∘ ⇑(starRingEnd ℂ)) := by
      ext x; simp [smul_eq_mul]
    have hconj_wirt : TauCeti.wirtingerDeriv (fun x : ℂ ↦ (-(2 * Real.pi : ℂ)) ^ k *
        (starRingEnd ℂ x) ^ k) z 1 = 0 := by
      rw [hconj_eq, TauCeti.wirtingerDeriv_apply, hfd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_apply, smul_eq_mul,
        ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one, Complex.conj_I, mul_one]
      ring_nf; rw [Complex.I_sq]; ring
    rw [show wirtingerZCLM ((wirtingerZCLM ^ k) stdComplexGaussian) z =
        TauCeti.wirtingerDeriv (((wirtingerZCLM ^ k) stdComplexGaussian : 𝓢(ℂ, ℂ)) : ℂ → ℂ) z 1 by
        rw [wirtingerZCLM_eq_wirtingerDerivCLM, SchwartzMap.wirtingerDerivCLM_apply],
      hfun, TauCeti.wirtingerDeriv_smul_apply (hconj_eq ▸ hfd.differentiableAt)
        stdComplexGaussian.differentiableAt, hconj_wirt, zero_smul, add_zero,
      ← SchwartzMap.wirtingerDerivCLM_apply, ← wirtingerZCLM_eq_wirtingerDerivCLM,
      wirtingerZCLM_stdComplexGaussian, smul_eq_mul, pow_succ, pow_succ]; ring

private lemma wirtingerZBarCLM_pow_stdComplexGaussian (k : ℕ) (z : ℂ) :
    ((wirtingerZBarCLM ^ k) stdComplexGaussian) z =
      (-(2 * Real.pi : ℂ)) ^ k * z ^ k * stdComplexGaussian z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    have hfun : (((wirtingerZBarCLM ^ k) stdComplexGaussian : 𝓢(ℂ, ℂ)) : ℂ → ℂ) = fun x : ℂ ↦
        ((-(2 * Real.pi : ℂ)) ^ k * x ^ k) • stdComplexGaussian x := by
      ext x; simp [ih x, smul_eq_mul]
    have hhol : DifferentiableAt ℂ (fun x : ℂ ↦ (-(2 * Real.pi : ℂ)) ^ k * x ^ k) z :=
      (differentiableAt_id.pow k).const_mul _
    rw [show wirtingerZBarCLM ((wirtingerZBarCLM ^ k) stdComplexGaussian) z =
        TauCeti.conjWirtingerDeriv (((wirtingerZBarCLM ^ k) stdComplexGaussian : 𝓢(ℂ, ℂ)) : ℂ → ℂ)
          z 1 by
        rw [wirtingerZBarCLM_eq_conjWirtingerDerivCLM, SchwartzMap.conjWirtingerDerivCLM_apply],
      hfun, TauCeti.conjWirtingerDeriv_smul_apply (hhol.restrictScalars ℝ)
        stdComplexGaussian.differentiableAt, hhol.conjWirtingerDeriv_eq_zero, zero_apply,
      zero_smul, add_zero, ← SchwartzMap.conjWirtingerDerivCLM_apply,
      ← wirtingerZBarCLM_eq_conjWirtingerDerivCLM, wirtingerZBarCLM_stdComplexGaussian,
      smul_eq_mul, pow_succ, pow_succ]; ring

private def tateComplexTestFun (r : ℤ) : 𝓢(ℂ, ℂ) :=
  ((-(2 * Real.pi : ℂ))⁻¹ ^ r.natAbs) •
    if 0 ≤ r then (wirtingerZCLM ^ r.natAbs) stdComplexGaussian
    else (wirtingerZBarCLM ^ r.natAbs) stdComplexGaussian

private lemma two_pi_ne_zero : (2 * Real.pi : ℂ) ≠ 0 :=
  mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)

private lemma tateComplexTestFun_nonneg {r : ℤ} (hr : 0 ≤ r) (z : ℂ) :
    tateComplexTestFun r z = (starRingEnd ℂ z) ^ r.natAbs * stdComplexGaussian z := by
  simp only [tateComplexTestFun, hr, ↓reduceIte, smul_apply, smul_eq_mul,
    wirtingerZCLM_pow_stdComplexGaussian]
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (neg_ne_zero.mpr two_pi_ne_zero),
    one_pow, one_mul]

private lemma tateComplexTestFun_neg {r : ℤ} (hr : r < 0) (z : ℂ) :
    tateComplexTestFun r z = z ^ r.natAbs * stdComplexGaussian z := by
  simp only [tateComplexTestFun, not_le.mpr hr, ↓reduceIte, smul_apply, smul_eq_mul,
    wirtingerZBarCLM_pow_stdComplexGaussian]
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (neg_ne_zero.mpr two_pi_ne_zero),
    one_pow, one_mul]

private lemma complexTateFourier_tateComplexTestFun (r : ℤ) (w : ℂ) :
    complexTateFourier (tateComplexTestFun r) w =
      (-Complex.I) ^ r.natAbs * tateComplexTestFun (-r) w := by
  have hfac : ∀ u : ℂ, (-(2 * Real.pi : ℂ))⁻¹ ^ r.natAbs *
      ((2 * Real.pi * Complex.I * u) ^ r.natAbs * stdComplexGaussian w) =
      (-Complex.I) ^ r.natAbs * (u ^ r.natAbs * stdComplexGaussian w) := fun u ↦ by
    rw [mul_pow, mul_pow, inv_pow, neg_pow (2 * Real.pi : ℂ), neg_pow Complex.I]
    field_simp [two_pi_ne_zero]; rw [← pow_mul, mul_comm r.natAbs 2, pow_mul]; norm_num
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [tateComplexTestFun_nonneg (by omega), Int.natAbs_neg]
    simp only [tateComplexTestFun, not_le.mpr hr, ↓reduceIte, complexTateFourier, map_smul,
      smul_apply, smul_eq_mul]
    exact (congrArg _ (complexTateFourier_wirtingerZBarCLM_pow stdComplexGaussian r.natAbs w)).trans
      (by rw [complexTateFourier_stdComplexGaussian, hfac])
  · simp [tateComplexTestFun, complexTateFourier_stdComplexGaussian]
  · rw [tateComplexTestFun_neg (by omega), Int.natAbs_neg]
    simp only [tateComplexTestFun, hr.le, ↓reduceIte, complexTateFourier, map_smul,
      smul_apply, smul_eq_mul]
    exact (congrArg _ (complexTateFourier_wirtingerZCLM_pow stdComplexGaussian r.natAbs w)).trans
      (by rw [complexTateFourier_stdComplexGaussian, hfac])

private lemma complexLocalZeta_tateComplexTestFun (r : ℤ) {s : ℂ} (hs : 0 < s.re) :
    complexLocalZeta (tateComplexTestFun r) r s =
      (2 * Real.pi : ℂ) ^ (1 - (s + (r.natAbs : ℂ) / 2)) *
        Complex.Gamma (s + (r.natAbs : ℂ) / 2) := by
  rw [complexLocalZeta_eq_two_mul_mellin _ _ hs, mellin]
  have hang : ∀ ρ : ℝ, 0 < ρ → angularAvg (tateComplexTestFun r) r ρ =
      (2 * Real.pi : ℂ) * (ρ : ℂ) ^ r.natAbs *
        Complex.exp (-(2 * Real.pi : ℂ) * (ρ : ℂ) ^ 2) := fun ρ hρ ↦ by
    unfold angularAvg
    have hpt : ∀ θ : ℝ,
        tateComplexTestFun r ((ρ : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) *
          (Real.cos θ + Real.sin θ * Complex.I) ^ r =
        (ρ : ℂ) ^ r.natAbs * Complex.exp (-(2 * Real.pi : ℂ) * (ρ : ℂ) ^ 2) := fun θ ↦ by
      set u : ℂ := (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I
      have hunit : ‖u‖ = 1 := norm_cos_add_sin_mul_I θ
      have hnorm : ‖(ρ : ℂ) * u‖ = ρ := by
        rw [norm_mul, hunit, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      by_cases hr : 0 ≤ r
      · rw [tateComplexTestFun_nonneg hr, stdComplexGaussian_apply, hnorm, map_mul,
          Complex.conj_ofReal, mul_pow,
          show u ^ r = u ^ r.natAbs by
            conv_lhs => rw [← Int.natAbs_of_nonneg hr]; exact zpow_natCast _ _]
        have hcu : starRingEnd ℂ u * u = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit]; simp
        rw [show (ρ : ℂ) ^ r.natAbs * (starRingEnd ℂ u) ^ r.natAbs *
            Complex.exp (-(2 * Real.pi : ℂ) * (ρ : ℂ) ^ 2) * u ^ r.natAbs =
            (ρ : ℂ) ^ r.natAbs * (starRingEnd ℂ u * u) ^ r.natAbs *
              Complex.exp (-(2 * Real.pi : ℂ) * (ρ : ℂ) ^ 2) by rw [mul_pow]; ring,
          hcu, one_pow, mul_one]
      · rw [tateComplexTestFun_neg (lt_of_not_ge hr), stdComplexGaussian_apply, hnorm, mul_pow,
          show u ^ r = (u ^ r.natAbs)⁻¹ by
            conv_lhs => rw [show r = -(r.natAbs : ℤ) by omega]; rw [zpow_neg, zpow_natCast],
          show (ρ : ℂ) ^ r.natAbs * u ^ r.natAbs *
            Complex.exp (-(2 * Real.pi : ℂ) * (ρ : ℂ) ^ 2) * (u ^ r.natAbs)⁻¹ =
            (ρ : ℂ) ^ r.natAbs * (u ^ r.natAbs * (u ^ r.natAbs)⁻¹) *
              Complex.exp (-(2 * Real.pi : ℂ) * (ρ : ℂ) ^ 2) by ring,
          mul_inv_cancel₀ (pow_ne_zero _ (cos_add_sin_mul_I_ne_zero θ)), mul_one]
    simp_rw [hpt]
    rw [setIntegral_const, Complex.real_smul,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]; push_cast; ring
  set a : ℂ := s + (r.natAbs : ℂ) / 2
  have ha : 0 < a.re := by
    simp only [a, add_re, div_ofNat_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) r.natAbs]
  have hchg := integral_comp_rpow_Ioi_of_pos (g := fun t : ℝ ↦
      (t : ℂ) ^ (a - 1) * Complex.exp (-((2 * Real.pi : ℝ) * t))) (p := 2) zero_lt_two
  have hmel : 2 * ∫ ρ in Ioi (0 : ℝ),
        (ρ : ℂ) ^ (2 * s - 1) • angularAvg (tateComplexTestFun r) r ρ =
      (2 * Real.pi : ℂ) * ∫ t in Ioi (0 : ℝ),
        (t : ℂ) ^ (a - 1) * Complex.exp (-((2 * Real.pi : ℝ) * t)) := by
    rw [← hchg, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
    have hρ0 : 0 < ρ := hρ
    rw [smul_eq_mul, hang ρ hρ0, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
      Complex.real_smul, ofReal_sq_cpow hρ0]
    have hpow : (ρ : ℂ) ^ (2 * s - 1) * (ρ : ℂ) ^ r.natAbs = (ρ : ℂ) * (ρ : ℂ) ^ (2 * (a - 1)) := by
      have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ0.ne'
      have hrhs : (ρ : ℂ) * (ρ : ℂ) ^ (2 * (a - 1)) = (ρ : ℂ) ^ (1 + 2 * (a - 1)) := by
        nth_rewrite 1 [← Complex.cpow_one (ρ : ℂ)]; rw [← Complex.cpow_add _ _ hρc]
      rw [hrhs, ← Complex.cpow_natCast (ρ : ℂ) r.natAbs, ← Complex.cpow_add _ _ hρc]
      congr 1; simp only [a]; ring
    push_cast
    rw [show 2 * ((ρ : ℂ) ^ (2 * s - 1) * ((2 * Real.pi : ℂ) * (ρ : ℂ) ^ r.natAbs *
        Complex.exp (-(2 * Real.pi : ℂ) * (ρ : ℂ) ^ 2))) =
        2 * (2 * Real.pi : ℂ) * ((ρ : ℂ) ^ (2 * s - 1) * (ρ : ℂ) ^ r.natAbs) *
          Complex.exp (-(2 * Real.pi : ℂ) * (ρ : ℂ) ^ 2) by ring, hpow]
    ring_nf
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hgam : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * Complex.exp (-((2 * Real.pi : ℝ) * t)) =
      (2 * Real.pi : ℂ) ^ (-a) * Complex.Gamma a := by
    have hinv : (1 / ((2 * Real.pi : ℝ) : ℂ)) ^ a = (2 * Real.pi : ℂ) ^ (-a) := by
      have harg : (2 * (Real.pi : ℂ)).arg ≠ Real.pi := by
        rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.arg_ofReal_of_nonneg (by positivity)]
        exact Real.pi_ne_zero.symm
      rw [one_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.cpow_neg,
        Complex.inv_cpow_eq_ite]; simp [harg]
    rw [← hinv]
    simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
      Complex.integral_cpow_mul_exp_neg_mul_Ioi ha (by positivity : (0 : ℝ) < 2 * Real.pi)
  rw [hmel, hgam, ← mul_assoc]
  nth_rewrite 1 [← Complex.cpow_one (2 * Real.pi : ℂ)]
  rw [← Complex.cpow_add _ _ h2pi_ne, sub_eq_add_neg]

private def unitRotLIE {w : ℂ} (hw : w ≠ 0) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u : ℂ := w / (‖w‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne']
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu_norm; exact zero_ne_one hu_norm
  { toFun := fun z ↦ u * z, invFun := fun z ↦ u⁻¹ * z, map_add' := fun x y ↦ mul_add u x y,
    map_smul' := fun c x ↦ by simp [Complex.real_smul]; ring,
    left_inv := fun z ↦ by simpa [mul_assoc] using congrArg (· * z) (inv_mul_cancel₀ hu0),
    right_inv := fun z ↦ by simpa [mul_assoc] using congrArg (· * z) (mul_inv_cancel₀ hu0),
    norm_map' := fun z ↦ by change ‖u * z‖ = ‖z‖; rw [norm_mul, hu_norm, one_mul] }

private lemma smul_unitRotLIE {w : ℂ} (hw : w ≠ 0) (z : ℂ) :
    (‖w‖ : ℝ) • unitRotLIE hw z = w * z := by
  change (‖w‖ : ℝ) • ((w / (‖w‖ : ℂ)) * z) = w * z
  rw [Complex.real_smul]; field_simp [ofReal_ne_zero.mpr (norm_pos_iff.mpr hw).ne']

private lemma integral_comp_mul_left_complexHaarAdd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w : ℂ} (hw : w ≠ 0) (F : ℂ → E) :
    ∫ z : ℂ, F (w * z) ∂complexHaarAdd = (‖w‖ ^ 2)⁻¹ • ∫ z : ℂ, F z ∂complexHaarAdd := by
  have hvol : ∫ z : ℂ, F (w * z) = (‖w‖ ^ 2)⁻¹ • ∫ z : ℂ, F z := by
    rw [show ∫ z : ℂ, F (w * z) = ∫ z : ℂ, F ((‖w‖ : ℝ) • (unitRotLIE hw z)) from
        integral_congr_ae (.of_forall fun z ↦ congrArg F (smul_unitRotLIE hw z).symm),
      (unitRotLIE hw).measurePreserving.integral_comp
        (unitRotLIE hw).toHomeomorph.measurableEmbedding (fun z : ℂ ↦ F ((‖w‖ : ℝ) • z)),
      Measure.integral_comp_smul (volume : Measure ℂ) F ‖w‖, Complex.finrank_real_complex,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖w‖))]
  rw [complexHaarAdd, integral_smul_measure, integral_smul_measure, hvol, smul_comm]

private lemma integrable_comp_mul_left_complexHaarAdd {E : Type*} [NormedAddCommGroup E]
    {w : ℂ} (hw : w ≠ 0) {F : ℂ → E} (hF : Integrable F complexHaarAdd) :
    Integrable (fun z : ℂ ↦ F (w * z)) complexHaarAdd := by
  have hFv : Integrable F volume :=
    (integrable_smul_measure (by simp : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top).mp hF
  have hsmul := (MeasureTheory.integrable_comp_smul_iff (μ := (volume : Measure ℂ)) (f := F)
    (norm_pos_iff.mpr hw).ne').mpr hFv
  have hrot := ((unitRotLIE hw).measurePreserving.integrable_comp_emb
    (unitRotLIE hw).toHomeomorph.measurableEmbedding).mpr hsmul
  exact (hrot.congr (.of_forall fun u ↦ by
    change F ((‖w‖ : ℝ) • unitRotLIE hw u) = F (w * u); rw [smul_unitRotLIE hw u])).smul_measure
    ENNReal.ofNat_ne_top

private lemma archimedeanChar_cancel_sq (r : ℤ) (s : ℂ) {z : ℂ} (hz : z ≠ 0) :
    Complex.archimedeanChar (s - 1) r z * ((‖z‖ ^ 2 : ℝ) : ℂ) *
      Complex.archimedeanChar ((1 - s) - 1) (-r) z = 1 := by
  have hsq : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_pos_iff.mpr hz).ne')
  have hmul : Complex.archimedeanChar (s - 1) r z * ((‖z‖ ^ 2 : ℝ) : ℂ) =
      Complex.archimedeanChar s r z := by
    rw [Complex.archimedeanChar_of_ne_zero _ _ hz, Complex.archimedeanChar_of_ne_zero _ _ hz]
    have h1 : ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (s - 1) * ((‖z‖ ^ 2 : ℝ) : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) ^ s := by
      nth_rewrite 2 [← Complex.cpow_one ((‖z‖ ^ 2 : ℝ) : ℂ)]
      rw [← Complex.cpow_add _ _ hsq, sub_add_cancel]
    rw [← h1]; ring
  rw [hmul, show (1 - s) - 1 = -s by ring, Complex.archimedeanChar_inv s r hz]
  refine mul_inv_cancel₀ ?_
  rw [Complex.archimedeanChar_of_ne_zero _ _ hz]
  exact mul_ne_zero (fun h ↦ hsq ((Complex.cpow_eq_zero_iff _ _).mp h).1)
    (zpow_ne_zero _ (div_ne_zero hz (ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne')))

private lemma complexLocalZeta_bilinear_eq (f g : 𝓢(ℂ, ℂ)) (r : ℤ) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    complexLocalZeta f r s * complexLocalZeta (complexTateFourier g) (-r) (1 - s) =
      complexLocalZeta (complexTateFourier f) (-r) (1 - s) * complexLocalZeta g r s := by
  have h1s : 0 < (1 - s).re := by simp [sub_re]; linarith
  have hsymm_inner : ∀ u : ℂ,
      ∫ z : ℂ, f z * complexTateFourier g (z * u) ∂complexHaarAdd =
        ∫ y : ℂ, g y * complexTateFourier f (y * u) ∂complexHaarAdd := fun u ↦ by
    have hprod_int : Integrable (fun p : ℂ × ℂ ↦
        f p.1 * g p.2 * Complex.exp (-4 * Real.pi * Complex.I * ((p.2 * (p.1 * u)).re : ℂ)))
        (complexHaarAdd.prod complexHaarAdd) :=
      ((f.integrable.smul_measure ENNReal.ofNat_ne_top).norm.mul_prod
        (g.integrable.smul_measure ENNReal.ofNat_ne_top).norm).mono'
        ((((f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (Complex.continuous_re.comp
              (continuous_snd.mul (continuous_fst.mul continuous_const))))))).aestronglyMeasurable)
        (.of_forall fun p ↦ by
          rw [norm_mul, norm_mul, Complex.norm_exp,
            show (-4 * Real.pi * Complex.I * ((p.2 * (p.1 * u)).re : ℂ)).re = 0 by
              simp [Complex.mul_re], Real.exp_zero, mul_one])
    simp_rw [complexTateFourier_apply_eq_integral]
    calc
      ∫ z : ℂ, f z * ∫ y : ℂ, g y * Complex.exp (-4 * Real.pi * Complex.I * ((y * (z * u)).re : ℂ))
          ∂complexHaarAdd ∂complexHaarAdd
          = ∫ z : ℂ, ∫ y : ℂ, f z * g y *
              Complex.exp (-4 * Real.pi * Complex.I * ((y * (z * u)).re : ℂ))
              ∂complexHaarAdd ∂complexHaarAdd := integral_congr_ae (.of_forall fun z ↦ by
                dsimp; rw [← integral_const_mul]
                exact integral_congr_ae (.of_forall fun y ↦ by dsimp; ring))
      _ = ∫ y : ℂ, ∫ z : ℂ, f z * g y *
            Complex.exp (-4 * Real.pi * Complex.I * ((y * (z * u)).re : ℂ))
            ∂complexHaarAdd ∂complexHaarAdd := integral_integral_swap hprod_int
      _ = _ := integral_congr_ae (.of_forall fun y ↦ by
            dsimp; rw [← integral_const_mul]
            exact integral_congr_ae (.of_forall fun z ↦ by
              dsimp; rw [show y * (z * u) = z * (y * u) by ring]; ring))
  have hfactor : ∀ (a b : 𝓢(ℂ, ℂ)),
      complexLocalZeta a r s * complexLocalZeta (complexTateFourier b) (-r) (1 - s) =
        ∫ u : ℂ, Complex.archimedeanChar ((1 - s) - 1) (-r) u *
          (∫ z : ℂ, a z * complexTateFourier b (z * u) ∂complexHaarAdd) ∂complexHaarAdd := by
    intro a b
    have hzero := compl_singleton_zero_mem_ae_complexHaarAdd
    have hjoint : Integrable (fun p : ℂ × ℂ ↦
        a p.1 * complexTateFourier b (p.1 * p.2) *
          Complex.archimedeanChar ((1 - s) - 1) (-r) p.2)
        (complexHaarAdd.prod complexHaarAdd) := by
      rw [integrable_prod_iff]
      · refine ⟨?_, ?_⟩
        · filter_upwards [hzero] with z hz
          have hcomp := integrable_comp_mul_left_complexHaarAdd hz
            (integrable_complexLocalZeta (f := complexTateFourier b) (-r) h1s)
          have hcz_ne : Complex.archimedeanChar ((1 - s) - 1) (-r) z ≠ 0 := fun h0 ↦ by
            have hc := archimedeanChar_cancel_sq r s hz
            rw [h0, mul_zero] at hc; exact zero_ne_one hc
          refine (hcomp.const_mul (a z * (Complex.archimedeanChar ((1 - s) - 1) (-r) z)⁻¹)).congr ?_
          filter_upwards [hzero] with u hu
          rw [Complex.archimedeanChar_mul _ _ hz hu]; field_simp [hcz_ne]
        · set M : ℝ := ∫ w : ℂ, ‖complexTateFourier b w *
            Complex.archimedeanChar ((1 - s) - 1) (-r) w‖ ∂complexHaarAdd
          refine ((integrable_complexLocalZeta (f := a) r hs0).norm.const_mul M).congr ?_
          filter_upwards [hzero] with z hz
          have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
          have hscale : ∫ u : ℂ, ‖complexTateFourier b (z * u) *
                Complex.archimedeanChar ((1 - s) - 1) (-r) (z * u)‖ ∂complexHaarAdd =
              (‖z‖ ^ 2)⁻¹ * M := by
            simpa [M, smul_eq_mul] using integral_comp_mul_left_complexHaarAdd hz
              (fun w : ℂ ↦ ‖complexTateFourier b w *
                Complex.archimedeanChar ((1 - s) - 1) (-r) w‖)
          have hcongr : (fun u : ℂ ↦ ‖a z * complexTateFourier b (z * u) *
              Complex.archimedeanChar ((1 - s) - 1) (-r) u‖) =ᵐ[complexHaarAdd]
              fun u : ℂ ↦ (‖a z‖ * ‖Complex.archimedeanChar ((1 - s) - 1) (-r) z‖⁻¹) *
                ‖complexTateFourier b (z * u) *
                  Complex.archimedeanChar ((1 - s) - 1) (-r) (z * u)‖ := by
            filter_upwards [hzero] with u hu
            have hcn : ‖Complex.archimedeanChar ((1 - s) - 1) (-r) z‖ ≠ 0 := by
              rw [norm_archimedeanChar_sub_one (-r) (1 - s) hz]
              exact (Real.rpow_pos_of_pos hnorm_pos _).ne'
            rw [Complex.archimedeanChar_mul _ _ hz hu, norm_mul, norm_mul, norm_mul, norm_mul]
            field_simp [hcn]
          have hrpow : ‖Complex.archimedeanChar ((1 - s) - 1) (-r) z‖⁻¹ * (‖z‖ ^ 2)⁻¹ =
              ‖z‖ ^ (2 * s.re - 2) := by
            rw [norm_archimedeanChar_sub_one (-r) (1 - s) hz, ← Real.rpow_neg hnorm_pos.le,
              ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_neg hnorm_pos.le, ← Real.rpow_add hnorm_pos]
            congr 1; simp only [sub_re, one_re, Nat.cast_ofNat]; ring
          rw [integral_congr_ae hcongr, integral_const_mul, hscale, norm_mul,
            norm_archimedeanChar_sub_one r s hz, ← hrpow]; ring
      · exact (((a.continuous.comp continuous_fst).mul
          ((complexTateFourier b).continuous.comp
            (continuous_fst.mul continuous_snd))).measurable.mul
          ((measurable_archimedeanChar _ _).comp measurable_snd)).aestronglyMeasurable
    have hlhs : complexLocalZeta a r s * complexLocalZeta (complexTateFourier b) (-r) (1 - s) =
        ∫ z : ℂ, ∫ u : ℂ, a z * complexTateFourier b (z * u) *
          Complex.archimedeanChar ((1 - s) - 1) (-r) u ∂complexHaarAdd ∂complexHaarAdd := by
      unfold complexLocalZeta; rw [← integral_mul_const]; refine integral_congr_ae ?_
      filter_upwards [hzero] with z hz
      have hsq_ne : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_pos_iff.mpr hz).ne')
      have hsub := integral_comp_mul_left_complexHaarAdd hz (fun w : ℂ ↦
        complexTateFourier b w * Complex.archimedeanChar ((1 - s) - 1) (-r) w)
      rw [Complex.real_smul, Complex.ofReal_inv] at hsub
      rw [show ∫ w : ℂ, complexTateFourier b w *
            Complex.archimedeanChar ((1 - s) - 1) (-r) w ∂complexHaarAdd =
          ((‖z‖ ^ 2 : ℝ) : ℂ) * ∫ u : ℂ, complexTateFourier b (z * u) *
            Complex.archimedeanChar ((1 - s) - 1) (-r) (z * u) ∂complexHaarAdd by
          rw [hsub, ← mul_assoc, mul_inv_cancel₀ hsq_ne, one_mul],
        ← mul_assoc, mul_assoc (a z), ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hzero] with u hu
      rw [Complex.archimedeanChar_mul _ _ hz hu, show a z *
          (Complex.archimedeanChar (s - 1) r z * ((‖z‖ ^ 2 : ℝ) : ℂ)) *
          (complexTateFourier b (z * u) * (Complex.archimedeanChar ((1 - s) - 1) (-r) z *
            Complex.archimedeanChar ((1 - s) - 1) (-r) u)) =
          a z * complexTateFourier b (z * u) *
            (Complex.archimedeanChar (s - 1) r z * ((‖z‖ ^ 2 : ℝ) : ℂ) *
              Complex.archimedeanChar ((1 - s) - 1) (-r) z) *
            Complex.archimedeanChar ((1 - s) - 1) (-r) u by ring,
        archimedeanChar_cancel_sq r s hz, mul_one]
    rw [hlhs, integral_integral_swap hjoint]
    exact integral_congr_ae (.of_forall fun u ↦ by
      dsimp; rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun z ↦ by dsimp; ring))
  rw [mul_comm (complexLocalZeta (complexTateFourier f) (-r) (1 - s)), hfactor f g, hfactor g f]
  exact integral_congr_ae (.of_forall fun u ↦ by dsimp; rw [hsymm_inner u])

/-- **Complex local functional equation** (under `complexTateFourier`, $e^{-4\pi i \mathrm{Re}}$):
for `0 < s.re < 1`,
`complexLocalZeta f r s =
  rhoComplexFourier r s * complexLocalZeta (complexTateFourier f) (-r) (1 - s)`. -/
theorem complexLocalZeta_eq_rhoComplexFourier_mul_fourier (f : 𝓢(ℂ, ℂ)) (r : ℤ) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    complexLocalZeta f r s =
      rhoComplexFourier r s * complexLocalZeta (complexTateFourier f) (-r) (1 - s) := by
  have h1s : 0 < (1 - s).re := by simp [sub_re]; linarith
  have hbilin := complexLocalZeta_bilinear_eq f (tateComplexTestFun r) r hs0 hs1
  have hfourier : complexLocalZeta (complexTateFourier (tateComplexTestFun r)) (-r) (1 - s) =
      (-Complex.I) ^ r.natAbs * complexLocalZeta (tateComplexTestFun (-r)) (-r) (1 - s) := by
    unfold complexLocalZeta
    simp_rw [complexTateFourier_tateComplexTestFun, mul_assoc]; exact integral_const_mul _ _
  have hgmr : complexLocalZeta (tateComplexTestFun (-r)) (-r) (1 - s) =
      (2 * Real.pi : ℂ) ^ (1 - ((1 - s) + (r.natAbs : ℂ) / 2)) *
        Complex.Gamma (1 - s + (r.natAbs : ℂ) / 2) := by
    simpa [Int.natAbs_neg] using complexLocalZeta_tateComplexTestFun (-r) h1s
  have hG_ne : Complex.Gamma (1 - s + (r.natAbs : ℂ) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos
    (by simp only [add_re, sub_re, one_re, div_ofNat_re, natCast_re]
        linarith [Nat.cast_nonneg (α := ℝ) r.natAbs])
  have hpow_ne : (2 * Real.pi : ℂ) ^ (1 - ((1 - s) + (r.natAbs : ℂ) / 2)) ≠ 0 := by
    rw [ne_eq, Complex.cpow_eq_zero_iff]; push Not; intro h; exact (two_pi_ne_zero h).elim
  have hI_ne : (-Complex.I) ^ r.natAbs ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
  have hden_ne : complexLocalZeta (complexTateFourier (tateComplexTestFun r)) (-r) (1 - s) ≠ 0 := by
    rw [hfourier, hgmr]; exact mul_ne_zero hI_ne (mul_ne_zero hpow_ne hG_ne)
  have hratio : complexLocalZeta (tateComplexTestFun r) r s /
      complexLocalZeta (complexTateFourier (tateComplexTestFun r)) (-r) (1 - s) =
      rhoComplexFourier r s := by
    rw [complexLocalZeta_tateComplexTestFun r hs0, hfourier, hgmr, rhoComplexFourier_def,
      show Complex.I ^ r.natAbs = ((-Complex.I) ^ r.natAbs)⁻¹ by
        rw [← inv_pow, inv_neg, Complex.inv_I, neg_neg],
      show (2 * Real.pi : ℂ) ^ (1 - 2 * s) = (2 * Real.pi : ℂ) ^ (1 - (s + (r.natAbs : ℂ) / 2)) /
        (2 * Real.pi : ℂ) ^ (1 - ((1 - s) + (r.natAbs : ℂ) / 2)) by
        rw [← Complex.cpow_sub _ _ two_pi_ne_zero]; congr 1; ring]
    field_simp [hI_ne, hpow_ne, hG_ne]
  rw [← mul_div_cancel_right₀ (complexLocalZeta f r s) hden_ne, hbilin, mul_div_assoc, hratio,
    mul_comm]

/-- **Complex local functional equation** (under Tate's `complexTateFourierPlus`):
for `0 < s.re < 1`,
`complexLocalZeta f r s =
  rhoComplex r s * complexLocalZeta (complexTateFourierPlus f) (-r) (1 - s)`. -/
theorem complexLocalZeta_eq_rhoComplex_mul_fourierPlus (f : 𝓢(ℂ, ℂ)) (r : ℤ) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    complexLocalZeta f r s =
      rhoComplex r s * complexLocalZeta (complexTateFourierPlus f) (-r) (1 - s) :=
  (complexLocalZeta_eq_rhoComplexFourier_mul_fourier f r hs0 hs1).trans
    (complexLocalZetaMeromorphic_eq_fourierPlus f r s)

/-! ### Meromorphy, residue factorization, and continuous residue operators -/

/-- `complexLocalZetaMeromorphic f r` is meromorphic at every point `s` with `s.re < 1`. -/
theorem meromorphicAt_complexLocalZetaMeromorphic (f : 𝓢(ℂ, ℂ)) (r : ℤ) {s : ℂ} (hs : s.re < 1) :
    MeromorphicAt (complexLocalZetaMeromorphic f r) s :=
  (meromorphic_rhoComplexFourier r s).mul
    (analyticAt_complexLocalZeta_one_sub (complexTateFourier f) (-r) hs).meromorphicAt

/-- **Residue factorization**: at every pole `s₀ = -(|r|/2 + m)`,
`Res_{s = s₀} complexLocalZetaMeromorphic f r =
  Res_{s = s₀} rhoComplexFourier r * Z(f̂, -r, 1 + |r|/2 + m)`. -/
theorem residue_complexLocalZetaMeromorphic_eq_mul (f : 𝓢(ℂ, ℂ)) (r : ℤ) (m : ℕ) :
    TauCeti.Contour.residue (complexLocalZetaMeromorphic f r) (-((r.natAbs : ℂ) / 2 + m)) =
      TauCeti.Contour.residue (rhoComplexFourier r) (-((r.natAbs : ℂ) / 2 + m)) *
        complexLocalZeta (complexTateFourier f) (-r) (1 + (r.natAbs : ℂ) / 2 + m) := by
  set s₀ : ℂ := -((r.natAbs : ℂ) / 2 + m)
  have hs₀_re : s₀.re < 1 := by
    simp only [s₀, neg_re, add_re, div_ofNat_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) r.natAbs, Nat.cast_nonneg (α := ℝ) m]
  have hord_rho : meromorphicOrderAt (rhoComplexFourier r) s₀ = -1 := by
    rw [show rhoComplexFourier r = (fun _ : ℂ ↦ (-1 : ℂ) ^ r.natAbs) * rhoComplex r from
        funext (rhoComplexFourier_eq_neg_one_pow_mul_rhoComplex r),
      meromorphicOrderAt_mul (MeromorphicAt.const _ s₀) (meromorphic_rhoComplex r s₀),
      meromorphicOrderAt_const, show (if (-1 : ℂ) ^ r.natAbs = 0 then (⊤ : WithTop ℤ) else 0) = 0
        by simp [pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)], zero_add,
      meromorphicOrderAt_rhoComplex_pole]
  have hlim_rho := TauCeti.Contour.tendsto_sub_mul_nhds_residue_of_order_eq_neg_one hord_rho
  have hlim_zeta : Tendsto (fun z : ℂ ↦ complexLocalZeta (complexTateFourier f) (-r) (1 - z))
      (𝓝[≠] s₀) (𝓝 (complexLocalZeta (complexTateFourier f) (-r) (1 - s₀))) :=
    (analyticAt_complexLocalZeta_one_sub (complexTateFourier f) (-r)
      hs₀_re).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [show 1 + (r.natAbs : ℂ) / 2 + m = 1 - s₀ by simp only [s₀]; ring]
  exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (meromorphicAt_complexLocalZetaMeromorphic f r hs₀_re)
    ((hlim_rho.mul hlim_zeta).congr fun z ↦ by simp only [complexLocalZetaMeromorphic]; ring)

private lemma complex_residue_coeff_cancel (r m : ℕ) :
    Complex.I ^ r * (2 * Real.pi : ℂ) ^ (1 + r + 2 * m) * (-1 : ℂ) ^ m *
      (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ (2 * m + r) = (2 * Real.pi : ℂ) := by
  rw [show (2 * Real.pi : ℂ) ^ (1 + r + 2 * m) = (2 * Real.pi : ℂ) * (2 * Real.pi : ℂ) ^ (2 * m + r)
      by rw [← pow_succ']; congr 1; omega,
    inv_pow, mul_pow (2 * Real.pi : ℂ) Complex.I,
    show Complex.I ^ (2 * m + r) = (-1 : ℂ) ^ m * Complex.I ^ r by
      rw [pow_add, pow_mul, Complex.I_sq]]
  field_simp [two_pi_ne_zero, Complex.I_ne_zero]

/-- **Explicit residue evaluation for nonnegative angular weight `r : ℕ`** in terms of
`(∂_z^m ∂_{z̄}^{r+m} f)(0)`. -/
theorem residue_complexLocalZetaMeromorphic_nonneg (f : 𝓢(ℂ, ℂ)) (r m : ℕ) :
    TauCeti.Contour.residue (complexLocalZetaMeromorphic f r) (-((r : ℂ) / 2 + m)) =
      (2 * Real.pi : ℂ) / (((r + m).factorial : ℂ) * (m.factorial : ℂ)) *
        ((wirtingerZCLM ^ m) ((wirtingerZBarCLM ^ (r + m)) f)) 0 := by
  have hres := residue_complexLocalZetaMeromorphic_eq_mul f (r : ℤ) m
  have hrho := residue_rhoComplexFourier (r : ℤ) m
  simp only [Int.natAbs_natCast] at hres hrho
  rw [hres, hrho, complexLocalZeta_fourier_at_pole_nonneg f r m,
    show 1 + (r : ℂ) + m = ((r + m : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial, ← mul_assoc, div_mul_eq_mul_div, complex_residue_coeff_cancel]

/-- **Explicit residue evaluation for nonpositive angular weight `-r`** (`r : ℕ`) in terms of
`(∂_z^{r+m} ∂_{z̄}^m f)(0)`. -/
theorem residue_complexLocalZetaMeromorphic_nonpos (f : 𝓢(ℂ, ℂ)) (r m : ℕ) :
    TauCeti.Contour.residue (complexLocalZetaMeromorphic f (-r)) (-((r : ℂ) / 2 + m)) =
      (2 * Real.pi : ℂ) / (((r + m).factorial : ℂ) * (m.factorial : ℂ)) *
        ((wirtingerZCLM ^ (r + m)) ((wirtingerZBarCLM ^ m) f)) 0 := by
  have hres := residue_complexLocalZetaMeromorphic_eq_mul f (-(r : ℤ)) m
  have hrho := residue_rhoComplexFourier (-(r : ℤ)) m
  simp only [Int.natAbs_neg, Int.natAbs_natCast, neg_neg] at hres hrho
  rw [hres, hrho, complexLocalZeta_fourier_at_pole_nonpos f r m,
    show 1 + (r : ℂ) + m = ((r + m : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial, ← mul_assoc, div_mul_eq_mul_div, complex_residue_coeff_cancel]

/-- Point evaluation at `0 : ℂ` as a continuous `ℂ`-linear functional `𝓢(ℂ, ℂ) →L[ℂ] ℂ`. -/
def schwartzEvalZeroCLM : 𝓢(ℂ, ℂ) →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ (0 : ℂ)).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℂ ℂ)

@[simp]
theorem schwartzEvalZeroCLM_apply (f : 𝓢(ℂ, ℂ)) : schwartzEvalZeroCLM f = f 0 := rfl

/-- The complex local zeta residue at `s = -(|r|/2 + m)` as a continuous `ℂ`-linear functional
`𝓢(ℂ, ℂ) →L[ℂ] ℂ`. -/
def complexLocalZetaResidueCLM (r : ℤ) (m : ℕ) : 𝓢(ℂ, ℂ) →L[ℂ] ℂ :=
  ((2 * Real.pi : ℂ) / (((r.natAbs + m).factorial : ℂ) * (m.factorial : ℂ))) •
    if 0 ≤ r then
      schwartzEvalZeroCLM.comp ((wirtingerZCLM ^ m).comp (wirtingerZBarCLM ^ (r.natAbs + m)))
    else
      schwartzEvalZeroCLM.comp ((wirtingerZCLM ^ (r.natAbs + m)).comp (wirtingerZBarCLM ^ m))

/-- `complexLocalZetaResidueCLM r m` evaluates the exact residue of
`complexLocalZetaMeromorphic f r` at `s = -(|r|/2 + m)`. -/
theorem complexLocalZetaResidueCLM_apply (r : ℤ) (m : ℕ) (f : 𝓢(ℂ, ℂ)) :
    complexLocalZetaResidueCLM r m f =
      TauCeti.Contour.residue (complexLocalZetaMeromorphic f r) (-((r.natAbs : ℂ) / 2 + m)) := by
  by_cases hr : 0 ≤ r
  · lift r to ℕ using hr
    simp only [complexLocalZetaResidueCLM, Int.natCast_nonneg, ↓reduceIte, Int.natAbs_natCast,
      smul_apply, ContinuousLinearMap.comp_apply, schwartzEvalZeroCLM_apply, smul_eq_mul]
    exact (residue_complexLocalZetaMeromorphic_nonneg f r m).symm
  · set k : ℕ := r.natAbs
    rw [show r = -(k : ℤ) by omega]
    simp only [complexLocalZetaResidueCLM, show ¬ (0 ≤ -(k : ℤ)) by omega, ↓reduceIte,
      Int.natAbs_neg, Int.natAbs_natCast, smul_apply, ContinuousLinearMap.comp_apply,
      schwartzEvalZeroCLM_apply, smul_eq_mul]
    exact (residue_complexLocalZetaMeromorphic_nonpos f k m).symm

end TauCeti.IdelicZeta
