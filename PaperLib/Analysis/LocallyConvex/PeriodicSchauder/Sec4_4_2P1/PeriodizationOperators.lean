/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.ExpSchwartzOperators
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.ExponentialSystem

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Periodization Operators $\Phi_\gamma$ and $\Phi_{\gamma,\chi}$ on $S_E(G)$

This module lifts the pointwise $\gamma^{\mathbb{Z}}$-periodization $\Phi_\gamma$ and
$\chi|_{G^1}$-homogeneous periodization $\Phi_{\gamma,\chi}$ to continuous linear operators
between the exponentially decaying Bruhat–Schwartz space $S_E(G)$ and the compact quotient
Bruhat–Schwartz space $S(G/\gamma^{\mathbb{Z}})$.

## Main declarations

* **1D Fourier integration by parts on `ExpSchwartzReal`**:
  - `ExpSchwartzReal.deriv`, `ExpSchwartzReal.deriv_apply`, `ExpSchwartzReal.integrable`,
    `ExpSchwartzReal.integral_deriv_mul_cexp`, `ExpSchwartzReal.integral_iteratedDeriv_mul_cexp`,
    `ExpSchwartzReal.pow_abs_mul_norm_integral_mul_cexp_le`.
* **Fourier coefficients, continuity, and section independence of $\Phi_\gamma$**:
  - `compactFourierCoeff_periodizeQuot`, `compactFourierCoeff_periodizeQuot_expSystemQuotChar`,
    `quotSupportLift`, `isCompactSchwartz_periodizeQuot`, `periodizeCLM`, `periodizeCLM_apply`,
    `periodizeCLM_apply_mk`, `periodizeCLM_changeSectionCLE`, `quotientHaarMeasure_eq_of_section`.
* **$\chi|_{G^1}$-homogeneous periodization $\Phi_{\gamma,\chi}$**:
  - `isCompactSchwartz_periodizeCharQuot`, `periodizeCharCLM`, `periodizeCharCLM_apply`,
    `periodizeCharCLM_apply_mk`, `periodizeCharCLM_eq_smul_isotypicProjCLM`,
    `periodizeCharCLM_mem_isotypicSubspace`, `translateCLM_periodizeCharCLM_normOne`,
    `translateCLM_inv_periodizeCharCLM_normOne`, `periodizeCharCLM_eq_of_restrictNormOne_eq`,
    `periodizeCharCLM_changeSectionCLE`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Real

namespace LocallyConvex.PeriodicSchauder

/-! ### 1D Fourier Integration by Parts on `ExpSchwartzReal` -/

section RealFourierIntegrationByParts

namespace ExpSchwartzReal

/-- First derivative `deriv f` as an element of `ExpSchwartzReal`. -/
def deriv (f : ExpSchwartzReal) : ExpSchwartzReal where
  toFun := _root_.deriv f
  smooth := (contDiff_infty_iff_deriv.mp f.smooth).2
  expDecay N k := by
    obtain ⟨C, hC⟩ := f.expDecay N (k + 1)
    refine ⟨C, fun u ↦ ?_⟩
    rw [← iteratedDeriv_succ']
    exact hC u

@[simp]
theorem deriv_apply (f : ExpSchwartzReal) (u : ℝ) : f.deriv u = _root_.deriv f u :=
  rfl

/-- Every `f : ExpSchwartzReal` is Lebesgue integrable on `ℝ`. -/
theorem integrable (f : ExpSchwartzReal) : Integrable (f : ℝ → ℂ) volume := by
  refine ((TauCeti.integrable_exp_neg_mul_abs (a := 1) one_pos).const_mul
    (expSeminorm 1 0 f)).mono' f.smooth.continuous.aestronglyMeasurable
    (Eventually.of_forall fun u ↦ ?_)
  have hbound : Real.exp ((1 : ℝ) * |u|) * ‖f u‖ ≤ expSeminorm 1 0 f := by
    simpa only [Nat.cast_one, one_mul, iteratedDeriv_zero] using
      exp_mul_norm_iteratedDeriv_le_expSeminorm f 1 0 u
  have hexp : ‖f u‖ = Real.exp (-(1 * |u|)) * (Real.exp ((1 : ℝ) * |u|) * ‖f u‖) := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hexp, mul_comm (expSeminorm 1 0 f)]
  exact mul_le_mul_of_nonneg_left hbound (Real.exp_nonneg _)

/-- Every `f : ExpSchwartzReal` multiplied by `exp (-I * ξ * u)` is integrable on `ℝ`. -/
theorem integrable_mul_cexp (f : ExpSchwartzReal) (ξ : ℝ) :
    Integrable (fun u : ℝ ↦ f u * Complex.exp (-Complex.I * ξ * u)) volume := by
  refine f.integrable.norm.mono'
    (f.smooth.continuous.mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    (Eventually.of_forall fun u ↦ ?_)
  have harg : -Complex.I * (ξ : ℂ) * (u : ℂ) = ((-(ξ * u) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Single-step integration by parts for the Fourier integral of `f : ExpSchwartzReal`. -/
theorem integral_deriv_mul_cexp (f : ExpSchwartzReal) (ξ : ℝ) :
    (Complex.I * (ξ : ℂ)) * ∫ u : ℝ, f u * Complex.exp (-Complex.I * ξ * u) =
      ∫ u : ℝ, f.deriv u * Complex.exp (-Complex.I * ξ * u) := by
  let e : ℝ → ℂ := fun u ↦ Complex.exp (-Complex.I * ξ * u)
  let F : ℝ → ℂ := fun u ↦ f u * e u
  let F' : ℝ → ℂ := fun u ↦ f.deriv u * e u - (Complex.I * (ξ : ℂ)) * (f u * e u)
  have hderiv : ∀ u : ℝ, HasDerivAt F (F' u) u := fun u ↦ by
    have hf : HasDerivAt (f : ℝ → ℂ) (f.deriv u) u :=
      (f.smooth.differentiable (by decide) u).hasDerivAt
    have harg : HasDerivAt (fun t : ℝ ↦ -Complex.I * (ξ : ℂ) * t) (-Complex.I * (ξ : ℂ)) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-Complex.I * (ξ : ℂ))
    have he : HasDerivAt e (e u * (-Complex.I * (ξ : ℂ))) u := harg.cexp
    convert hf.mul he using 1
    dsimp only [F', e]
    ring
  have hF_int : Integrable F volume := f.integrable_mul_cexp ξ
  have hF'_int : Integrable F' volume :=
    (f.deriv.integrable_mul_cexp ξ).sub (hF_int.const_mul (Complex.I * (ξ : ℂ)))
  have hzero := MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hderiv hF'_int hF_int
  have hsub : (∫ u : ℝ, f.deriv u * Complex.exp (-Complex.I * ξ * u)) -
      (Complex.I * (ξ : ℂ)) * ∫ u : ℝ, f u * Complex.exp (-Complex.I * ξ * u) = 0 := by
    rw [← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_sub (f.deriv.integrable_mul_cexp ξ)
        (hF_int.const_mul (Complex.I * (ξ : ℂ)))]
    exact hzero
  exact (sub_eq_zero.mp hsub).symm

/-- `k`-fold integration by parts for the Fourier integral of `f : ExpSchwartzReal`. -/
theorem integral_iteratedDeriv_mul_cexp (f : ExpSchwartzReal) (k : ℕ) (ξ : ℝ) :
    (Complex.I * (ξ : ℂ)) ^ k * ∫ u : ℝ, f u * Complex.exp (-Complex.I * ξ * u) =
      ∫ u : ℝ, iteratedDeriv k f u * Complex.exp (-Complex.I * ξ * u) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, integral_deriv_mul_cexp f ξ, ih f.deriv]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    have hsucc : iteratedDeriv (k + 1) (f : ℝ → ℂ) u = iteratedDeriv k (f.deriv : ℝ → ℂ) u := by
      rw [iteratedDeriv_succ']; rfl
    dsimp only
    rw [← hsucc]

/-- Rapid decay estimate for the Fourier integral of `f : ExpSchwartzReal`:
`|ξ|^k * ‖∫ u, f u * exp(-I * ξ * u)‖ ≤ 2 * expSeminorm 1 k f`. -/
theorem pow_abs_mul_norm_integral_mul_cexp_le (f : ExpSchwartzReal) (k : ℕ) (ξ : ℝ) :
    |ξ| ^ k * ‖∫ u : ℝ, f u * Complex.exp (-Complex.I * ξ * u)‖ ≤ 2 * expSeminorm 1 k f := by
  have hnorm_lhs : ‖(Complex.I * (ξ : ℂ)) ^ k *
      ∫ u : ℝ, f u * Complex.exp (-Complex.I * ξ * u)‖ =
      |ξ| ^ k * ‖∫ u : ℝ, f u * Complex.exp (-Complex.I * ξ * u)‖ := by
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [← hnorm_lhs, integral_iteratedDeriv_mul_cexp f k ξ]
  have hpt : ∀ u : ℝ, ‖iteratedDeriv k f u * Complex.exp (-Complex.I * ξ * u)‖ ≤
      expSeminorm 1 k f * Real.exp (-(1 * |u|)) := fun u ↦ by
    have harg : -Complex.I * (ξ : ℂ) * (u : ℂ) = ((-(ξ * u) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h1 := exp_mul_norm_iteratedDeriv_le_expSeminorm f 1 k u
    have h2 : ‖iteratedDeriv k f u‖ =
        Real.exp (-(1 * |u|)) * (Real.exp ((1 : ℝ) * |u|) * ‖iteratedDeriv k f u‖) := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [h2, mul_comm (expSeminorm 1 k f)]
    exact mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_one] using h1) (Real.exp_nonneg _)
  have hle := MeasureTheory.norm_integral_le_of_norm_le
    ((TauCeti.integrable_exp_neg_mul_abs (a := 1) one_pos).const_mul (expSeminorm 1 k f))
    (Eventually.of_forall hpt)
  refine hle.trans_eq ?_
  rw [MeasureTheory.integral_const_mul, TauCeti.integral_exp_neg_mul_abs one_pos]
  ring

end ExpSchwartzReal

end RealFourierIntegrationByParts

/-! ### Support Lift, Continuity, and Section Independence of $\Phi_\gamma$ -/

section PeriodizeCLMSection

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- Auxiliary lemma: `x0Char τ (χ * PontryaginDual.map mod (posRealChar y)) = x0Char τ χ + y`
whenever `τ` is a right inverse to `mod`. -/
private lemma x0Char_mul_map_posRealChar (mod : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ mod) (χ : PontryaginDual G) (y : ℝ) :
    x0Char τ (χ * PontryaginDual.map mod (posRealChar y)) = x0Char τ χ + y := by
  rw [x0Char_mul]
  congr 1
  symm
  refine x0Char_unique τ (PontryaginDual.map mod (posRealChar y)) ?_
  apply PontryaginDual.ext
  intro t
  rw [PontryaginDual.map_apply, PontryaginDual.map_apply, hτ t]

/-- **Fubini Fourier coefficient formula for $\Phi_\gamma$**: for any character
`ψ : PontryaginDual (G ⧸ gammaSubgroup γ)` with lift `ψG := (quotientDualEquivGammaPerp γ ψ).1`
and norm-one restriction `ω := restrictNormOne mod ψG`, `compactFourierCoeff (periodizeQuot γ φ) ψ`
equals `(log |γ|)⁻¹ * ∫ u, fiberFourierMode mod τ φ ω u * exp (-I * x0Char τ ψG * u)`. -/
theorem compactFourierCoeff_periodizeQuot (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    {γ : G} (hγ : 1 < normVal mod γ) (φ : ExpSchwartzModulated mod τ hτ)
    (ψ : PontryaginDual (G ⧸ gammaSubgroup γ)) :
    let _ := t2Space_gammaQuotient mod hγ
    let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    compactFourierCoeff (periodizeQuot γ φ) ψ =
      ((Real.log (normVal mod γ))⁻¹ : ℂ) *
        ∫ u : ℝ,
          fiberFourierMode mod τ φ
            (restrictNormOne mod (quotientDualEquivGammaPerp γ ψ).1) u *
            Complex.exp (-Complex.I *
              x0Char τ (quotientDualEquivGammaPerp γ ψ).1 * u) := by
  let _ := t2Space_gammaQuotient mod hγ
  let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  let μ₁ := TauCeti.haarProb (normOneSubgroup mod)
  have : BorelSpace ℝ≥0ˣ := borelSpace_posReal
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  have : SigmaCompactSpace ℝ≥0ˣ :=
    posRealExpEquiv.symm.toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  have : BorelSpace (normOneSubgroup mod × ℝ≥0ˣ) := inferInstance
  have hcoeff : compactFourierCoeff (periodizeQuot γ φ) ψ =
      ((Real.log (normVal mod γ))⁻¹ : ℂ) *
        ∫ x : G, φ x * star (ψ (x : G ⧸ gammaSubgroup γ) : ℂ)
          ∂(modulatedHaarMeasure mod τ hτ μ₁) := by
    rw [compactFourierCoeff_def,
      ← real_smul_quotientHaarMeasure_eq_haarProb mod τ hτ μ₁ hγ,
      integral_smul_measure, ENNReal.toReal_ofReal (by
        exact (inv_pos.mpr (mul_pos (Real.log_pos hγ) (by simp [μ₁]))).le),
      Complex.real_smul, integral_periodizeQuot_mul_star mod τ hτ μ₁ hγ φ.continuous
        φ.hasExpDecay ψ]
    simp [μ₁]
  dsimp only
  rw [hcoeff]
  congr 1
  let ψG : PontryaginDual G := (quotientDualEquivGammaPerp γ ψ).1
  let ω : PontryaginDual (normOneSubgroup mod) := restrictNormOne mod ψG
  let ξ : ℝ := x0Char τ ψG
  let e := (splittingEquiv mod τ hτ).symm.toHomeomorph.toMeasurableEquiv
  have hmap_int :
      ∫ x : G, φ x * star (ψ (x : G ⧸ gammaSubgroup γ) : ℂ)
        ∂(modulatedHaarMeasure mod τ hτ μ₁) =
      ∫ p : normOneSubgroup mod × ℝ≥0ˣ,
        φ ((p.1 : G) * τ p.2) *
          star (ψ (((p.1 : G) * τ p.2 : G) : G ⧸ gammaSubgroup γ) : ℂ)
        ∂(μ₁.prod posRealHaarMeasure) := by
    change ∫ x : G, _ ∂(Measure.map e (μ₁.prod posRealHaarMeasure)) = _
    rw [MeasureTheory.integral_map_equiv]
    simp [e]
  have hprod_int :
      Integrable (fun p : normOneSubgroup mod × ℝ≥0ˣ ↦
        φ ((p.1 : G) * τ p.2) *
          star (ψ (((p.1 : G) * τ p.2 : G) : G ⧸ gammaSubgroup γ) : ℂ))
        (μ₁.prod posRealHaarMeasure) := by
    have hG_dec : HasExpDecay mod (fun x : G ↦ φ x * star (ψ (x : G ⧸ gammaSubgroup γ) : ℂ)) :=
      fun N ↦ let ⟨C, hC⟩ := φ.hasExpDecay N; ⟨C, fun x ↦ by
        rw [norm_mul, norm_star, Circle.norm_coe, mul_one]; exact hC x⟩
    have hG_cont : Continuous (fun x : G ↦ φ x * star (ψ (x : G ⧸ gammaSubgroup γ) : ℂ)) :=
      φ.continuous.mul (continuous_star.comp (continuous_subtype_val.comp
        (ψ.continuous.comp QuotientGroup.continuous_mk)))
    have hG_int := hG_dec.integrable τ hτ μ₁ hG_cont
    change Integrable _ (Measure.map e (μ₁.prod posRealHaarMeasure)) at hG_int
    rw [integrable_map_equiv] at hG_int
    change Integrable (fun p : normOneSubgroup mod × ℝ≥0ˣ ↦
      φ ((splittingEquiv mod τ hτ).symm p) *
        star (ψ (((splittingEquiv mod τ hτ).symm p : G) : G ⧸ gammaSubgroup γ) : ℂ))
      (μ₁.prod posRealHaarMeasure) at hG_int
    simp_rw [splittingEquiv_symm_apply] at hG_int
    exact hG_int
  have hpt : ∀ p : normOneSubgroup mod × ℝ≥0ˣ,
      φ ((p.1 : G) * τ p.2) * star (ψ (((p.1 : G) * τ p.2 : G) : G ⧸ gammaSubgroup γ) : ℂ) =
      (φ ((p.1 : G) * τ p.2) * star (ω p.1 : ℂ)) *
        Complex.exp (-Complex.I * ξ * Real.log ((p.2 : ℝ≥0) : ℝ)) := fun ⟨g, t⟩ ↦ by
    have hψ : (ψ (((g : G) * τ t : G) : G ⧸ gammaSubgroup γ) : ℂ) =
        (ω g : ℂ) * Complex.exp (Complex.I * ξ * Real.log ((t : ℝ≥0) : ℝ)) := by
      have h1 : ψ (((g : G) * τ t : G) : G ⧸ gammaSubgroup γ) = ψG ((g : G) * τ t) :=
        (quotientDualEquivGammaPerp_apply γ ψ ((g : G) * τ t)).symm
      rw [h1, map_mul, Circle.coe_mul, ← coe_apply_section_eq_exp τ ψG t]
      rfl
    have hconj : star (Complex.exp (Complex.I * (ξ : ℂ) * Real.log ((t : ℝ≥0) : ℝ))) =
        Complex.exp (-Complex.I * (ξ : ℂ) * Real.log ((t : ℝ≥0) : ℝ)) := by
      change (starRingEnd ℂ) (Complex.exp _) = _
      rw [← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
        Complex.conj_ofReal]
    rw [hψ, star_mul', hconj]; ring
  rw [hmap_int]
  simp_rw [hpt]
  have hprod_int' : Integrable (fun p : normOneSubgroup mod × ℝ≥0ˣ ↦
      (φ ((p.1 : G) * τ p.2) * star (ω p.1 : ℂ)) *
        Complex.exp (-Complex.I * ξ * Real.log ((p.2 : ℝ≥0) : ℝ)))
      (μ₁.prod posRealHaarMeasure) :=
    hprod_int.congr (Eventually.of_forall hpt)
  rw [MeasureTheory.integral_prod_symm _ hprod_int']
  have hinner : ∀ t : ℝ≥0ˣ,
      ∫ g : normOneSubgroup mod,
        (φ ((g : G) * τ t) * star (ω g : ℂ)) *
          Complex.exp (-Complex.I * ξ * Real.log ((t : ℝ≥0) : ℝ)) ∂μ₁ =
      fiberFourierMode mod τ φ ω (Real.log ((t : ℝ≥0) : ℝ)) *
        Complex.exp (-Complex.I * ξ * Real.log ((t : ℝ≥0) : ℝ)) := fun t ↦ by
    rw [MeasureTheory.integral_mul_const]
    congr 1
    rw [fiberFourierMode_def]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    dsimp only
    have ht : posRealExpEquiv (Multiplicative.ofAdd (Real.log ((t : ℝ≥0) : ℝ))) = t :=
      posRealExpEquiv.apply_symm_apply t
    rw [ht]
  simp_rw [hinner]
  rw [integral_posRealHaarMeasure]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [coe_posRealExpEquiv_apply, toAdd_ofAdd, Real.log_exp]

/-- Specialization of `compactFourierCoeff_periodizeQuot` to the exponential-system character
`expSystemQuotChar mod γ hγ χ m`. -/
theorem compactFourierCoeff_periodizeQuot_expSystemQuotChar (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    {γ : G} (hγ : 1 < normVal mod γ) (φ : ExpSchwartzModulated mod τ hτ)
    (χ : PontryaginDual G) (m : ℤ) :
    let _ := t2Space_gammaQuotient mod hγ
    let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    compactFourierCoeff (periodizeQuot γ φ) (expSystemQuotChar mod γ hγ χ m) =
      ((Real.log (normVal mod γ))⁻¹ : ℂ) *
        ∫ u : ℝ, fiberFourierMode mod τ φ (restrictNormOne mod χ) u *
          Complex.exp (-Complex.I * (x0Char τ χ - t0Char mod γ hγ χ +
            2 * Real.pi * m / Real.log (normVal mod γ)) * u) := by
  let _ := t2Space_gammaQuotient mod hγ
  let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  dsimp only
  rw [compactFourierCoeff_periodizeQuot mod τ hτ hγ φ (expSystemQuotChar mod γ hγ χ m)]
  have hG : (quotientDualEquivGammaPerp γ (expSystemQuotChar mod γ hγ χ m)).1 =
      expSystemChar mod γ hγ χ m := by
    apply PontryaginDual.ext; intro x
    rw [quotientDualEquivGammaPerp_apply, expSystemQuotChar_mk]
  have hω : restrictNormOne mod (quotientDualEquivGammaPerp γ (expSystemQuotChar mod γ hγ χ m)).1 =
      restrictNormOne mod χ := by
    rw [hG, restrictNormOne_expSystemChar]
  have hx0 : x0Char τ (quotientDualEquivGammaPerp γ (expSystemQuotChar mod γ hγ χ m)).1 =
      x0Char τ χ - t0Char mod γ hγ χ + 2 * Real.pi * m / Real.log (normVal mod γ) := by
    rw [hG]
    change x0Char τ (χ * PontryaginDual.map mod (posRealChar (-(t0Char mod γ hγ χ) +
      2 * Real.pi * m / Real.log (normVal mod γ)))) = _
    rw [x0Char_mul_map_posRealChar mod τ hτ χ]; ring
  rw [hω, hx0]; push_cast; rfl

/-- Lift of a finite generating set `S ⊆ (G¹)^` to a finite subset of `(G / γ^ℤ)^` controlling
the support and word length of `compactFourierCoeff (periodizeQuot γ φ)`. -/
def quotSupportLift (mod : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    {γ : G} (hγ : 1 < normVal mod γ) (S : Finset (PontryaginDual (normOneSubgroup mod))) :
    Finset (PontryaginDual (G ⧸ gammaSubgroup γ)) := by
  classical
  exact insert (expSystemQuotChar mod γ hγ 1 1)
    (S.image fun s ↦ expSystemQuotChar mod γ hγ (extendNormOneChar mod τ hτ s) 0)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- Auxiliary lemma: `x0Char τ (expSystemChar mod γ hγ 1 1) = 2 * π / log |γ|`. -/
private lemma x0Char_expSystemChar_one_one (mod : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ mod) {γ : G} (hγ : 1 < normVal mod γ) :
    x0Char τ (expSystemChar mod γ hγ 1 1) = 2 * Real.pi / Real.log (normVal mod γ) := by
  change x0Char τ (1 * PontryaginDual.map mod (posRealChar (-(t0Char mod γ hγ 1) +
    2 * Real.pi * (1 : ℤ) / Real.log (normVal mod γ)))) = _
  rw [x0Char_mul_map_posRealChar mod τ hτ 1, x0Char_one, t0Char_one,
    zero_add, neg_zero, zero_add, Int.cast_one, mul_one]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- Auxiliary lemma: `wordLen` of a product `∏ s ∈ u, f s ^ n s` in any commutative group. -/
private lemma wordLen_finset_prod_zpow_le_aux {Γ ι : Type*} [CommGroup Γ] {S : Finset Γ}
    (u : Finset ι) (f : ι → Γ) (hf : ∀ i ∈ u, f i ∈ fgSubgroup S) (n : ι → ℤ) :
    wordLen S (∏ i ∈ u, f i ^ n i) ≤ ∑ i ∈ u, (n i).natAbs * wordLen S (f i) := by
  classical
  have hzpow : ∀ {g : Γ}, g ∈ fgSubgroup S → ∀ k : ℤ,
      wordLen S (g ^ k) ≤ k.natAbs * wordLen S g := fun {g} hg k ↦ by
    have hnat : ∀ m : ℕ, wordLen S (g ^ m) ≤ m * wordLen S g := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Nat.succ_mul]
        exact (wordLen_mul_le (Subgroup.pow_mem _ hg m) hg).trans (Nat.add_le_add_right ih _)
    cases k with
    | ofNat m => simpa using hnat m
    | negSucc m =>
      rw [zpow_negSucc, Int.natAbs_negSucc, wordLen_inv (Subgroup.pow_mem _ hg (m + 1))]
      exact hnat (m + 1)
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u hiu ih =>
    rw [Finset.prod_insert hiu, Finset.sum_insert hiu]
    have hfi := hf i (Finset.mem_insert_self i u)
    have hfu : ∀ j ∈ u, f j ∈ fgSubgroup S := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    exact (wordLen_mul_le (Subgroup.zpow_mem _ hfi _)
      (Subgroup.prod_mem _ fun j hj ↦ Subgroup.zpow_mem _ (hfu j hj) _)).trans
      (Nat.add_le_add (hzpow hfi (n i)) (ih hfu))

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- **Support and word-length lift**: if the norm-one restriction of `ψ` lies in `fgSubgroup S`,
then `ψ` lies in `fgSubgroup (quotSupportLift ... S)` with word length bounded linearly in
`wordLen S ω` and `|x0Char τ ψG|`. -/
private theorem quotSupportLift_spec (mod : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ mod) {γ : G} (hγ : 1 < normVal mod γ)
    (S : Finset (PontryaginDual (normOneSubgroup mod)))
    (ψ : PontryaginDual (G ⧸ gammaSubgroup γ))
    (hω : restrictNormOne mod (quotientDualEquivGammaPerp γ ψ).1 ∈ fgSubgroup S) :
    ψ ∈ fgSubgroup (quotSupportLift mod τ hτ hγ S) ∧
      1 + (wordLen (quotSupportLift mod τ hτ hγ S) ψ : ℝ) ≤
        (2 + Real.log (normVal mod γ) / (2 * Real.pi)) *
          (1 + (wordLen S (restrictNormOne mod (quotientDualEquivGammaPerp γ ψ).1) : ℝ)) *
          (1 + |x0Char τ (quotientDualEquivGammaPerp γ ψ).1|) := by
  classical
  let S_quot := quotSupportLift mod τ hτ hγ S
  let ζ : PontryaginDual (G ⧸ gammaSubgroup γ) := expSystemQuotChar mod γ hγ 1 1
  let σ : PontryaginDual (normOneSubgroup mod) → PontryaginDual (G ⧸ gammaSubgroup γ) :=
    fun s ↦ expSystemQuotChar mod γ hγ (extendNormOneChar mod τ hτ s) 0
  let ω : PontryaginDual (normOneSubgroup mod) :=
    restrictNormOne mod (quotientDualEquivGammaPerp γ ψ).1
  obtain ⟨n, hprod, hsum⟩ := exists_coeff_wordLen hω
  let ψ₀ : PontryaginDual (G ⧸ gammaSubgroup γ) := ∏ s : S, σ s.1 ^ n s
  have hζ_mem : ζ ∈ S_quot := Finset.mem_insert_self _ _
  have hσ_mem : ∀ s : S, σ s.1 ∈ S_quot := fun s ↦
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ s.2)
  have hψ₀_mem : ψ₀ ∈ fgSubgroup S_quot :=
    Subgroup.prod_mem _ fun s _ ↦ Subgroup.zpow_mem _ (subset_fgSubgroup (hσ_mem s)) _
  let resQuot : PontryaginDual (G ⧸ gammaSubgroup γ) →* PontryaginDual (normOneSubgroup mod) :=
    (restrictNormOne mod).toMonoidHom.comp
      ((Subgroup.subtype (gammaPerp γ)).comp (quotientDualEquivGammaPerp γ).toMonoidHom)
  have hres_σ : ∀ s : PontryaginDual (normOneSubgroup mod), resQuot (σ s) = s := fun s ↦ by
    change restrictNormOne mod (quotientDualEquivGammaPerp γ (σ s)).1 = s
    have h1 : (quotientDualEquivGammaPerp γ (σ s)).1 =
        expSystemChar mod γ hγ (extendNormOneChar mod τ hτ s) 0 := by
      apply PontryaginDual.ext; intro x
      rw [quotientDualEquivGammaPerp_apply, expSystemQuotChar_mk]
    rw [h1, restrictNormOne_expSystemChar, restrictNormOne_extendNormOneChar]
  have hres_ψ₀ : resQuot ψ₀ = ω := by
    dsimp only [ψ₀]
    rw [map_prod]
    calc ∏ s : S, resQuot (σ s.1 ^ n s)
        = ∏ s : S, s.1 ^ n s := Finset.prod_congr rfl fun s _ ↦ by rw [map_zpow, hres_σ]
      _ = ω := hprod
  have hdiff_ker : resQuot (ψ * ψ₀⁻¹) = 1 := by
    rw [map_mul, map_inv, hres_ψ₀]; exact mul_inv_cancel ω
  let η : gammaPerp γ := quotientDualEquivGammaPerp γ (ψ * ψ₀⁻¹)
  let χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G :=
    extendNormOneChar mod τ hτ
  have hχLift : ∀ o, restrictNormOne mod (χLift o) = o := restrictNormOne_extendNormOneChar mod τ hτ
  obtain ⟨⟨o, k⟩, hk⟩ := (gammaPerpEquiv mod τ hτ χLift hχLift hγ).surjective η
  have ho : o = 1 := by
    have h1 : restrictNormOne mod η.1 = 1 := hdiff_ker
    have h2 : restrictNormOne mod (expSystemChar mod γ hγ (χLift o) k) = o := by
      rw [restrictNormOne_expSystemChar, hχLift]
    have h3 : (gammaPerpEquiv mod τ hτ χLift hχLift hγ (o, k)).1 = η.1 := congrArg Subtype.val hk
    rw [gammaPerpEquiv_apply] at h3
    rw [← h2, h3, h1]
  have hη_eq : η.1 = expSystemChar mod γ hγ 1 k := by
    have h3 : (gammaPerpEquiv mod τ hτ χLift hχLift hγ (o, k)).1 = η.1 := congrArg Subtype.val hk
    rw [gammaPerpEquiv_apply, ho,
      show χLift 1 = (1 : PontryaginDual G) from map_one (extendNormOneChar mod τ hτ)] at h3
    exact h3.symm
  have hψ_diff : ψ * ψ₀⁻¹ = ζ ^ k := by
    apply (quotientDualEquivGammaPerp γ).injective
    apply Subtype.ext
    change η.1 = (quotientDualEquivGammaPerp γ (ζ ^ k)).1
    have h1 : (quotientDualEquivGammaPerp γ (ζ ^ k)).1 = (expSystemChar mod γ hγ 1 1) ^ k := by
      rw [map_zpow]
      have hz1 : (quotientDualEquivGammaPerp γ ζ).1 = expSystemChar mod γ hγ 1 1 := by
        apply PontryaginDual.ext; intro x
        rw [quotientDualEquivGammaPerp_apply, expSystemQuotChar_mk]
      change (((quotientDualEquivGammaPerp γ ζ : gammaPerp γ) ^ k : gammaPerp γ) :
        PontryaginDual G) = _
      rw [Subgroup.coe_zpow, hz1]
    have hzpow : (expSystemChar mod γ hγ 1 1) ^ k = expSystemChar mod γ hγ 1 k := by
      have hzpow_eval : ∀ (χ₀ : PontryaginDual G) (m : ℤ) (x : G), (χ₀ ^ m) x = (χ₀ x) ^ m :=
        fun χ₀ m x ↦ by
          have hnat : ∀ n : ℕ, (χ₀ ^ n) x = (χ₀ x) ^ n := fun n ↦ by
            induction n with
            | zero => simp
            | succ n ih => rw [pow_succ, pow_succ, PontryaginDual.mul_apply, ih]
          cases m with
          | ofNat n => simpa using hnat n
          | negSucc n => rw [zpow_negSucc, zpow_negSucc, PontryaginDual.inv_apply, hnat (n + 1)]
      apply PontryaginDual.ext; intro x
      rw [hzpow_eval]
      change (1 * PontryaginDual.map mod (posRealChar (-(t0Char mod γ hγ 1) +
        2 * Real.pi * (1 : ℤ) / Real.log (normVal mod γ)))) x ^ k =
        (1 * PontryaginDual.map mod (posRealChar (-(t0Char mod γ hγ 1) +
        2 * Real.pi * k / Real.log (normVal mod γ)))) x
      rw [t0Char_one, neg_zero, zero_add, zero_add, Int.cast_one, mul_one, one_mul, one_mul,
        PontryaginDual.map_apply, PontryaginDual.map_apply, posRealChar_apply, posRealChar_apply,
        ← Circle.exp_zsmul, zsmul_eq_mul]
      congr 1; ring
    rw [hη_eq, h1, hzpow]
  have hψ_eq : ψ = ψ₀ * ζ ^ k := (eq_mul_of_mul_inv_eq hψ_diff).trans (mul_comm _ _)
  have hζk_mem : ζ ^ k ∈ fgSubgroup S_quot := Subgroup.zpow_mem _ (subset_fgSubgroup hζ_mem) k
  refine ⟨hψ_eq ▸ Subgroup.mul_mem _ hψ₀_mem hζk_mem, ?_⟩
  have hwl_ψ₀ : wordLen S_quot ψ₀ ≤ wordLen S ω := by
    calc wordLen S_quot ψ₀
        ≤ ∑ s : S, (n s).natAbs * wordLen S_quot (σ s.1) :=
          wordLen_finset_prod_zpow_le_aux Finset.univ (fun s : S ↦ σ s.1)
            (fun s _ ↦ subset_fgSubgroup (hσ_mem s)) n
      _ ≤ ∑ s : S, (n s).natAbs * 1 := Finset.sum_le_sum fun s _ ↦
          Nat.mul_le_mul_left _ (wordLen_mem_self (hσ_mem s))
      _ = wordLen S ω := by simpa using hsum
  have hwl_ζk : wordLen S_quot (ζ ^ k) ≤ k.natAbs := by
    have h := wordLen_finset_prod_zpow_le_aux Finset.univ (fun _ : Unit ↦ ζ)
      (fun _ _ ↦ subset_fgSubgroup hζ_mem) (fun _ ↦ k)
    simpa using h.trans (Nat.mul_le_mul_left k.natAbs (wordLen_mem_self hζ_mem))
  have hwl_tot : wordLen S_quot ψ ≤ wordLen S ω + k.natAbs :=
    hψ_eq ▸ (wordLen_mul_le hψ₀_mem hζk_mem).trans (Nat.add_le_add hwl_ψ₀ hwl_ζk)
  let x0Q : PontryaginDual (G ⧸ gammaSubgroup γ) → ℝ :=
    fun η ↦ x0Char τ (quotientDualEquivGammaPerp γ η).1
  have hx0_mul : ∀ η₁ η₂ : PontryaginDual (G ⧸ gammaSubgroup γ),
      x0Q (η₁ * η₂) = x0Q η₁ + x0Q η₂ := fun η₁ η₂ ↦ by
    dsimp only [x0Q]
    rw [map_mul, Subgroup.coe_mul, x0Char_mul]
  have hx0_zpow : ∀ (η : PontryaginDual (G ⧸ gammaSubgroup γ)) (m : ℤ),
      x0Q (η ^ m) = (m : ℝ) * x0Q η := fun η m ↦ by
    let f : PontryaginDual (G ⧸ gammaSubgroup γ) →* Multiplicative ℝ :=
      { toFun := fun q ↦ Multiplicative.ofAdd (x0Q q)
        map_one' := by simp [x0Q]
        map_mul' := fun q₁ q₂ ↦ by simp [hx0_mul, ofAdd_add] }
    have hz := congrArg Multiplicative.toAdd (map_zpow f η m)
    simpa [f, toAdd_zpow, zsmul_eq_mul] using hz
  have hx0_σ : ∀ s : PontryaginDual (normOneSubgroup mod),
      |x0Q (σ s)| ≤ 2 * Real.pi / Real.log (normVal mod γ) := fun s ↦ by
    dsimp only [x0Q]
    have hG : (quotientDualEquivGammaPerp γ (σ s)).1 =
        expSystemChar mod γ hγ (extendNormOneChar mod τ hτ s) 0 := by
      apply PontryaginDual.ext; intro x
      rw [quotientDualEquivGammaPerp_apply, expSystemQuotChar_mk]
    rw [hG]
    change |x0Char τ (extendNormOneChar mod τ hτ s * PontryaginDual.map mod (posRealChar
      (-(t0Char mod γ hγ (extendNormOneChar mod τ hτ s)) +
        2 * Real.pi * (0 : ℤ) / Real.log (normVal mod γ))))| ≤ _
    rw [x0Char_mul_map_posRealChar mod τ hτ]
    have hx0_ext : x0Char τ (extendNormOneChar mod τ hτ s) = 0 :=
      (x0Char_unique τ (extendNormOneChar mod τ hτ s)
        (by rw [extendNormOneChar_comp_section, posRealChar_zero])).symm
    rw [hx0_ext, Int.cast_zero, mul_zero, zero_div, add_zero, zero_add, abs_neg]
    have ht0 := t0Char_mem_Ico mod γ hγ (extendNormOneChar mod τ hτ s)
    rw [abs_of_nonneg ht0.1]
    exact ht0.2.le
  have hx0_ψ₀ : |x0Q ψ₀| ≤ (2 * Real.pi / Real.log (normVal mod γ)) * (wordLen S ω : ℝ) := by
    have h1 : x0Q ψ₀ = ∑ s : S, (n s : ℝ) * x0Q (σ s.1) := by
      let f : PontryaginDual (G ⧸ gammaSubgroup γ) →* Multiplicative ℝ :=
        { toFun := fun q ↦ Multiplicative.ofAdd (x0Q q)
          map_one' := by simp [x0Q]
          map_mul' := fun q₁ q₂ ↦ by simp [hx0_mul, ofAdd_add] }
      have hprod' := congrArg Multiplicative.toAdd
        (map_prod f (fun s : S ↦ σ s.1 ^ n s) Finset.univ)
      rw [toAdd_prod] at hprod'
      change x0Q ψ₀ = _ at hprod'
      rw [hprod']
      exact Finset.sum_congr rfl fun s _ ↦ by
        have hz := congrArg Multiplicative.toAdd (map_zpow f (σ s.1) (n s))
        simpa [f, toAdd_zpow, zsmul_eq_mul] using hz
    rw [h1]
    calc |∑ s : S, (n s : ℝ) * x0Q (σ s.1)|
        ≤ ∑ s : S, |(n s : ℝ) * x0Q (σ s.1)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s : S, ((n s).natAbs : ℝ) * |x0Q (σ s.1)| := Finset.sum_congr rfl fun s _ ↦ by
          rw [abs_mul, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      _ ≤ ∑ s : S, ((n s).natAbs : ℝ) * (2 * Real.pi / Real.log (normVal mod γ)) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hx0_σ s.1) (Nat.cast_nonneg _)
      _ = (2 * Real.pi / Real.log (normVal mod γ)) * (wordLen S ω : ℝ) := by
          rw [← Finset.sum_mul, mul_comm]; congr 1; exact_mod_cast hsum
  have hx0_ζ : x0Q ζ = 2 * Real.pi / Real.log (normVal mod γ) := by
    dsimp only [x0Q]
    have h1 : (quotientDualEquivGammaPerp γ ζ).1 = expSystemChar mod γ hγ 1 1 := by
      apply PontryaginDual.ext; intro x
      rw [quotientDualEquivGammaPerp_apply, expSystemQuotChar_mk]
    rw [h1, x0Char_expSystemChar_one_one mod τ hτ hγ]
  have hx0_split : x0Q ψ = x0Q ψ₀ + (k : ℝ) * (2 * Real.pi / Real.log (normVal mod γ)) := by
    rw [hψ_eq, hx0_mul, hx0_zpow, hx0_ζ]
  have hlog_pos : 0 < Real.log (normVal mod γ) := Real.log_pos hγ
  have hfreq_pos : 0 < 2 * Real.pi / Real.log (normVal mod γ) := div_pos (by positivity) hlog_pos
  have hk_bound : (k.natAbs : ℝ) ≤
      (Real.log (normVal mod γ) / (2 * Real.pi)) * |x0Q ψ| + (wordLen S ω : ℝ) := by
    have h1 : (k.natAbs : ℝ) * (2 * Real.pi / Real.log (normVal mod γ)) =
        |(k : ℝ) * (2 * Real.pi / Real.log (normVal mod γ))| := by
      rw [abs_mul, abs_of_pos hfreq_pos, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have h2 : |(k : ℝ) * (2 * Real.pi / Real.log (normVal mod γ))| = |x0Q ψ - x0Q ψ₀| := by
      rw [hx0_split]; ring_nf
    have h3 : |x0Q ψ - x0Q ψ₀| ≤ |x0Q ψ| + |x0Q ψ₀| := abs_sub _ _
    have h4 : (k.natAbs : ℝ) * (2 * Real.pi / Real.log (normVal mod γ)) ≤
        |x0Q ψ| + (2 * Real.pi / Real.log (normVal mod γ)) * (wordLen S ω : ℝ) := by
      linarith [h1, h2, h3, hx0_ψ₀]
    have h5 := mul_le_mul_of_nonneg_left h4
      (div_nonneg hlog_pos.le (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
    have hcancel1 : (Real.log (normVal mod γ) / (2 * Real.pi)) *
        (2 * Real.pi / Real.log (normVal mod γ)) = 1 := by
      field_simp [hlog_pos.ne', Real.pi_ne_zero]
    calc (k.natAbs : ℝ)
        = (Real.log (normVal mod γ) / (2 * Real.pi)) *
            ((k.natAbs : ℝ) * (2 * Real.pi / Real.log (normVal mod γ))) := by
          rw [mul_left_comm, hcancel1, mul_one]
      _ ≤ (Real.log (normVal mod γ) / (2 * Real.pi)) *
            (|x0Q ψ| + (2 * Real.pi / Real.log (normVal mod γ)) * (wordLen S ω : ℝ)) := h5
      _ = (Real.log (normVal mod γ) / (2 * Real.pi)) * |x0Q ψ| + (wordLen S ω : ℝ) := by
          rw [mul_add, ← mul_assoc, hcancel1, one_mul]
  have hwlR : (wordLen S_quot ψ : ℝ) ≤ (wordLen S ω : ℝ) + (k.natAbs : ℝ) := by
    exact_mod_cast hwl_tot
  set a : ℝ := 1 + (wordLen S ω : ℝ)
  set b : ℝ := |x0Q ψ|
  set c : ℝ := Real.log (normVal mod γ) / (2 * Real.pi)
  have ha1 : 1 ≤ a := by linarith [Nat.cast_nonneg (α := ℝ) (wordLen S ω)]
  have hb0 : 0 ≤ b := abs_nonneg _
  have hc0 : 0 ≤ c := div_nonneg hlog_pos.le (by positivity)
  have hcb : c * b ≤ c * a * (1 + b) := by
    calc c * b ≤ c * (a * b) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hb0 ha1) hc0
      _ ≤ c * (a * (1 + b)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) hc0
      _ = c * a * (1 + b) := by ring
  have h2a : 2 * a ≤ 2 * a * (1 + b) := by nlinarith
  nlinarith

/-- Step-level rapid decay bound for `compactFourierCoeff (periodizeQuot γ φ)`. -/
private theorem isRapidDecayOn_periodizeQuot_step (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    {γ : G} (hγ : 1 < normVal mod γ) (S : Finset (PontryaginDual (normOneSubgroup mod)))
    (φ : ExpSchwartzModulatedStep mod τ hτ S) :
    let _ := t2Space_gammaQuotient mod hγ
    let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    IsRapidDecayOn (quotSupportLift mod τ hτ hγ S) (compactFourierCoeff (periodizeQuot γ φ)) ∧
      ∀ (d : ℕ) (ψ : fgSubgroup (quotSupportLift mod τ hτ hγ S)),
        (1 + (wordLen (quotSupportLift mod τ hτ hγ S) ψ.1 : ℝ)) ^ d *
          ‖compactFourierCoeff (periodizeQuot γ φ) ψ.1‖ ≤
          ((Real.log (normVal mod γ))⁻¹ *
            (2 * (2 + Real.log (normVal mod γ) / (2 * Real.pi))) ^ d * 2) *
            (expModStepSeminorm mod τ hτ S d 1 0 φ + expModStepSeminorm mod τ hτ S d 1 d φ) := by
  let _ := t2Space_gammaQuotient mod hγ
  let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  let φFull : ExpSchwartzModulated mod τ hτ := ExpSchwartzModulated.ofStep S φ
  let S_quot := quotSupportLift mod τ hτ hγ S
  have hlogγ : 0 < Real.log (normVal mod γ) := Real.log_pos hγ
  let c : ℝ := 2 + Real.log (normVal mod γ) / (2 * Real.pi)
  have hc0 : 0 ≤ c := by positivity
  have hbound : ∀ (d : ℕ) (ψ : PontryaginDual (G ⧸ gammaSubgroup γ)),
      (1 + (wordLen S_quot ψ : ℝ)) ^ d * ‖compactFourierCoeff (periodizeQuot γ φ) ψ‖ ≤
        ((Real.log (normVal mod γ))⁻¹ * (2 * c) ^ d * 2) *
          (expModStepSeminorm mod τ hτ S d 1 0 φ + expModStepSeminorm mod τ hτ S d 1 d φ) := by
    intro d ψ
    change (1 + (wordLen S_quot ψ : ℝ)) ^ d * ‖compactFourierCoeff (periodizeQuot γ φFull) ψ‖ ≤ _
    by_cases hω : restrictNormOne mod (quotientDualEquivGammaPerp γ ψ).1 ∈ fgSubgroup S
    · let ω := restrictNormOne mod (quotientDualEquivGammaPerp γ ψ).1
      let ξ := x0Char τ (quotientDualEquivGammaPerp γ ψ).1
      have hwl := (quotSupportLift_spec mod τ hτ hγ S ψ hω).2
      have hpow_wl : (1 + (wordLen S_quot ψ : ℝ)) ^ d ≤
          c ^ d * (1 + (wordLen S ω : ℝ)) ^ d * (1 + |ξ|) ^ d := by
        rw [← mul_pow, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hwl d
      have h1ξ : (1 + |ξ|) ^ d ≤ (2 : ℝ) ^ d * (1 + |ξ| ^ d) := by
        by_cases h : |ξ| ≤ 1
        · calc (1 + |ξ|) ^ d ≤ (1 + 1) ^ d := by gcongr
            _ = (2 : ℝ) ^ d * 1 := by ring
            _ ≤ (2 : ℝ) ^ d * (1 + |ξ| ^ d) := by gcongr; linarith [pow_nonneg (abs_nonneg ξ) d]
        · push Not at h
          calc (1 + |ξ|) ^ d ≤ (|ξ| + |ξ|) ^ d := by gcongr
            _ = (2 : ℝ) ^ d * |ξ| ^ d := by rw [← two_mul, mul_pow]
            _ ≤ (2 : ℝ) ^ d * (1 + |ξ| ^ d) := by gcongr; linarith
      have hint_bound : (1 + (wordLen S ω : ℝ)) ^ d * (1 + |ξ| ^ d) *
          ‖∫ u : ℝ, fiberFourierMode mod τ φFull ω u * Complex.exp (-Complex.I * ξ * u)‖ ≤
          2 * (expModStepSeminorm mod τ hτ S d 1 0 φ + expModStepSeminorm mod τ hτ S d 1 d φ) := by
        let f := φ.mode ω
        have h0 := f.pow_abs_mul_norm_integral_mul_cexp_le 0 ξ
        have hd := f.pow_abs_mul_norm_integral_mul_cexp_le d ξ
        rw [pow_zero, one_mul] at h0
        have hsem0 : (1 + (wordLen S ω : ℝ)) ^ d * expSeminorm 1 0 f ≤
            expModStepSeminorm mod τ hτ S d 1 0 φ := by
          rw [expSeminorm_apply, Real.mul_iSup_of_nonneg (by positivity)]
          refine ciSup_le fun u ↦ ?_
          rw [← mul_assoc]
          exact weight_mul_norm_iteratedDeriv_le_expModStepSeminorm φ d 1 0 ⟨ω, hω⟩ u
        have hsemd : (1 + (wordLen S ω : ℝ)) ^ d * expSeminorm 1 d f ≤
            expModStepSeminorm mod τ hτ S d 1 d φ := by
          rw [expSeminorm_apply, Real.mul_iSup_of_nonneg (by positivity)]
          refine ciSup_le fun u ↦ ?_
          rw [← mul_assoc]
          exact weight_mul_norm_iteratedDeriv_le_expModStepSeminorm φ d 1 d ⟨ω, hω⟩ u
        have hsum : (1 + |ξ| ^ d) * ‖∫ u : ℝ, f u * Complex.exp (-Complex.I * ξ * u)‖ ≤
            2 * (expSeminorm 1 0 f + expSeminorm 1 d f) := by
          rw [add_mul, one_mul]; linarith
        calc (1 + (wordLen S ω : ℝ)) ^ d * (1 + |ξ| ^ d) *
              ‖∫ u : ℝ, f u * Complex.exp (-Complex.I * ξ * u)‖
            = (1 + (wordLen S ω : ℝ)) ^ d *
                ((1 + |ξ| ^ d) * ‖∫ u : ℝ, f u * Complex.exp (-Complex.I * ξ * u)‖) := by ring
          _ ≤ (1 + (wordLen S ω : ℝ)) ^ d * (2 * (expSeminorm 1 0 f + expSeminorm 1 d f)) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = 2 * ((1 + (wordLen S ω : ℝ)) ^ d * expSeminorm 1 0 f +
                (1 + (wordLen S ω : ℝ)) ^ d * expSeminorm 1 d f) := by ring
          _ ≤ 2 * (expModStepSeminorm mod τ hτ S d 1 0 φ +
                expModStepSeminorm mod τ hτ S d 1 d φ) := by gcongr
      rw [compactFourierCoeff_periodizeQuot mod τ hτ hγ φFull ψ, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogγ]
      calc (1 + (wordLen S_quot ψ : ℝ)) ^ d *
            ((Real.log (normVal mod γ))⁻¹ *
              ‖∫ u : ℝ, fiberFourierMode mod τ φFull ω u * Complex.exp (-Complex.I * ξ * u)‖)
          ≤ (c ^ d * (1 + (wordLen S ω : ℝ)) ^ d * ((2 : ℝ) ^ d * (1 + |ξ| ^ d))) *
              ((Real.log (normVal mod γ))⁻¹ *
                ‖∫ u : ℝ, fiberFourierMode mod τ φFull ω u *
                  Complex.exp (-Complex.I * ξ * u)‖) := by
            gcongr; exact hpow_wl.trans (mul_le_mul_of_nonneg_left h1ξ (by positivity))
        _ = (Real.log (normVal mod γ))⁻¹ * (2 * c) ^ d *
              ((1 + (wordLen S ω : ℝ)) ^ d * (1 + |ξ| ^ d) *
                ‖∫ u : ℝ, fiberFourierMode mod τ φFull ω u *
                  Complex.exp (-Complex.I * ξ * u)‖) := by
            rw [mul_pow]; ring
        _ ≤ ((Real.log (normVal mod γ))⁻¹ * (2 * c) ^ d * 2) *
              (expModStepSeminorm mod τ hτ S d 1 0 φ + expModStepSeminorm mod τ hτ S d 1 d φ) := by
            calc _ ≤ (Real.log (normVal mod γ))⁻¹ * (2 * c) ^ d *
                    (2 * (expModStepSeminorm mod τ hτ S d 1 0 φ +
                      expModStepSeminorm mod τ hτ S d 1 d φ)) :=
                  mul_le_mul_of_nonneg_left hint_bound (by positivity)
              _ = _ := by ring
    · rw [compactFourierCoeff_periodizeQuot mod τ hτ hγ φFull ψ]
      have hmode0 : fiberFourierMode mod τ φFull
          (restrictNormOne mod (quotientDualEquivGammaPerp γ ψ).1) = 0 :=
        funext fun u ↦ φ.isStep.2.1 _ hω u
      rw [hmode0]
      simp only [Pi.zero_apply, zero_mul, integral_zero, mul_zero, norm_zero]
      exact mul_nonneg (by positivity) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
  refine ⟨⟨fun ψ hψ ↦ ?_, fun d ↦ ⟨_, fun ψ _ ↦ hbound d ψ⟩⟩, fun d ψ ↦ hbound d ψ.1⟩
  change compactFourierCoeff (periodizeQuot γ φFull) ψ = 0
  rw [compactFourierCoeff_periodizeQuot mod τ hτ hγ φFull ψ]
  have hω : restrictNormOne mod (quotientDualEquivGammaPerp γ ψ).1 ∉ fgSubgroup S := fun h ↦
    hψ (quotSupportLift_spec mod τ hτ hγ S ψ h).1
  have hmode0 : fiberFourierMode mod τ φFull
      (restrictNormOne mod (quotientDualEquivGammaPerp γ ψ).1) = 0 :=
    funext fun u ↦ φ.isStep.2.1 _ hω u
  simp [hmode0]

/-- For every `φ : ExpSchwartzModulated mod τ hτ`, its periodization `periodizeQuot γ φ`
belongs to `CompactSchwartz (G ⧸ gammaSubgroup γ)`. -/
theorem isCompactSchwartz_periodizeQuot (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    {γ : G} (hγ : 1 < normVal mod γ) (φ : ExpSchwartzModulated mod τ hτ) :
    let _ := t2Space_gammaQuotient mod hγ
    let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    IsCompactSchwartz (periodizeQuot γ φ) := by
  let _ := t2Space_gammaQuotient mod hγ
  let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  obtain ⟨S, hS⟩ := φ.isExpSchwartz
  let φS : ExpSchwartzModulatedStep mod τ hτ S := ⟨φ.toFun, hS⟩
  exact ⟨continuous_periodizeQuot hγ φ.continuous φ.hasExpDecay,
    quotSupportLift mod τ hτ hγ S,
    (isRapidDecayOn_periodizeQuot_step mod τ hτ hγ S φS).1⟩

/-- **The $\gamma^{\mathbb{Z}}$-periodization operator $\Phi_\gamma$** as a continuous linear map
`ExpSchwartzModulated mod τ hτ →L[ℂ] CompactSchwartz (G ⧸ gammaSubgroup γ)`. -/
def periodizeCLM (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    {γ : G} (hγ : 1 < normVal mod γ) :
    let _ := t2Space_gammaQuotient mod hγ
    let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    ExpSchwartzModulated mod τ hτ →L[ℂ] CompactSchwartz (G ⧸ gammaSubgroup γ) := by
  classical
  let _ := t2Space_gammaQuotient mod hγ
  let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  let f : ExpSchwartzModulated mod τ hτ →ₗ[ℂ] CompactSchwartz (G ⧸ gammaSubgroup γ) :=
    { toFun := fun φ ↦ ⟨periodizeQuot γ φ, isCompactSchwartz_periodizeQuot mod τ hτ hγ φ⟩
      map_add' := fun φ₁ φ₂ ↦ CompactSchwartz.ext_of_forall fun q ↦ by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        change periodizeQuot γ (φ₁ + φ₂) (x : G ⧸ gammaSubgroup γ) =
          periodizeQuot γ φ₁ (x : G ⧸ gammaSubgroup γ) +
            periodizeQuot γ φ₂ (x : G ⧸ gammaSubgroup γ)
        rw [periodizeQuot_mk, periodizeQuot_mk, periodizeQuot_mk]
        exact periodizeFun_add hγ φ₁.hasExpDecay φ₂.hasExpDecay x
      map_smul' := fun c φ ↦ CompactSchwartz.ext_of_forall fun q ↦ by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        change periodizeQuot γ (c • φ) (x : G ⧸ gammaSubgroup γ) =
          c * periodizeQuot γ φ (x : G ⧸ gammaSubgroup γ)
        rw [periodizeQuot_mk, periodizeQuot_mk]
        exact periodizeFun_smul γ c φ x }
  have hlogγ : 0 < Real.log (normVal mod γ) := Real.log_pos hγ
  let c : ℝ := 2 + Real.log (normVal mod γ) / (2 * Real.pi)
  have hf_cont : Continuous f :=
    (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (fun S : Finset (PontryaginDual (normOneSubgroup mod)) ↦
        (ExpSchwartzModulated.ofStep S).restrictScalars ℝ) f).mpr fun S ↦ by
      let S_quot := quotSupportLift mod τ hτ hγ S
      let stepLM : ExpSchwartzModulatedStep mod τ hτ S →ₗ[ℂ] DiscreteSchwartzStep S_quot :=
        { toFun := fun φ ↦
            ⟨compactFourierCoeff (periodizeQuot γ φ),
              (isRapidDecayOn_periodizeQuot_step mod τ hτ hγ S φ).1⟩
          map_add' := fun φ₁ φ₂ ↦ DiscreteSchwartzStep.ext_of_forall fun ψ ↦ by
            have hadd := congrArg (fun x : CompactSchwartz (G ⧸ gammaSubgroup γ) ↦
              compactFourierCoeff x ψ)
              (f.map_add (ExpSchwartzModulated.ofStep S φ₁) (ExpSchwartzModulated.ofStep S φ₂))
            rw [← map_add (ExpSchwartzModulated.ofStep S) φ₁ φ₂] at hadd
            change compactFourierCoeff (f (ExpSchwartzModulated.ofStep S (φ₁ + φ₂))) ψ =
              compactFourierCoeff (f (ExpSchwartzModulated.ofStep S φ₁)) ψ +
                compactFourierCoeff (f (ExpSchwartzModulated.ofStep S φ₂)) ψ
            rw [hadd, show (f (ExpSchwartzModulated.ofStep S φ₁) +
                f (ExpSchwartzModulated.ofStep S φ₂)).toFun =
                ⇑(f (ExpSchwartzModulated.ofStep S φ₁)) +
                  ⇑(f (ExpSchwartzModulated.ofStep S φ₂)) from rfl]
            exact compactFourierCoeff_add
              (f (ExpSchwartzModulated.ofStep S φ₁)).continuous
              (f (ExpSchwartzModulated.ofStep S φ₂)).continuous ψ
          map_smul' := fun a φ ↦ DiscreteSchwartzStep.ext_of_forall fun ψ ↦ by
            have hsmul := congrArg (fun x : CompactSchwartz (G ⧸ gammaSubgroup γ) ↦
              compactFourierCoeff x ψ)
              (f.map_smul a (ExpSchwartzModulated.ofStep S φ))
            rw [← map_smul (ExpSchwartzModulated.ofStep S) a φ] at hsmul
            change compactFourierCoeff (f (ExpSchwartzModulated.ofStep S (a • φ))) ψ =
              a * compactFourierCoeff (f (ExpSchwartzModulated.ofStep S φ)) ψ
            rw [hsmul, show (a • f (ExpSchwartzModulated.ofStep S φ)).toFun =
                a • ⇑(f (ExpSchwartzModulated.ofStep S φ)) from rfl]
            exact compactFourierCoeff_smul a (f (ExpSchwartzModulated.ofStep S φ)) ψ }
      have hstep_cont : Continuous stepLM :=
        (ExpSchwartzModulatedStep.withSeminorms_expModStepSeminorm (mod := mod) (τ := τ)
          (hτ := hτ) (S := S)).continuous_of_isBounded
          (DiscreteSchwartzStep.withSeminorms_stepSeminorm S_quot) stepLM fun d ↦ by
          let K : ℝ := (Real.log (normVal mod γ))⁻¹ * (2 * c) ^ d * 2
          refine ⟨{(d, 1, 0), (d, 1, d)}, ⟨2 * K, by positivity⟩, fun φ ↦ ?_⟩
          simp only [Seminorm.comp_apply]
          change stepSeminorm S_quot d (stepLM φ) ≤ (2 * K) *
            (({(d, 1, 0), (d, 1, d)} : Finset (ℕ × ℕ × ℕ)).sup
              (fun i ↦ expModStepSeminorm mod τ hτ S i.1 i.2.1 i.2.2)) φ
          rw [stepSeminorm_apply]
          refine ciSup_le fun ψ ↦ ?_
          have h1 := (isRapidDecayOn_periodizeQuot_step mod τ hτ hγ S φ).2 d ψ
          have hs0 : expModStepSeminorm mod τ hτ S d 1 0 φ ≤
              (({(d, 1, 0), (d, 1, d)} : Finset (ℕ × ℕ × ℕ)).sup
                (fun i ↦ expModStepSeminorm mod τ hτ S i.1 i.2.1 i.2.2)) φ :=
            Seminorm.le_finset_sup_apply
              (p := fun i : ℕ × ℕ × ℕ ↦ expModStepSeminorm mod τ hτ S i.1 i.2.1 i.2.2)
              (i := (d, 1, 0)) (Finset.mem_insert_self _ _)
          have hsd : expModStepSeminorm mod τ hτ S d 1 d φ ≤
              (({(d, 1, 0), (d, 1, d)} : Finset (ℕ × ℕ × ℕ)).sup
                (fun i ↦ expModStepSeminorm mod τ hτ S i.1 i.2.1 i.2.2)) φ :=
            Seminorm.le_finset_sup_apply
              (p := fun i : ℕ × ℕ × ℕ ↦ expModStepSeminorm mod τ hτ S i.1 i.2.1 i.2.2)
              (i := (d, 1, d)) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          calc (1 + (wordLen S_quot ψ.1 : ℝ)) ^ d * ‖stepLM φ ψ.1‖
              ≤ K * (expModStepSeminorm mod τ hτ S d 1 0 φ +
                  expModStepSeminorm mod τ hτ S d 1 d φ) := h1
            _ ≤ K * (2 * (({(d, 1, 0), (d, 1, d)} : Finset (ℕ × ℕ × ℕ)).sup
                  (fun i ↦ expModStepSeminorm mod τ hτ S i.1 i.2.1 i.2.2)) φ) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = (2 * K) * _ := by ring
      have hfac : (fun φ : ExpSchwartzModulatedStep mod τ hτ S ↦
          f (ExpSchwartzModulated.ofStep S φ)) =
          compactFourierCLE.symm ∘ DiscreteSchwartz.ofStepCLM S_quot ∘ stepLM := by
        funext φ
        apply compactFourierCLE.injective
        rw [Function.comp_apply, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
        refine DiscreteSchwartz.ext_of_forall fun ψ ↦ rfl
      change Continuous (fun φ : ExpSchwartzModulatedStep mod τ hτ S ↦
        f (ExpSchwartzModulated.ofStep S φ))
      rw [hfac]
      exact compactFourierCLE.symm.continuous.comp
        ((DiscreteSchwartz.ofStepCLM S_quot).continuous.comp hstep_cont)
  exact { __ := f, cont := hf_cont }

@[simp]
theorem periodizeCLM_apply (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    {γ : G} (hγ : 1 < normVal mod γ) (φ : ExpSchwartzModulated mod τ hτ)
    (q : G ⧸ gammaSubgroup γ) :
    periodizeCLM mod τ hτ hγ φ q = periodizeQuot γ φ q :=
  rfl

@[simp]
theorem periodizeCLM_apply_mk (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    {γ : G} (hγ : 1 < normVal mod γ) (φ : ExpSchwartzModulated mod τ hτ) (x : G) :
    periodizeCLM mod τ hτ hγ φ (x : G ⧸ gammaSubgroup γ) = periodizeFun γ φ x :=
  rfl

/-- **Section independence of $\Phi_\gamma$**: `periodizeCLM` commutes with
`ExpSchwartzModulated.changeSectionCLE`. -/
theorem periodizeCLM_changeSectionCLE (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ₁ τ₂ : ℝ≥0ˣ →ₜ* G) (hτ₁ : Function.RightInverse τ₁ mod)
    (hτ₂ : Function.RightInverse τ₂ mod) {γ : G} (hγ : 1 < normVal mod γ)
    (φ : ExpSchwartzModulated mod τ₁ hτ₁) :
    periodizeCLM mod τ₂ hτ₂ hγ (ExpSchwartzModulated.changeSectionCLE τ₁ τ₂ hτ₁ hτ₂ φ) =
      periodizeCLM mod τ₁ hτ₁ hγ φ := by
  let _ := t2Space_gammaQuotient mod hγ
  let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  exact CompactSchwartz.ext_of_forall fun _ ↦ rfl

omit [T2Space G] in
/-- **Section independence of the quotient Haar measure**: `quotientHaarMeasure`
does not depend on the choice of section `τ`. -/
theorem quotientHaarMeasure_eq_of_section (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ₁ τ₂ : ℝ≥0ˣ →ₜ* G) (hτ₁ : Function.RightInverse τ₁ mod)
    (hτ₂ : Function.RightInverse τ₂ mod)
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure] (γ : G) :
    quotientHaarMeasure mod τ₁ hτ₁ μ₁ γ = quotientHaarMeasure mod τ₂ hτ₂ μ₁ γ := by
  change Measure.map (QuotientGroup.mk' (gammaSubgroup γ))
      ((modulatedHaarMeasure mod τ₁ hτ₁ μ₁).restrict (fundamentalDomain mod γ)) =
    Measure.map (QuotientGroup.mk' (gammaSubgroup γ))
      ((modulatedHaarMeasure mod τ₂ hτ₂ μ₁).restrict (fundamentalDomain mod γ))
  rw [modulatedHaarMeasure_eq_of_section]

end PeriodizeCLMSection

/-! ### $\chi|_{G^1}$-Homogeneous Periodization $\Phi_{\gamma,\chi}$ -/

section PeriodizeCharCLMSection

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The $\chi|_{G^1}$-homogeneous $\gamma^{\mathbb{Z}}$-periodization operator
$\Phi_{\gamma,\chi}$**, factored through the continuous isotypic projection as
`μ₁(G¹) • (isotypicProjCLM mod hγ (restrictNormOne mod χ)⁻¹).comp (periodizeCLM ...)`. -/
def periodizeCharCLM (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) {γ : G} (hγ : 1 < normVal mod γ)
    (χ : PontryaginDual G) :
    let _ := t2Space_gammaQuotient mod hγ
    let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    ExpSchwartzModulated mod τ hτ →L[ℂ] CompactSchwartz (G ⧸ gammaSubgroup γ) :=
  let _ := t2Space_gammaQuotient mod hγ
  let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  ((μ₁.real Set.univ : ℂ) • isotypicProjCLM mod hγ (restrictNormOne mod χ)⁻¹).comp
    (periodizeCLM mod τ hτ hγ)

/-- Factorization identity of `periodizeCharCLM` via `isotypicProjCLM` and `periodizeCLM`. -/
theorem periodizeCharCLM_eq_smul_isotypicProjCLM (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) {γ : G} (hγ : 1 < normVal mod γ)
    (χ : PontryaginDual G) (φ : ExpSchwartzModulated mod τ hτ) :
    periodizeCharCLM mod τ hτ μ₁ hγ χ φ =
      (μ₁.real Set.univ : ℂ) •
        isotypicProjCLM mod hγ (restrictNormOne mod χ)⁻¹ (periodizeCLM mod τ hτ hγ φ) :=
  rfl

/-- Pointwise evaluation of `periodizeCharCLM` agrees with `periodizeCharQuot`. -/
@[simp]
theorem periodizeCharCLM_apply (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure] {γ : G} (hγ : 1 < normVal mod γ)
    (χ : PontryaginDual G) (φ : ExpSchwartzModulated mod τ hτ)
    (q : G ⧸ gammaSubgroup γ) :
    periodizeCharCLM mod τ hτ μ₁ hγ χ φ q = periodizeCharQuot mod μ₁ γ χ φ q := by
  let _ := t2Space_gammaQuotient mod hγ
  let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  have : IsFiniteMeasure μ₁ := ⟨IsCompact.measure_lt_top isCompact_univ⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [periodizeCharCLM_eq_smul_isotypicProjCLM, CompactSchwartz.coe_smul, smul_eq_mul,
    isotypicProjCLM_apply_integral mod μ₁ hγ (restrictNormOne mod χ)⁻¹
      (periodizeCLM mod τ hτ hγ φ) (x : G ⧸ gammaSubgroup γ)]
  have hμ_pos : (0 : ℝ) < μ₁.real Set.univ :=
    ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top μ₁ Set.univ)
  rw [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hμ_pos.ne'), one_mul,
    periodizeCharQuot_mk, periodizeCharFun_eq_normOneProj_periodizeFun μ₁ hγ χ φ.continuous
      φ.hasExpDecay x]
  change _ = ∫ g : normOneSubgroup mod, (χ (g : G) : ℂ) * periodizeFun γ φ ((g : G) * x) ∂μ₁
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  dsimp only
  have hstar : star ((restrictNormOne mod χ)⁻¹ g : ℂ) = (χ (g : G) : ℂ) := by
    rw [PontryaginDual.inv_apply, restrictNormOne_apply, Circle.coe_inv_eq_conj]
    exact Complex.conj_conj _
  have hmk : ((g : G) : G ⧸ gammaSubgroup γ) * (x : G ⧸ gammaSubgroup γ) =
      (((g : G) * x : G) : G ⧸ gammaSubgroup γ) :=
    (QuotientGroup.mk_mul (N := gammaSubgroup γ) (g : G) x).symm
  rw [hstar, hmk, periodizeCLM_apply_mk]

/-- Evaluation of `periodizeCharCLM` on cosets recovers `periodizeCharFun`. -/
theorem periodizeCharCLM_apply_mk (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure] {γ : G} (hγ : 1 < normVal mod γ)
    (χ : PontryaginDual G) (φ : ExpSchwartzModulated mod τ hτ) (x : G) :
    periodizeCharCLM mod τ hτ μ₁ hγ χ φ (x : G ⧸ gammaSubgroup γ) =
      periodizeCharFun mod μ₁ γ χ φ x :=
  periodizeCharCLM_apply mod τ hτ μ₁ hγ χ φ (x : G ⧸ gammaSubgroup γ)

/-- For every `φ : ExpSchwartzModulated mod τ hτ`, `periodizeCharQuot mod μ₁ γ χ φ` belongs to
`CompactSchwartz (G ⧸ gammaSubgroup γ)`. -/
theorem isCompactSchwartz_periodizeCharQuot (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure] {γ : G} (hγ : 1 < normVal mod γ)
    (χ : PontryaginDual G) (φ : ExpSchwartzModulated mod τ hτ) :
    let _ := t2Space_gammaQuotient mod hγ
    let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    IsCompactSchwartz (periodizeCharQuot mod μ₁ γ χ φ) := by
  let _ := t2Space_gammaQuotient mod hγ
  let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  have hEq : periodizeCharQuot mod μ₁ γ χ φ = ⇑(periodizeCharCLM mod τ hτ μ₁ hγ χ φ) :=
    funext fun q ↦ (periodizeCharCLM_apply mod τ hτ μ₁ hγ χ φ q).symm
  rw [hEq]
  exact (periodizeCharCLM mod τ hτ μ₁ hγ χ φ).isCompactSchwartz

/-- `periodizeCharCLM` always maps into the `(restrictNormOne mod χ)⁻¹`-isotypic subspace of
`CompactSchwartz (G ⧸ gammaSubgroup γ)`. -/
theorem periodizeCharCLM_mem_isotypicSubspace (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) {γ : G} (hγ : 1 < normVal mod γ)
    (χ : PontryaginDual G) (φ : ExpSchwartzModulated mod τ hτ) :
    let _ := t2Space_gammaQuotient mod hγ
    let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    periodizeCharCLM mod τ hτ μ₁ hγ χ φ ∈
      isotypicSubspace mod hγ (restrictNormOne mod χ)⁻¹ := by
  let _ := t2Space_gammaQuotient mod hγ
  let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  rw [periodizeCharCLM_eq_smul_isotypicProjCLM]
  exact Submodule.smul_mem _ _ (isotypicProjCLM_mem mod hγ _ _)

/-- Left translation by `h ∈ normOneSubgroup mod` scales `periodizeCharCLM ... φ` by
`star (χ h)`. -/
theorem translateCLM_periodizeCharCLM_normOne (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) {γ : G} (hγ : 1 < normVal mod γ)
    (χ : PontryaginDual G) (φ : ExpSchwartzModulated mod τ hτ) (h : normOneSubgroup mod) :
    let _ := t2Space_gammaQuotient mod hγ
    let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    CompactSchwartz.translateCLM ((h : G) : G ⧸ gammaSubgroup γ)
        (periodizeCharCLM mod τ hτ μ₁ hγ χ φ) =
      star (χ (h : G) : ℂ) • periodizeCharCLM mod τ hτ μ₁ hγ χ φ := by
  let _ := t2Space_gammaQuotient mod hγ
  let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  refine CompactSchwartz.ext_of_forall fun q ↦ ?_
  rw [CompactSchwartz.translateCLM_apply, CompactSchwartz.coe_smul, smul_eq_mul]
  have hmem := periodizeCharCLM_mem_isotypicSubspace mod τ hτ μ₁ hγ χ φ h q
  have hstar : ((restrictNormOne mod χ)⁻¹ h : ℂ) = star (χ (h : G) : ℂ) := by
    rw [PontryaginDual.inv_apply, restrictNormOne_apply, Circle.coe_inv_eq_conj]; rfl
  rwa [hstar] at hmem

/-- Left translation by `h⁻¹` for `h ∈ normOneSubgroup mod` scales `periodizeCharCLM ... φ` by
`χ h`. -/
theorem translateCLM_inv_periodizeCharCLM_normOne (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) {γ : G} (hγ : 1 < normVal mod γ)
    (χ : PontryaginDual G) (φ : ExpSchwartzModulated mod τ hτ) (h : normOneSubgroup mod) :
    let _ := t2Space_gammaQuotient mod hγ
    let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    CompactSchwartz.translateCLM (((h : G)⁻¹ : G) : G ⧸ gammaSubgroup γ)
        (periodizeCharCLM mod τ hτ μ₁ hγ χ φ) =
      (χ (h : G) : ℂ) • periodizeCharCLM mod τ hτ μ₁ hγ χ φ := by
  let _ := t2Space_gammaQuotient mod hγ
  let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  have hres := translateCLM_periodizeCharCLM_normOne mod τ hτ μ₁ hγ χ φ h⁻¹
  have hstar : star (χ ((h⁻¹ : normOneSubgroup mod) : G) : ℂ) = (χ (h : G) : ℂ) := by
    change star (χ (h : G)⁻¹ : ℂ) = _
    rw [map_inv, Circle.coe_inv_eq_conj]; exact Complex.conj_conj _
  rw [hstar] at hres
  exact hres

/-- **Extension independence**: `periodizeCharCLM` depends on `χ` only through
`restrictNormOne mod χ`. -/
theorem periodizeCharCLM_eq_of_restrictNormOne_eq (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) {γ : G} (hγ : 1 < normVal mod γ)
    {χ₁ χ₂ : PontryaginDual G} (hχ : restrictNormOne mod χ₁ = restrictNormOne mod χ₂) :
    periodizeCharCLM mod τ hτ μ₁ hγ χ₁ = periodizeCharCLM mod τ hτ μ₁ hγ χ₂ := by
  change ((μ₁.real Set.univ : ℂ) • isotypicProjCLM mod hγ (restrictNormOne mod χ₁)⁻¹).comp
      (periodizeCLM mod τ hτ hγ) =
    ((μ₁.real Set.univ : ℂ) • isotypicProjCLM mod hγ (restrictNormOne mod χ₂)⁻¹).comp
      (periodizeCLM mod τ hτ hγ)
  rw [hχ]

/-- **Section independence**: `periodizeCharCLM` commutes with
`ExpSchwartzModulated.changeSectionCLE`. -/
theorem periodizeCharCLM_changeSectionCLE (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ₁ τ₂ : ℝ≥0ˣ →ₜ* G) (hτ₁ : Function.RightInverse τ₁ mod)
    (hτ₂ : Function.RightInverse τ₂ mod) (μ₁ : Measure (normOneSubgroup mod))
    {γ : G} (hγ : 1 < normVal mod γ) (χ : PontryaginDual G)
    (φ : ExpSchwartzModulated mod τ₁ hτ₁) :
    periodizeCharCLM mod τ₂ hτ₂ μ₁ hγ χ
        (ExpSchwartzModulated.changeSectionCLE τ₁ τ₂ hτ₁ hτ₂ φ) =
      periodizeCharCLM mod τ₁ hτ₁ μ₁ hγ χ φ := by
  let _ := t2Space_gammaQuotient mod hγ
  let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  rw [periodizeCharCLM_eq_smul_isotypicProjCLM, periodizeCLM_changeSectionCLE]
  rfl

end PeriodizeCharCLMSection

end LocallyConvex.PeriodicSchauder

