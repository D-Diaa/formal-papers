/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.NilfactorGowers.MajorArcApprox
public import PaperLib.Dynamics.NilfactorGowers.SmoothBump

import PaperLib.Dynamics.NilfactorGowers.ContPolyShort
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Smooth Band-Limiting Wrappers for Continuous Polynomial-Curve Multipliers

This module proves that applying the smooth cutoff `smoothBump d r` to a continuous integrable
function $F \in L^1(\mathbb{R}^d)$ with $\widehat{F} \in L^1(\mathbb{R}^d)$ yields a continuous
integrable function $G = T_{\mathrm{smoothBump}(d, r)} F$ with exact Fourier transform
$\widehat{G} = \mathrm{smoothBump}(d, r) \cdot \widehat{F} \in L^1(\mathbb{R}^d)$, and packages
unconditional band-limited $L^p(\mathbb{R}^d)$ square-function estimates for continuous
polynomial-curve multipliers across $1 < p < \infty$. All results are proved unconditionally under
standard Lean axioms.

## Main results

* `continuous_contMult_smoothBump`, `integrable_contMult_smoothBump`: continuity and $L^1$
  integrability of $T_{\mathrm{smoothBump}(d, r)} F$.
* `contFourier_contMult_smoothBump`, `integrable_contFourier_contMult_smoothBump`,
  `contMult_mul_smoothBump_eq`: exact Fourier transform and multiplier factorization identities for
  smooth band-limiting.
* `continuous_anisoGaussMult`, `norm_anisoGaussMult_le_one`: continuity and uniform bound for the
  anisotropic Gaussian multiplier `anisoGaussMult d k`.
* `exists_contPolyMult_dyadic_diff_smoothBump_sq_le`: uniform band-limited $L^p(\mathbb{R}^d)$
  square-function bound for dyadic subsequence differences of `contPolyMult`.
* `exists_contPolyMult_sub_anisoGauss_smoothBump_sq_le`: uniform band-limited $L^p(\mathbb{R}^d)$
  square-function bound for polynomial-minus-Gaussian dyadic differences.
* `exists_contPolyMult_shortStep_fin_smoothBump_sq_le`: exponentially decaying band-limited
  $L^p(\mathbb{R}^d)$ square-function bound for finite injective families of short-step
  differences at level $l$.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton Mathematical Series 43, Princeton University Press, 1993.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249, Springer,
  New York, 2014, doi:10.1007/978-1-4939-1194-3.
* R. L. Jones, A. Seeger, and J. Wright, *Strong variational and jump inequalities in harmonic
  analysis*, Trans. Amer. Math. Soc. (2008), doi:10.1090/s0002-9947-08-04538-8.
* M. Mirek, E. M. Stein, and B. Trojan, *$\ell^p(\mathbb{Z}^d)$-estimates for discrete operators of
  Radon type: Variational estimates*, Invent. Math. (2017), doi:10.1007/s00222-017-0718-4.
-/

open MeasureTheory
open scoped ENNReal NNReal BigOperators FourierTransform

open MeasureTheory.ContinuousPolyVar MeasureTheory.ContPolyCurve MeasureTheory.GaussSampling
  MeasureTheory.IonescuWainger MeasureTheory.MajorArcApprox

namespace PaperLib.Dynamics.NilfactorGowers

public section

/-! ### 1. Exact Band-Limiting Identity for `smoothBump d r` -/

/-- Continuity of `contMult (smoothBump d r) F` when `contFourier F ∈ L¹`. -/
@[fun_prop]
theorem continuous_contMult_smoothBump {d : ℕ} (r : ℝ) {F : (Fin d → ℝ) → ℂ}
    (hFhat : Integrable (contFourier F) volume) :
    Continuous (contMult (smoothBump d r) F) := by
  have hint : Integrable (fun ξ ↦ smoothBump d r ξ * contFourier F ξ) volume :=
    hFhat.norm.mono'
      ((continuous_smoothBump d r).aestronglyMeasurable.mul hFhat.aestronglyMeasurable)
      (ae_of_all _ fun ξ ↦ by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_smoothBump_le_one d r ξ))
  refine continuous_of_dominated (bound := fun ξ ↦ ‖smoothBump d r ξ * contFourier F ξ‖)
    (fun x ↦ hint.aestronglyMeasurable.mul (by fun_prop : Continuous fun ξ : Fin d → ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun ξ ↦ ?_) hint.norm (ae_of_all _ fun ξ ↦ by fun_prop)
  rw [norm_mul, show (∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) =
    ((∑ i : Fin d, x i * ξ i : ℝ) : ℂ) by push_cast; rfl, norm_cexp_two_pi_I, mul_one]

/-- Integrability of `contMult (smoothBump d r) F` for continuous $F \in L^1$ with
$\widehat{F} \in L^1$. -/
@[fun_prop]
theorem integrable_contMult_smoothBump {d : ℕ} {r : ℝ} (hr : 0 < r) {F : (Fin d → ℝ) → ℂ}
    (hFc : Continuous F) (hFi : Integrable F volume)
    (hFhat : Integrable (contFourier F) volume) :
    Integrable (contMult (smoothBump d r) F) volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_contMult_smoothBump_le d
  have h1 := hC (p := 1) le_rfl ENNReal.one_ne_top hr F hFc hFi hFhat
  have hF1 : MemLp F 1 volume := memLp_one_iff_integrable.mpr hFi
  have hmem : MemLp (contMult (smoothBump d r) F) 1 volume :=
    lt_of_le_of_lt h1 (ENNReal.mul_lt_top ENNReal.coe_lt_top hF1)
  exact memLp_one_iff_integrable.mp hmem

private lemma inner_toLp_eq_sum {d : ℕ} (x ξ : Fin d → ℝ) :
    @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (WithLp.toLp 2 x) (WithLp.toLp 2 ξ) =
      ∑ i : Fin d, x i * ξ i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

private lemma fourier_ofLp_eq {d : ℕ} (F : (Fin d → ℝ) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ F (WithLp.ofLp x)) ξ =
      contFourier F (WithLp.ofLp ξ) := by
  rw [Real.fourier_eq']
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  rw [← hmp.integral_comp' (g := fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (↑(-2 * Real.pi * @inner ℝ _ _ x ξ) * Complex.I) • F (WithLp.ofLp x))]
  change ∫ x : Fin d → ℝ, _ = ∫ x : Fin d → ℝ, F x *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * ((WithLp.ofLp ξ) i : ℂ))
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [MeasurableEquiv.coe_toLp]
  have hinner : @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (WithLp.toLp 2 x) ξ =
      ∑ i : Fin d, x i * (WithLp.ofLp ξ) i := inner_toLp_eq_sum x (WithLp.ofLp ξ)
  rw [hinner, smul_eq_mul, mul_comm]
  congr 2; push_cast; ring

private lemma fourierInv_ofLp_eq {d : ℕ} (G : (Fin d → ℝ) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ G (WithLp.ofLp ξ)) x =
      contFourierInv G (WithLp.ofLp x) := by
  rw [Real.fourierInv_eq']
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  rw [← hmp.integral_comp' (g := fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (↑(2 * Real.pi * @inner ℝ _ _ ξ x) * Complex.I) • G (WithLp.ofLp ξ))]
  change ∫ ξ : Fin d → ℝ, _ = ∫ ξ : Fin d → ℝ, G ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((WithLp.ofLp x) i : ℂ) * (ξ i : ℂ))
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [MeasurableEquiv.coe_toLp]
  have hinner : @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (WithLp.toLp 2 ξ) x =
      ∑ i : Fin d, ξ i * (WithLp.ofLp x) i := inner_toLp_eq_sum ξ (WithLp.ofLp x)
  rw [hinner, smul_eq_mul, mul_comm]
  congr 2
  have hsum : (∑ i : Fin d, ξ i * (WithLp.ofLp x) i) =
      ∑ i : Fin d, (WithLp.ofLp x) i * ξ i :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hsum]; push_cast; ring

private lemma integrable_ofLp {d : ℕ} {F : (Fin d → ℝ) → ℂ} (hF : Integrable F volume) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ F (WithLp.ofLp u)) volume := by
  have hmp : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
      volume volume := PiLp.volume_preserving_ofLp (Fin d)
  exact memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hF).comp_measurePreserving hmp)

/-- Exact Fourier transform of `contMult (smoothBump d r) F`. -/
theorem contFourier_contMult_smoothBump {d : ℕ} {r : ℝ} (hr : 0 < r) {F : (Fin d → ℝ) → ℂ}
    (hFc : Continuous F) (hFi : Integrable F volume)
    (hFhat : Integrable (contFourier F) volume) (ξ : Fin d → ℝ) :
    contFourier (contMult (smoothBump d r) F) ξ = smoothBump d r ξ * contFourier F ξ := by
  let H : (Fin d → ℝ) → ℂ := fun η ↦ smoothBump d r η * contFourier F η
  have hHc : Continuous H := (continuous_smoothBump d r).mul (continuous_contFourier hFi)
  have hHi : Integrable H volume :=
    hFhat.norm.mono' hHc.aestronglyMeasurable (ae_of_all _ fun η ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_smoothBump_le_one d r η))
  have hGi : Integrable (contFourierInv H) volume := integrable_contMult_smoothBump hr hFc hFi hFhat
  let HE : EuclideanSpace ℝ (Fin d) → ℂ := fun u ↦ H (WithLp.ofLp u)
  have hHEc : Continuous HE := hHc.comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))
  have hHEi : Integrable HE volume := integrable_ofLp hHi
  have hHE_inv : 𝓕⁻ HE = fun x ↦ contFourierInv H (WithLp.ofLp x) := by
    ext x; exact fourierInv_ofLp_eq H x
  have hHE_four : Integrable (𝓕 HE) volume := by
    have heq : 𝓕 HE = fun x ↦ (𝓕⁻ HE) (-x) := by
      ext x; rw [Real.fourierInv_eq', Real.fourier_eq']
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      simp [inner_neg_right]
    rw [heq, hHE_inv]
    exact (integrable_ofLp hGi).comp_neg
  have hinv := congrFun (hHEc.fourier_fourierInv_eq hHEi hHE_four) (WithLp.toLp 2 ξ)
  rw [hHE_inv, fourier_ofLp_eq] at hinv
  exact hinv

/-- Integrability of `contFourier (contMult (smoothBump d r) F)`. -/
@[fun_prop]
theorem integrable_contFourier_contMult_smoothBump {d : ℕ} {r : ℝ} (hr : 0 < r)
    {F : (Fin d → ℝ) → ℂ} (hFc : Continuous F) (hFi : Integrable F volume)
    (hFhat : Integrable (contFourier F) volume) :
    Integrable (contFourier (contMult (smoothBump d r) F)) volume := by
  have heq : contFourier (contMult (smoothBump d r) F) =
      fun ξ ↦ smoothBump d r ξ * contFourier F ξ :=
    funext (contFourier_contMult_smoothBump hr hFc hFi hFhat)
  rw [heq]
  exact hFhat.norm.mono'
    ((continuous_smoothBump d r).aestronglyMeasurable.mul hFhat.aestronglyMeasurable)
    (ae_of_all _ fun ξ ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_smoothBump_le_one d r ξ))

/-- Factoring `smoothBump d r` into the input function of any continuous Fourier multiplier. -/
theorem contMult_mul_smoothBump_eq {d : ℕ} {r : ℝ} (hr : 0 < r) (m : (Fin d → ℝ) → ℂ)
    {F : (Fin d → ℝ) → ℂ} (hFc : Continuous F) (hFi : Integrable F volume)
    (hFhat : Integrable (contFourier F) volume) (x : Fin d → ℝ) :
    contMult (fun ξ ↦ m ξ * smoothBump d r ξ) F x =
      contMult m (contMult (smoothBump d r) F) x := by
  change (∫ ξ : Fin d → ℝ, (m ξ * smoothBump d r ξ) * contFourier F ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) =
    ∫ ξ : Fin d → ℝ, m ξ * contFourier (contMult (smoothBump d r) F) ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [contFourier_contMult_smoothBump hr hFc hFi hFhat ξ]
  ring

/-! ### 2. Basic Continuity and Bounds for `anisoGaussMult` -/

/-- Continuity of `anisoGaussMult d k`. -/
@[fun_prop]
theorem continuous_anisoGaussMult (d k : ℕ) : Continuous (anisoGaussMult d k) := by
  change Continuous fun ξ : Fin d → ℝ ↦
    ((Real.exp (-Real.pi * ∑ j : Fin d, ((2 : ℝ) ^ (k * (j.1 + 1)) * ξ j) ^ 2) : ℝ) : ℂ)
  fun_prop

/-- Uniform bound `‖anisoGaussMult d k ξ‖ ≤ 1`. -/
theorem norm_anisoGaussMult_le_one (d k : ℕ) (ξ : Fin d → ℝ) :
    ‖anisoGaussMult d k ξ‖ ≤ 1 := by
  change ‖((Real.exp (-Real.pi * ∑ j : Fin d, ((2 : ℝ) ^ (k * (j.1 + 1)) * ξ j) ^ 2) : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  have hsum : 0 ≤ ∑ j : Fin d, ((2 : ℝ) ^ (k * (j.1 + 1)) * ξ j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith [Real.pi_pos]

/-! ### 3. Unconditional Band-Limited Continuous Square-Function Bounds -/

private lemma contMult_smoothBump_props {d : ℕ} {r : ℝ} (hr : 0 < r) {F : (Fin d → ℝ) → ℂ}
    (hFc : Continuous F) (hFi : Integrable F volume) (hFhat : Integrable (contFourier F) volume) :
    Continuous (contMult (smoothBump d r) F) ∧
      Integrable (contMult (smoothBump d r) F) volume ∧
      Integrable (contFourier (contMult (smoothBump d r) F)) volume :=
  ⟨continuous_contMult_smoothBump r hFhat, integrable_contMult_smoothBump hr hFc hFi hFhat,
    integrable_contFourier_contMult_smoothBump hr hFc hFi hFhat⟩

/-- Band-limited dyadic subsequence square-function bound for `contPolyMult`, uniform in `r > 0`,
`M`, and `ks`. -/
theorem exists_contPolyMult_dyadic_diff_smoothBump_sq_le {d : ℕ} (hd : 1 ≤ d)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ {r : ℝ}, 0 < r → ∀ (M : ℕ) (ks : Fin (M + 1) → ℕ), StrictMono ks →
      ∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
        Integrable (contFourier F) volume →
        eLpNorm (fun x : Fin d → ℝ ↦ Real.sqrt (∑ m : Fin M,
          ‖contMult (fun ξ ↦ (contPolyMult d ((2 : ℝ) ^ ks m.succ) ξ -
            contPolyMult d ((2 : ℝ) ^ ks m.castSucc) ξ) * smoothBump d r ξ) F x‖ ^ 2))
          p volume ≤ (C : ℝ≥0∞) * eLpNorm F p volume := by
  obtain ⟨C₁, hC₁⟩ := exists_contPolyMult_dyadic_diff_sq_le hd hp hpt
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_contMult_smoothBump_le d
  refine ⟨C₁ * C₂, fun {r} hr M ks hks F hFc hFi hFhat ↦ ?_⟩
  obtain ⟨hGc, hGi, hGhat⟩ := contMult_smoothBump_props hr hFc hFi hFhat
  let G := contMult (smoothBump d r) F
  have heq : (fun x : Fin d → ℝ ↦ Real.sqrt (∑ m : Fin M,
      ‖contMult (fun ξ ↦ (contPolyMult d ((2 : ℝ) ^ ks m.succ) ξ -
        contPolyMult d ((2 : ℝ) ^ ks m.castSucc) ξ) * smoothBump d r ξ) F x‖ ^ 2)) =
      fun x ↦ Real.sqrt (∑ m : Fin M,
        ‖contMult (fun ξ ↦ contPolyMult d ((2 : ℝ) ^ ks m.succ) ξ -
          contPolyMult d ((2 : ℝ) ^ ks m.castSucc) ξ) G x‖ ^ 2) := by
    ext x; congr 1
    exact Finset.sum_congr rfl fun m _ ↦ by rw [contMult_mul_smoothBump_eq hr _ hFc hFi hFhat x]
  rw [heq]
  calc eLpNorm (fun x ↦ Real.sqrt (∑ m : Fin M,
          ‖contMult (fun ξ ↦ contPolyMult d ((2 : ℝ) ^ ks m.succ) ξ -
            contPolyMult d ((2 : ℝ) ^ ks m.castSucc) ξ) G x‖ ^ 2)) p volume
      ≤ (C₁ : ℝ≥0∞) * eLpNorm G p volume := hC₁ M ks hks G hGc hGi hGhat
    _ ≤ (C₁ : ℝ≥0∞) * ((C₂ : ℝ≥0∞) * eLpNorm F p volume) :=
        mul_le_mul_right (hC₂ hp.le hpt hr F hFc hFi hFhat) _
    _ = ((C₁ * C₂ : ℝ≥0) : ℝ≥0∞) * eLpNorm F p volume := by push_cast; ring

/-- Band-limited polynomial-minus-Gaussian dyadic difference square-function bound for any
injective finite family `ks : Fin M → ℕ`, uniform in `r > 0`, `M`, and `ks`. -/
theorem exists_contPolyMult_sub_anisoGauss_smoothBump_sq_le {d : ℕ} (hd : 1 ≤ d)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ {r : ℝ}, 0 < r → ∀ (M : ℕ) (ks : Fin M → ℕ), Function.Injective ks →
      ∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
        Integrable (contFourier F) volume →
        eLpNorm (fun x : Fin d → ℝ ↦ Real.sqrt (∑ m : Fin M,
          ‖contMult (fun ξ ↦ (contPolyMult d ((2 : ℝ) ^ ks m) ξ -
            anisoGaussMult d (ks m) ξ) * smoothBump d r ξ) F x‖ ^ 2))
          p volume ≤ (C : ℝ≥0∞) * eLpNorm F p volume := by
  obtain ⟨C₁, hC₁⟩ := exists_contPolyAvg_sub_anisoGaussAvg_tsum_sq_le hd hp hpt
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_contMult_smoothBump_le d
  refine ⟨C₁ * C₂, fun {r} hr M ks hks F hFc hFi hFhat ↦ ?_⟩
  obtain ⟨hGc, hGi, hGhat⟩ := contMult_smoothBump_props hr hFc hFi hFhat
  let G := contMult (smoothBump d r) F
  have hGLp : MemLp G p volume := memLp_of_continuous_integrable_fourier hGc hGi hGhat hp.le
  have hterm_eq : ∀ (k : ℕ) (x : Fin d → ℝ),
      contMult (fun ξ ↦ (contPolyMult d ((2 : ℝ) ^ k) ξ -
        anisoGaussMult d k ξ) * smoothBump d r ξ) F x =
      contPolyAvg d ((2 : ℝ) ^ k) G x - anisoGaussAvg d k G x := fun k x ↦ by
    rw [contMult_mul_smoothBump_eq hr _ hFc hFi hFhat x]
    have hexp_c : Continuous fun ξ : Fin d → ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) := by fun_prop
    have hint1 : Integrable (fun ξ : Fin d → ℝ ↦ contPolyMult d ((2 : ℝ) ^ k) ξ *
        contFourier G ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) volume :=
      hGhat.norm.mono'
        (((continuous_contPolyMult d _).aestronglyMeasurable.mul hGhat.aestronglyMeasurable).mul
          hexp_c.aestronglyMeasurable)
        (ae_of_all _ fun ξ ↦ by
          rw [norm_mul, norm_mul, show (∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) =
            ((∑ i : Fin d, x i * ξ i : ℝ) : ℂ) by push_cast; rfl, norm_cexp_two_pi_I, mul_one]
          exact mul_le_of_le_one_left (norm_nonneg _) (norm_contPolyMult_le_one d _ ξ))
    have hint2 : Integrable (fun ξ : Fin d → ℝ ↦ anisoGaussMult d k ξ * contFourier G ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) volume :=
      hGhat.norm.mono'
        (((continuous_anisoGaussMult d k).aestronglyMeasurable.mul hGhat.aestronglyMeasurable).mul
          hexp_c.aestronglyMeasurable)
        (ae_of_all _ fun ξ ↦ by
          rw [norm_mul, norm_mul, show (∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) =
            ((∑ i : Fin d, x i * ξ i : ℝ) : ℂ) by push_cast; rfl, norm_cexp_two_pi_I, mul_one]
          exact mul_le_of_le_one_left (norm_nonneg _) (norm_anisoGaussMult_le_one d k ξ))
    have hsub : contMult (fun ξ ↦ contPolyMult d ((2 : ℝ) ^ k) ξ - anisoGaussMult d k ξ) G x =
        contMult (contPolyMult d ((2 : ℝ) ^ k)) G x - contMult (anisoGaussMult d k) G x := by
      change (∫ ξ : Fin d → ℝ, (contPolyMult d ((2 : ℝ) ^ k) ξ - anisoGaussMult d k ξ) *
          contFourier G ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) = _
      exact (integral_congr_ae (ae_of_all _ fun ξ ↦ by rw [sub_mul, sub_mul])).trans
        (integral_sub hint1 hint2)
    rw [hsub, contMult_contPolyMult_eq_contPolyAvg _ hGc hGi hGhat x,
      contMult_anisoGaussMult_eq_anisoGaussAvg hGi x]
  have hmeas : Measurable fun x : Fin d → ℝ ↦ Real.sqrt (∑ m : Fin M,
      ‖contPolyAvg d ((2 : ℝ) ^ ks m) G x - anisoGaussAvg d (ks m) G x‖ ^ 2) :=
    Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun m _ ↦
      ((measurable_contPolyAvg d _ hGc.measurable).sub
        (measurable_anisoGaussAvg d _ hGc.measurable)).norm.pow_const 2)
  have heq : (fun x : Fin d → ℝ ↦ Real.sqrt (∑ m : Fin M,
      ‖contMult (fun ξ ↦ (contPolyMult d ((2 : ℝ) ^ ks m) ξ -
        anisoGaussMult d (ks m) ξ) * smoothBump d r ξ) F x‖ ^ 2)) =
      fun x ↦ Real.sqrt (∑ m : Fin M,
        ‖contPolyAvg d ((2 : ℝ) ^ ks m) G x - anisoGaussAvg d (ks m) G x‖ ^ 2) := by
    ext x; congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [hterm_eq (ks m) x]
  rw [heq]
  have hptw : ∀ x : Fin d → ℝ,
      ‖Real.sqrt (∑ m : Fin M,
          ‖contPolyAvg d ((2 : ℝ) ^ ks m) G x - anisoGaussAvg d (ks m) G x‖ ^ 2)‖ₑ ≤
      ‖(∑' k : ℕ, ‖contPolyAvg d ((2 : ℝ) ^ k) G x - anisoGaussAvg d k G x‖ₑ ^ (2 : ℝ)) ^
          (1 / 2 : ℝ)‖ₑ := fun x ↦ by
    rw [eNorm_eq_self, ← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    have hsum_eq : ∑ m : Fin M,
          ENNReal.ofReal (‖contPolyAvg d ((2 : ℝ) ^ ks m) G x - anisoGaussAvg d (ks m) G x‖ ^ 2) =
        ∑ k ∈ Finset.univ.image ks,
          ‖contPolyAvg d ((2 : ℝ) ^ k) G x - anisoGaussAvg d k G x‖ₑ ^ (2 : ℝ) := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ hks hab)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← ofReal_norm, ← Real.rpow_two,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    rw [hsum_eq]
    exact sum_le_tsum _
  calc eLpNorm (fun x ↦ Real.sqrt (∑ m : Fin M,
          ‖contPolyAvg d ((2 : ℝ) ^ ks m) G x - anisoGaussAvg d (ks m) G x‖ ^ 2)) p volume
      ≤ eLpNorm (fun x ↦ (∑' k : ℕ,
          ‖contPolyAvg d ((2 : ℝ) ^ k) G x - anisoGaussAvg d k G x‖ₑ ^ (2 : ℝ)) ^
            (1 / 2 : ℝ)) p volume := eLpNorm_mono_eNorm hmeas.aestronglyMeasurable hptw
    _ ≤ (C₁ : ℝ≥0∞) * eLpNorm G p volume := hC₁ G hGc.measurable hGLp
    _ ≤ (C₁ : ℝ≥0∞) * ((C₂ : ℝ≥0∞) * eLpNorm F p volume) :=
        mul_le_mul_right (hC₂ hp.le hpt hr F hFc hFi hFhat) _
    _ = ((C₁ * C₂ : ℝ≥0) : ℝ≥0∞) * eLpNorm F p volume := by push_cast; ring

/-- Band-limited short-step square-function bound for any finite injective family of `(k, j)` pairs
at level `l` (`l ≤ k`, `j < 2 ^ l`), with exponential decay `C * 2 ^ (-c * l)` uniform in `r > 0`,
`M`, `kOf`, and `jOf`. -/
theorem exists_contPolyMult_shortStep_fin_smoothBump_sq_le {d : ℕ} (hd : 1 ≤ d)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ {r : ℝ}, 0 < r → ∀ (l M : ℕ) (kOf jOf : Fin M → ℕ),
        (∀ m, l ≤ kOf m ∧ jOf m < 2 ^ l) →
        Function.Injective (fun m ↦ (kOf m, jOf m)) →
        ∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
          Integrable (contFourier F) volume →
          eLpNorm (fun x : Fin d → ℝ ↦ Real.sqrt (∑ m : Fin M,
            ‖contMult (fun ξ ↦
              (contPolyMult d ((2 ^ kOf m + (jOf m + 1) * 2 ^ (kOf m - l) : ℕ) : ℝ) ξ -
               contPolyMult d ((2 ^ kOf m + jOf m * 2 ^ (kOf m - l) : ℕ) : ℝ) ξ) *
                smoothBump d r ξ) F x‖ ^ 2)) p volume ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (l : ℝ))) * eLpNorm F p volume := by
  obtain ⟨C₁, c, hC₁_pos, hc_pos, hC₁⟩ :=
    exists_contPolyMult_shortStep_sq_le hd hp hpt
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_contMult_smoothBump_le d
  let C : ℝ := C₁ * ((C₂ : ℝ) + 1)
  have hC_pos : 0 < C := mul_pos hC₁_pos (by positivity)
  refine ⟨C, c, hC_pos, hc_pos, fun {r} hr l M kOf jOf hRange hInj F hFc hFi hFhat ↦ ?_⟩
  obtain ⟨hGc, hGi, hGhat⟩ := contMult_smoothBump_props hr hFc hFi hFhat
  let G := contMult (smoothBump d r) F
  let K : ℕ := 1 + Finset.univ.sup kOf
  have hsub : Finset.univ.image (fun m : Fin M ↦ (kOf m, jOf m)) ⊆
      Finset.Ico l (l + K) ×ˢ Finset.range (2 ^ l) := by
    intro u hu
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hu
    have hk_le : kOf m ≤ Finset.univ.sup kOf := Finset.le_sup (f := kOf) (Finset.mem_univ m)
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_range]
    exact ⟨⟨(hRange m).1, by dsimp only [K]; omega⟩, (hRange m).2⟩
  have hmeas_cm : ∀ (k j : ℕ), Measurable fun x : Fin d → ℝ ↦
      contMult (fun ξ ↦
        contPolyMult d ((2 ^ k + (j + 1) * 2 ^ (k - l) : ℕ) : ℝ) ξ -
        contPolyMult d ((2 ^ k + j * 2 ^ (k - l) : ℕ) : ℝ) ξ) G x := fun k j ↦ by
    have hcont : Continuous fun x : Fin d → ℝ ↦
        contMult (fun ξ ↦
          contPolyMult d ((2 ^ k + (j + 1) * 2 ^ (k - l) : ℕ) : ℝ) ξ -
          contPolyMult d ((2 ^ k + j * 2 ^ (k - l) : ℕ) : ℝ) ξ) G x := by
      have hint : Integrable (fun ξ : Fin d → ℝ ↦
          (contPolyMult d ((2 ^ k + (j + 1) * 2 ^ (k - l) : ℕ) : ℝ) ξ -
           contPolyMult d ((2 ^ k + j * 2 ^ (k - l) : ℕ) : ℝ) ξ) * contFourier G ξ) volume :=
        (hGhat.norm.const_mul 2).mono'
          (((continuous_contPolyMult d _).sub
            (continuous_contPolyMult d _)).aestronglyMeasurable.mul hGhat.aestronglyMeasurable)
          (ae_of_all _ fun ξ ↦ by
            rw [norm_mul]
            have h2 : ‖contPolyMult d ((2 ^ k + (j + 1) * 2 ^ (k - l) : ℕ) : ℝ) ξ -
                contPolyMult d ((2 ^ k + j * 2 ^ (k - l) : ℕ) : ℝ) ξ‖ ≤ 2 :=
              (norm_sub_le _ _).trans (by
                linarith [norm_contPolyMult_le_one d ((2 ^ k + (j + 1) * 2 ^ (k - l) : ℕ) : ℝ) ξ,
                  norm_contPolyMult_le_one d ((2 ^ k + j * 2 ^ (k - l) : ℕ) : ℝ) ξ])
            calc ‖contPolyMult d _ ξ - contPolyMult d _ ξ‖ * ‖contFourier G ξ‖
                ≤ 2 * ‖contFourier G ξ‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      refine continuous_of_dominated
        (bound := fun ξ ↦ ‖(contPolyMult d ((2 ^ k + (j + 1) * 2 ^ (k - l) : ℕ) : ℝ) ξ -
          contPolyMult d ((2 ^ k + j * 2 ^ (k - l) : ℕ) : ℝ) ξ) * contFourier G ξ‖)
        (fun x ↦ hint.aestronglyMeasurable.mul (by fun_prop : Continuous fun ξ : Fin d → ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))).aestronglyMeasurable)
        (fun x ↦ ae_of_all _ fun ξ ↦ ?_) hint.norm (ae_of_all _ fun ξ ↦ by fun_prop)
      rw [norm_mul, show (∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) =
        ((∑ i : Fin d, x i * ξ i : ℝ) : ℂ) by push_cast; rfl, norm_cexp_two_pi_I, mul_one]
    exact hcont.measurable
  have hmeas_lhs : Measurable fun x : Fin d → ℝ ↦ Real.sqrt (∑ m : Fin M,
      ‖contMult (fun ξ ↦
        contPolyMult d ((2 ^ kOf m + (jOf m + 1) * 2 ^ (kOf m - l) : ℕ) : ℝ) ξ -
        contPolyMult d ((2 ^ kOf m + jOf m * 2 ^ (kOf m - l) : ℕ) : ℝ) ξ) G x‖ ^ 2) :=
    Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ fun m _ ↦ (hmeas_cm (kOf m) (jOf m)).norm.pow_const 2)
  have heq : (fun x : Fin d → ℝ ↦ Real.sqrt (∑ m : Fin M,
      ‖contMult (fun ξ ↦
        (contPolyMult d ((2 ^ kOf m + (jOf m + 1) * 2 ^ (kOf m - l) : ℕ) : ℝ) ξ -
         contPolyMult d ((2 ^ kOf m + jOf m * 2 ^ (kOf m - l) : ℕ) : ℝ) ξ) *
          smoothBump d r ξ) F x‖ ^ 2)) =
      fun x ↦ Real.sqrt (∑ m : Fin M,
        ‖contMult (fun ξ ↦
          contPolyMult d ((2 ^ kOf m + (jOf m + 1) * 2 ^ (kOf m - l) : ℕ) : ℝ) ξ -
          contPolyMult d ((2 ^ kOf m + jOf m * 2 ^ (kOf m - l) : ℕ) : ℝ) ξ) G x‖ ^ 2) := by
    ext x; congr 1
    exact Finset.sum_congr rfl fun m _ ↦ by rw [contMult_mul_smoothBump_eq hr _ hFc hFi hFhat x]
  rw [heq]
  have hptw : ∀ x : Fin d → ℝ,
      ‖Real.sqrt (∑ m : Fin M,
        ‖contMult (fun ξ ↦
          contPolyMult d ((2 ^ kOf m + (jOf m + 1) * 2 ^ (kOf m - l) : ℕ) : ℝ) ξ -
          contPolyMult d ((2 ^ kOf m + jOf m * 2 ^ (kOf m - l) : ℕ) : ℝ) ξ) G x‖ ^ 2)‖ₑ ≤
      ‖Real.sqrt (∑ k ∈ Finset.Ico l (l + K), ∑ j ∈ Finset.range (2 ^ l),
        ‖contMult (fun ξ ↦
          contPolyMult d ((2 ^ k + (j + 1) * 2 ^ (k - l) : ℕ) : ℝ) ξ -
          contPolyMult d ((2 ^ k + j * 2 ^ (k - l) : ℕ) : ℝ) ξ) G x‖ ^ 2)‖ₑ := fun x ↦ by
    rw [← ofReal_norm, ← ofReal_norm,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    have hsum_img : ∑ m : Fin M,
          ‖contMult (fun ξ ↦
            contPolyMult d ((2 ^ kOf m + (jOf m + 1) * 2 ^ (kOf m - l) : ℕ) : ℝ) ξ -
            contPolyMult d ((2 ^ kOf m + jOf m * 2 ^ (kOf m - l) : ℕ) : ℝ) ξ) G x‖ ^ 2 =
        ∑ u ∈ Finset.univ.image (fun m : Fin M ↦ (kOf m, jOf m)),
          ‖contMult (fun ξ ↦
            contPolyMult d ((2 ^ u.1 + (u.2 + 1) * 2 ^ (u.1 - l) : ℕ) : ℝ) ξ -
            contPolyMult d ((2 ^ u.1 + u.2 * 2 ^ (u.1 - l) : ℕ) : ℝ) ξ) G x‖ ^ 2 := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ hInj hab)]
    rw [hsum_img, ← Finset.sum_product']
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  have hC2_le : (C₂ : ℝ≥0∞) ≤ ENNReal.ofReal ((C₂ : ℝ) + 1) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc eLpNorm (fun x ↦ Real.sqrt (∑ m : Fin M,
          ‖contMult (fun ξ ↦
            contPolyMult d ((2 ^ kOf m + (jOf m + 1) * 2 ^ (kOf m - l) : ℕ) : ℝ) ξ -
            contPolyMult d ((2 ^ kOf m + jOf m * 2 ^ (kOf m - l) : ℕ) : ℝ) ξ) G x‖ ^ 2)) p volume
      ≤ eLpNorm (fun x ↦ Real.sqrt (∑ k ∈ Finset.Ico l (l + K), ∑ j ∈ Finset.range (2 ^ l),
          ‖contMult (fun ξ ↦
            contPolyMult d ((2 ^ k + (j + 1) * 2 ^ (k - l) : ℕ) : ℝ) ξ -
            contPolyMult d ((2 ^ k + j * 2 ^ (k - l) : ℕ) : ℝ) ξ) G x‖ ^ 2)) p volume :=
        eLpNorm_mono_eNorm hmeas_lhs.aestronglyMeasurable hptw
    _ ≤ ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-c * (l : ℝ))) * eLpNorm G p volume :=
        hC₁ l K G hGc hGi hGhat
    _ ≤ ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-c * (l : ℝ))) *
          ((C₂ : ℝ≥0∞) * eLpNorm F p volume) :=
        mul_le_mul_right (hC₂ hp.le hpt hr F hFc hFi hFhat) _
    _ ≤ ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-c * (l : ℝ))) *
          (ENNReal.ofReal ((C₂ : ℝ) + 1) * eLpNorm F p volume) := by gcongr
    _ = ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (l : ℝ))) * eLpNorm F p volume := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; dsimp only [C]; ring

end

end PaperLib.Dynamics.NilfactorGowers
