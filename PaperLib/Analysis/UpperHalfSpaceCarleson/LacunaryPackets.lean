module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.LacunaryShells
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Explicit Schwartz-Class Divergence-Free Lacunary Wave Packets

This module constructs the explicit Schwartz-class, divergence-free initial data
`inflationDataSchwartz` / `inflationDataVec` on `EuclideanSpace ℝ (Fin 3)` from the 1D Gaussian
weights and lacunary frequency shells of `LacunaryShells`, and proves the uniform
Besov-`Ḃ^{-1, ∞}_∞` Fourier `L¹` bound for the heat evolution `e^{-4 π² t ‖ξ‖²} â_j(ξ)`
(`\label{thm:uhc-ns-well-ill-posed}`(ii)).

## Main declarations

* `MeasureTheory.lacunaryAnisoScaleCLE`, `MeasureTheory.anisoGaussSchwartz`,
  `MeasureTheory.packetOddSchwartz`, `MeasureTheory.inflationFreqSchwartz`,
  `MeasureTheory.inflationDataSchwartz`, `MeasureTheory.inflationDataVec`.
* `MeasureTheory.mul_gauss1D_sub_gauss1D_nonneg`.
* `MeasureTheory.inflationFreqSchwartz_even`, `MeasureTheory.inflationFreqSchwartz_im_eq_zero`,
  `MeasureTheory.inflationFreqSchwartz_star_eq`,
  `MeasureTheory.sum_coord_mul_inflationFreqSchwartz`,
  `MeasureTheory.inflationDataVec_div_eq_zero`.
* `MeasureTheory.integral_euclideanSpace_fin3_prod`,
  `MeasureTheory.integrable_euclideanSpace_fin3_prod`,
  `MeasureTheory.sqrt_mul_integral_heat_inflationFreqSchwartz_le`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal FourierTransform LineDeriv NNReal Pointwise Real
  RealInnerProductSpace SchwartzMap

namespace MeasureTheory

/-! ### 1. Explicit Schwartz-class divergence-free lacunary wave packets -/

section InflationData

/-- Anisotropic diagonal scaling equivalence `(ξ₀, ξ₁, ξ₂) ↦ (β ξ₀, ξ₁, β ξ₂)` on `ℝ³`. -/
def lacunaryAnisoScaleCLE {β : ℝ} (hβ : 0 < β) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ξ ↦ WithLp.toLp 2 ![β * ξ 0, ξ 1, β * ξ 2]
      invFun := fun ξ ↦ WithLp.toLp 2 ![β⁻¹ * ξ 0, ξ 1, β⁻¹ * ξ 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_left_comm]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hβ.ne']
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ hβ.ne'] }

@[simp] theorem anisoScaleCLE_apply {β : ℝ} (hβ : 0 < β) (ξ : EuclideanSpace ℝ (Fin 3)) :
    lacunaryAnisoScaleCLE hβ ξ = WithLp.toLp 2 ![β * ξ 0, ξ 1, β * ξ 2] := rfl

/-- Anisotropic 3D Gaussian `β² exp(-π ((β ξ₀)² + ξ₁² + (β ξ₂)²))` as a Schwartz function. -/
def anisoGaussSchwartz {β : ℝ} (hβ : 0 < β) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  ((β ^ 2 : ℝ) : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (lacunaryAnisoScaleCLE hβ)
      (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 3))
        (b := (Real.pi : ℂ)) (by simp [Real.pi_pos]))

theorem anisoGaussSchwartz_apply {β : ℝ} (hβ : 0 < β) (ξ : EuclideanSpace ℝ (Fin 3)) :
    anisoGaussSchwartz hβ ξ =
      ((gauss1D β (ξ 0) * gauss1D 1 (ξ 1) * gauss1D β (ξ 2) : ℝ) : ℂ) := by
  simp only [anisoGaussSchwartz, smul_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.gaussian_apply, smul_eq_mul, gauss1D_def]
  have hnorm : ‖lacunaryAnisoScaleCLE hβ ξ‖ ^ 2 = (β * ξ 0) ^ 2 + (ξ 1) ^ 2 + (β * ξ 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  rw [show ((‖lacunaryAnisoScaleCLE hβ ξ‖ : ℂ) ^ 2) =
      ((‖lacunaryAnisoScaleCLE hβ ξ‖ ^ 2 : ℝ) : ℂ) by
    norm_cast, hnorm]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  congr 1
  calc β ^ 2 * Real.exp (-Real.pi * ((β * ξ 0) ^ 2 + ξ 1 ^ 2 + (β * ξ 2) ^ 2))
    _ = β ^ 2 * (Real.exp (-(Real.pi * (β * ξ 0) ^ 2)) * Real.exp (-(Real.pi * (1 * ξ 1) ^ 2)) *
          Real.exp (-(Real.pi * (β * ξ 2) ^ 2))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ = β * Real.exp (-(Real.pi * (β * ξ 0) ^ 2)) *
          (1 * Real.exp (-(Real.pi * (1 * ξ 1) ^ 2))) *
          (β * Real.exp (-(Real.pi * (β * ξ 2) ^ 2))) := by ring

/-- Odd lacunary frequency-shell profile
`Φ_odd(ξ) = g_β(ξ₀) g_1(ξ₁) ∑_{m < r} (g_β(ξ₂ - k_m) - g_β(ξ₂ + k_m))` as a Schwartz function. -/
def packetOddSchwartz {β : ℝ} (hβ : 0 < β) (r : ℕ) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  ∑ m ∈ Finset.range r,
    ((anisoGaussSchwartz hβ).compSubConstCLM ℂ
        (shellFreq m • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) -
      (anisoGaussSchwartz hβ).compSubConstCLM ℂ
        (-(shellFreq m • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))))

theorem packetOddSchwartz_apply {β : ℝ} (hβ : 0 < β) (r : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    packetOddSchwartz hβ r ξ =
      ((gauss1D β (ξ 0) * gauss1D 1 (ξ 1) *
        ∑ m ∈ Finset.range r, (gauss1D β (ξ 2 - shellFreq m) - gauss1D β (ξ 2 + shellFreq m)) :
        ℝ) : ℂ) := by
  simp only [packetOddSchwartz, sum_apply, sub_apply,
    SchwartzMap.compSubConstCLM_apply, anisoGaussSchwartz_apply]
  have hcoord (m : ℕ) :
      ((ξ - shellFreq m • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = ξ 0 ∧
        (ξ - shellFreq m • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1 = ξ 1 ∧
        (ξ - shellFreq m • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = ξ 2 - shellFreq m) ∧
      ((ξ - -(shellFreq m • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) 0 = ξ 0 ∧
        (ξ - -(shellFreq m • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) 1 = ξ 1 ∧
        (ξ - -(shellFreq m • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) 2 =
          ξ 2 + shellFreq m) := by
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> simp [sub_eq_add_neg]
  push_cast [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  obtain ⟨⟨h0, h1, h2⟩, ⟨h0', h1', h2'⟩⟩ := hcoord m
  rw [h0, h1, h2, h0', h1', h2']
  push_cast; ring

theorem packetOddSchwartz_neg {β : ℝ} (hβ : 0 < β) (r : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    packetOddSchwartz hβ r (-ξ) = -packetOddSchwartz hβ r ξ := by
  rw [packetOddSchwartz_apply, packetOddSchwartz_apply, ← Complex.ofReal_neg]
  congr 1
  simp only [PiLp.neg_apply, gauss1D_neg, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : gauss1D β (-ξ 2 - shellFreq m) = gauss1D β (ξ 2 + shellFreq m) := by
    rw [← gauss1D_neg]; congr 1; ring
  have h2 : gauss1D β (-ξ 2 + shellFreq m) = gauss1D β (ξ 2 - shellFreq m) := by
    rw [← gauss1D_neg]; congr 1; ring
  rw [h1, h2]; ring

/-- Nonnegativity of `s * (g_β(s - k) - g_β(s + k))` for every `β > 0, k ≥ 0, s ∈ ℝ`. -/
theorem mul_gauss1D_sub_gauss1D_nonneg {β k : ℝ} (hβ : 0 < β) (hk : 0 ≤ k) (s : ℝ) :
    0 ≤ s * (gauss1D β (s - k) - gauss1D β (s + k)) := by
  have hpb : 0 ≤ Real.pi * β ^ 2 := by positivity
  by_cases hs : 0 ≤ s
  · refine mul_nonneg hs (sub_nonneg.mpr ?_)
    rw [gauss1D_def, gauss1D_def]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hβ.le
    have hsq : (s - k) ^ 2 ≤ (s + k) ^ 2 := by nlinarith
    have hmul : Real.pi * β ^ 2 * (s - k) ^ 2 ≤ Real.pi * β ^ 2 * (s + k) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hpb
    linarith
  · have hs' : s ≤ 0 := le_of_not_ge hs
    refine mul_nonneg_of_nonpos_of_nonpos hs' (sub_nonpos.mpr ?_)
    rw [gauss1D_def, gauss1D_def]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hβ.le
    have hsq : (s + k) ^ 2 ≤ (s - k) ^ 2 := by nlinarith
    have hmul : Real.pi * β ^ 2 * (s + k) ^ 2 ≤ Real.pi * β ^ 2 * (s - k) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hpb
    linarith

private lemma hasTemperateGrowth_coord_complex (i : Fin 3) :
    Function.HasTemperateGrowth (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (ξ i : ℂ)) :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).hasTemperateGrowth

private lemma hasTemperateGrowth_linear_combo_complex (γ : ℝ) :
    Function.HasTemperateGrowth (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ((ξ 0 + γ * ξ 1 : ℝ) : ℂ)) := by
  have h : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ((ξ 0 + γ * ξ 1 : ℝ) : ℂ)) =
      fun ξ ↦ (ξ 0 : ℂ) + (γ : ℂ) * (ξ 1 : ℂ) := by ext ξ; push_cast; ring
  rw [h]
  exact (hasTemperateGrowth_coord_complex 0).add
    ((Function.HasTemperateGrowth.const _).mul (hasTemperateGrowth_coord_complex 1))

/-- Frequency-space divergence-free Schwartz initial datum `â = (â₀, â₁, â₂)`:
- `â₀(ξ) = α₀ ξ₂ Φ_odd(ξ)`,
- `â₁(ξ) = α₀ γ ξ₂ Φ_odd(ξ)`,
- `â₂(ξ) = -α₀ (ξ₀ + γ ξ₁) Φ_odd(ξ)`. -/
def inflationFreqSchwartz (α₀ γ : ℝ) {β : ℝ} (hβ : 0 < β) (r : ℕ) :
    Fin 3 → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)
  | 0 => (α₀ : ℂ) •
      SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (ξ 2 : ℂ)) (packetOddSchwartz hβ r)
  | 1 => ((α₀ * γ : ℝ) : ℂ) •
      SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (ξ 2 : ℂ)) (packetOddSchwartz hβ r)
  | 2 => (-(α₀ : ℂ)) •
      SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ ((ξ 0 + γ * ξ 1 : ℝ) : ℂ)) (packetOddSchwartz hβ r)

theorem inflationFreqSchwartz_zero_apply (α₀ γ : ℝ) {β : ℝ} (hβ : 0 < β) (r : ℕ)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    inflationFreqSchwartz α₀ γ hβ r 0 ξ =
      ((α₀ * ξ 2 * (gauss1D β (ξ 0) * gauss1D 1 (ξ 1) *
        ∑ m ∈ Finset.range r, (gauss1D β (ξ 2 - shellFreq m) - gauss1D β (ξ 2 + shellFreq m))) :
        ℝ) : ℂ) := by
  simp only [inflationFreqSchwartz, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coord_complex 2),
    packetOddSchwartz_apply, smul_eq_mul]
  push_cast; ring

theorem inflationFreqSchwartz_one_apply (α₀ γ : ℝ) {β : ℝ} (hβ : 0 < β) (r : ℕ)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    inflationFreqSchwartz α₀ γ hβ r 1 ξ =
      ((α₀ * γ * ξ 2 * (gauss1D β (ξ 0) * gauss1D 1 (ξ 1) *
        ∑ m ∈ Finset.range r, (gauss1D β (ξ 2 - shellFreq m) - gauss1D β (ξ 2 + shellFreq m))) :
        ℝ) : ℂ) := by
  simp only [inflationFreqSchwartz, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coord_complex 2),
    packetOddSchwartz_apply, smul_eq_mul]
  push_cast; ring

theorem inflationFreqSchwartz_two_apply (α₀ γ : ℝ) {β : ℝ} (hβ : 0 < β) (r : ℕ)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    inflationFreqSchwartz α₀ γ hβ r 2 ξ =
      ((-α₀ * (ξ 0 + γ * ξ 1) * (gauss1D β (ξ 0) * gauss1D 1 (ξ 1) *
        ∑ m ∈ Finset.range r, (gauss1D β (ξ 2 - shellFreq m) - gauss1D β (ξ 2 + shellFreq m))) :
        ℝ) : ℂ) := by
  simp only [inflationFreqSchwartz, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_linear_combo_complex γ),
    packetOddSchwartz_apply, smul_eq_mul]
  push_cast; ring

theorem inflationFreqSchwartz_im_eq_zero (α₀ γ : ℝ) {β : ℝ} (hβ : 0 < β) (r : ℕ)
    (j : Fin 3) (ξ : EuclideanSpace ℝ (Fin 3)) :
    (inflationFreqSchwartz α₀ γ hβ r j ξ).im = 0 := by
  match j with
  | 0 => simp [inflationFreqSchwartz_zero_apply]
  | 1 => simp [inflationFreqSchwartz_one_apply]
  | 2 => simp [inflationFreqSchwartz_two_apply]

theorem inflationFreqSchwartz_even (α₀ γ : ℝ) {β : ℝ} (hβ : 0 < β) (r : ℕ)
    (j : Fin 3) (ξ : EuclideanSpace ℝ (Fin 3)) :
    inflationFreqSchwartz α₀ γ hβ r j (-ξ) = inflationFreqSchwartz α₀ γ hβ r j ξ := by
  match j with
  | 0 =>
    simp only [inflationFreqSchwartz, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coord_complex 2),
      packetOddSchwartz_neg, PiLp.neg_apply, smul_eq_mul]
    push_cast; ring
  | 1 =>
    simp only [inflationFreqSchwartz, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coord_complex 2),
      packetOddSchwartz_neg, PiLp.neg_apply, smul_eq_mul]
    push_cast; ring
  | 2 =>
    simp only [inflationFreqSchwartz, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_linear_combo_complex γ),
      packetOddSchwartz_neg, PiLp.neg_apply, smul_eq_mul]
    push_cast; ring

theorem inflationFreqSchwartz_star_eq (α₀ γ : ℝ) {β : ℝ} (hβ : 0 < β) (r : ℕ)
    (j : Fin 3) (ξ : EuclideanSpace ℝ (Fin 3)) :
    star (inflationFreqSchwartz α₀ γ hβ r j ξ) = inflationFreqSchwartz α₀ γ hβ r j (-ξ) := by
  rw [inflationFreqSchwartz_even, RCLike.star_def, Complex.conj_eq_iff_im]
  exact inflationFreqSchwartz_im_eq_zero α₀ γ hβ r j ξ

/-- Pointwise divergence-free identity in Fourier space: `∑ j, ξ_j â_j(ξ) = 0`. -/
theorem sum_coord_mul_inflationFreqSchwartz (α₀ γ : ℝ) {β : ℝ} (hβ : 0 < β) (r : ℕ)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    ∑ j : Fin 3, (ξ j : ℂ) * inflationFreqSchwartz α₀ γ hβ r j ξ = 0 := by
  simp only [Fin.sum_univ_three, inflationFreqSchwartz_zero_apply,
    inflationFreqSchwartz_one_apply, inflationFreqSchwartz_two_apply]
  push_cast; ring

/-- Real-valued physical-space Schwartz initial datum `a_j = Re (𝓕⁻ â_j)`. -/
def inflationDataSchwartz (α₀ γ : ℝ) {β : ℝ} (hβ : 0 < β) (r : ℕ) (j : Fin 3) :
    𝓢(EuclideanSpace ℝ (Fin 3), ℝ) :=
  (𝓕⁻ (inflationFreqSchwartz α₀ γ hβ r j)).postcompCLM Complex.reCLM

/-- Physical-space velocity field `a(x) = (a₀(x), a₁(x), a₂(x)) : ℝ³ → ℝ³`. -/
def inflationDataVec (α₀ γ : ℝ) {β : ℝ} (hβ : 0 < β) (r : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j ↦ inflationDataSchwartz α₀ γ hβ r j x

theorem inflationDataSchwartz_apply (α₀ γ : ℝ) {β : ℝ} (hβ : 0 < β) (r : ℕ) (j : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    inflationDataSchwartz α₀ γ hβ r j x = (𝓕⁻ (inflationFreqSchwartz α₀ γ hβ r j) x).re := rfl

@[simp] theorem inflationDataVec_apply (α₀ γ : ℝ) {β : ℝ} (hβ : 0 < β) (r : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    inflationDataVec α₀ γ hβ r x j = inflationDataSchwartz α₀ γ hβ r j x := rfl

theorem continuous_inflationDataVec (α₀ γ : ℝ) {β : ℝ} (hβ : 0 < β) (r : ℕ) :
    Continuous (inflationDataVec α₀ γ hβ r) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ (inflationDataSchwartz α₀ γ hβ r j).continuous)

/-- The physical-space initial datum `inflationDataVec` is everywhere divergence-free:
`∇ · a(x) = ∑ j, ∂_j a_j(x) = 0`. -/
theorem inflationDataVec_div_eq_zero (α₀ γ : ℝ) {β : ℝ} (hβ : 0 < β) (r : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ j : Fin 3, fderiv ℝ (fun y ↦ inflationDataVec α₀ γ hβ r y j) x
      (EuclideanSpace.single j (1 : ℝ)) = 0 := by
  have hterm (j : Fin 3) :
      fderiv ℝ (fun y ↦ inflationDataVec α₀ γ hβ r y j) x (EuclideanSpace.single j (1 : ℝ)) =
        (∂_{EuclideanSpace.single j (1 : ℝ)} (𝓕⁻ (inflationFreqSchwartz α₀ γ hβ r j)) x).re := by
    let g : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := 𝓕⁻ (inflationFreqSchwartz α₀ γ hβ r j)
    have hfun : (fun y ↦ inflationDataVec α₀ γ hβ r y j) = Complex.reCLM ∘ (g : _ → ℂ) := by
      ext y; rfl
    rw [hfun, fderiv_comp x Complex.reCLM.differentiableAt g.differentiableAt,
      ContinuousLinearMap.fderiv]
    simp [SchwartzMap.lineDerivOp_apply_eq_fderiv, g]
  simp_rw [hterm, ← Complex.re_sum]
  have hsum : ∑ j : Fin 3,
        ∂_{EuclideanSpace.single j (1 : ℝ)} (𝓕⁻ (inflationFreqSchwartz α₀ γ hβ r j)) x = 0 := by
    have hline (j : Fin 3) :
        ∂_{EuclideanSpace.single j (1 : ℝ)} (𝓕⁻ (inflationFreqSchwartz α₀ γ hβ r j)) =
          𝓕⁻ ((2 * Real.pi * Complex.I) •
            SchwartzMap.smulLeftCLM ℂ (inner ℝ · (EuclideanSpace.single j (1 : ℝ)))
              (inflationFreqSchwartz α₀ γ hβ r j)) :=
      SchwartzMap.lineDerivOp_fourierInv_eq _ _
    simp_rw [hline]
    have hzero : ∑ j : Fin 3, (2 * Real.pi * Complex.I) •
        SchwartzMap.smulLeftCLM ℂ (inner ℝ · (EuclideanSpace.single j (1 : ℝ)))
          (inflationFreqSchwartz α₀ γ hβ r j) = 0 := by
      ext ξ
      simp only [sum_apply, smul_apply, zero_apply, smul_eq_mul]
      have hinner (j : Fin 3) :
          SchwartzMap.smulLeftCLM ℂ (inner ℝ · (EuclideanSpace.single j (1 : ℝ)))
              (inflationFreqSchwartz α₀ γ hβ r j) ξ =
            (ξ j : ℂ) * inflationFreqSchwartz α₀ γ hβ r j ξ := by
        have hg : Function.HasTemperateGrowth
            (fun y : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ y (EuclideanSpace.single j (1 : ℝ))) := by
          have h := (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).hasTemperateGrowth
          simpa [real_inner_comm] using h
        rw [SchwartzMap.smulLeftCLM_apply_apply hg, EuclideanSpace.inner_single_right, one_mul,
          Complex.real_smul, conj_trivial]
      simp_rw [hinner, ← Finset.mul_sum, sum_coord_mul_inflationFreqSchwartz, mul_zero]
    have hF : ∑ j : Fin 3,
          (𝓕⁻ ((2 * Real.pi * Complex.I) •
            SchwartzMap.smulLeftCLM ℂ (inner ℝ · (EuclideanSpace.single j (1 : ℝ)))
              (inflationFreqSchwartz α₀ γ hβ r j)) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) = 0 := by
      have hsum_eq : ∑ j : Fin 3,
            (𝓕⁻ ((2 * Real.pi * Complex.I) •
              SchwartzMap.smulLeftCLM ℂ (inner ℝ · (EuclideanSpace.single j (1 : ℝ)))
                (inflationFreqSchwartz α₀ γ hβ r j)) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) =
          𝓕⁻ (∑ j : Fin 3, (2 * Real.pi * Complex.I) •
            SchwartzMap.smulLeftCLM ℂ (inner ℝ · (EuclideanSpace.single j (1 : ℝ)))
              (inflationFreqSchwartz α₀ γ hβ r j)) := by
        simp only [Fin.sum_univ_three, FourierInvAdd.fourierInv_add]
      rw [hsum_eq, hzero, SchwartzMap.fourierInv_apply_eq,
        ← SchwartzMap.fourierTransformCLM_apply ℂ, map_zero, map_zero]
    simpa [sum_apply] using congrArg (fun f : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) ↦ f x) hF
  rw [hsum, Complex.zero_re]

end InflationData

/-! ### 2. 3D Fubini factorization and uniform Besov-`Ḃ^{-1, ∞}_∞` heat bound -/

section FubiniAndBesov

private def fin3ProdEquiv : EuclideanSpace ℝ (Fin 3) ≃ᵐ (ℝ × ℝ) × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    { toFun := fun f ↦ ((f 0, f 1), f 2)
      invFun := fun p ↦ ![p.1.1, p.1.2, p.2]
      left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      measurable_toFun := ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).prodMk
        (measurable_pi_apply 2)
      measurable_invFun := Measurable.of_eval fun i ↦ by
        match i with
        | 0 => exact measurable_fst.comp measurable_fst
        | 1 => exact measurable_snd.comp measurable_fst
        | 2 => exact measurable_snd }

private lemma measurePreserving_fin3ProdEquiv :
    MeasurePreserving fin3ProdEquiv volume ((volume.prod volume).prod volume) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  let e1 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0
  let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × (Fin 1 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0
  let e3 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hfull : MeasurePreserving
      (fun f : Fin 3 → ℝ ↦ (f 0, (f 1, f 2))) volume (volume.prod (volume.prod volume)) := by
    have hstep : (fun f : Fin 3 → ℝ ↦ (f 0, (f 1, f 2))) =
        (Prod.map id (Prod.map id e3 ∘ e2)) ∘ e1 := by ext f <;> rfl
    rw [hstep]
    exact ((MeasurePreserving.id volume).prod
      (((MeasurePreserving.id volume).prod
        (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)).comp
        (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0))).comp
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)
  exact ((MeasureTheory.measurePreserving_prodAssoc volume volume volume).symm.comp hfull).comp h1

/-- Fubini factorization of 3D separable functions on `EuclideanSpace ℝ (Fin 3)`. -/
theorem integral_euclideanSpace_fin3_prod (f₀ f₁ f₂ : ℝ → ℝ) :
    ∫ ξ : EuclideanSpace ℝ (Fin 3), f₀ (ξ 0) * f₁ (ξ 1) * f₂ (ξ 2) =
      (∫ x₀ : ℝ, f₀ x₀) * (∫ x₁ : ℝ, f₁ x₁) * (∫ x₂ : ℝ, f₂ x₂) := by
  have hchg := measurePreserving_fin3ProdEquiv.integral_comp fin3ProdEquiv.measurableEmbedding
    (fun p : (ℝ × ℝ) × ℝ ↦ f₀ p.1.1 * f₁ p.1.2 * f₂ p.2)
  have h1 := integral_prod_mul (μ := (volume : Measure ℝ).prod volume) (ν := (volume : Measure ℝ))
    (fun q : ℝ × ℝ ↦ f₀ q.1 * f₁ q.2) f₂
  have h2 := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) f₀ f₁
  exact hchg.trans (h1.trans (by rw [h2]))

/-- Integrability of 3D separable functions on `EuclideanSpace ℝ (Fin 3)`. -/
theorem integrable_euclideanSpace_fin3_prod {f₀ f₁ f₂ : ℝ → ℝ}
    (h₀ : Integrable f₀ volume) (h₁ : Integrable f₁ volume) (h₂ : Integrable f₂ volume) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ f₀ (ξ 0) * f₁ (ξ 1) * f₂ (ξ 2)) volume :=
  (measurePreserving_fin3ProdEquiv.integrable_comp_emb fin3ProdEquiv.measurableEmbedding).mpr
    ((h₀.mul_prod h₁).mul_prod h₂)

/-- Uniform Besov-`Ḃ^{-1, ∞}_∞` Fourier `L¹` bound for `inflationFreqSchwartz`:
for all `α₀ ≥ 0`, `γ ∈ [0, 1]`, `β ≥ 1`, `r : ℕ`, `j : Fin 3`, `t > 0`,
`√t * ∫ ‖exp(-4 π² t ‖ξ‖²) * â_j(ξ)‖ dξ ≤ 32 * α₀` (independent of `γ, β, r, t`!). -/
theorem sqrt_mul_integral_heat_inflationFreqSchwartz_le {α₀ γ β : ℝ} (hα₀ : 0 ≤ α₀)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : 1 ≤ β) (r : ℕ) (j : Fin 3) {t : ℝ} (ht : 0 < t) :
    Real.sqrt t * ∫ ξ : EuclideanSpace ℝ (Fin 3),
        ‖(Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) *
          inflationFreqSchwartz α₀ γ (lt_of_lt_of_le zero_lt_one hβ) r j ξ‖ ≤
      32 * α₀ := by
  have hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hnorm_split (ξ : EuclideanSpace ℝ (Fin 3)) :
      Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) =
        Real.exp (-(4 * Real.pi ^ 2 * t * ξ 0 ^ 2)) *
          Real.exp (-(4 * Real.pi ^ 2 * t * ξ 1 ^ 2)) *
          Real.exp (-(4 * Real.pi ^ 2 * t * ξ 2 ^ 2)) := by
    rw [EuclideanSpace.norm_sq_eq, ← Real.exp_add, ← Real.exp_add]
    congr 1; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]; ring
  have hsum_inv_k : ∑ m ∈ Finset.range r, (shellFreq m)⁻¹ ≤ 1 := by
    have hterm (m : ℕ) : (shellFreq m)⁻¹ = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ m := by
      rw [shellFreq_def, pow_succ', mul_inv, one_div, inv_pow]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
    have hdiv : ((1 / 4 : ℝ) ^ r - 1) / (1 / 4 - 1) = (4 / 3) * (1 - (1 / 4 : ℝ) ^ r) := by ring
    rw [hdiv]; nlinarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ r by positivity]
  have hsqrt_x1 : Real.sqrt t *
      ∫ x₁ : ℝ, Real.exp (-(4 * Real.pi ^ 2 * t * x₁ ^ 2)) * gauss1D 1 x₁ ≤ 1 := by
    calc Real.sqrt t * ∫ x₁ : ℝ, Real.exp (-(4 * Real.pi ^ 2 * t * x₁ ^ 2)) * gauss1D 1 x₁
      _ ≤ Real.sqrt t * (2 * Real.sqrt (Real.pi * t))⁻¹ :=
          mul_le_mul_of_nonneg_left
            ((integral_exp_mul_gauss1D_one_le ht).trans (min_le_right _ _)) (Real.sqrt_nonneg t)
      _ = (2 * Real.sqrt Real.pi)⁻¹ := by
          rw [Real.sqrt_mul Real.pi_pos.le]
          field_simp [(Real.sqrt_pos.mpr ht).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
      _ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr (by
          have h1 : (1 : ℝ) ≤ Real.sqrt Real.pi := by
            rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith [Real.pi_gt_three]
          linarith))
  have hsqrt_abs_x1 : Real.sqrt t *
      ∫ x₁ : ℝ, |x₁| * Real.exp (-(4 * Real.pi ^ 2 * t * x₁ ^ 2)) * gauss1D 1 x₁ ≤ 2 := by
    calc Real.sqrt t *
          ∫ x₁ : ℝ, |x₁| * Real.exp (-(4 * Real.pi ^ 2 * t * x₁ ^ 2)) * gauss1D 1 x₁
      _ ≤ Real.sqrt t * (2 * (2 * Real.sqrt (Real.pi * t))⁻¹) :=
          mul_le_mul_of_nonneg_left
            ((integral_abs_mul_exp_mul_gauss1D_one_le ht).trans
              (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two)) (Real.sqrt_nonneg t)
      _ = (Real.sqrt Real.pi)⁻¹ := by
          rw [Real.sqrt_mul Real.pi_pos.le]
          field_simp [(Real.sqrt_pos.mpr ht).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
      _ ≤ 2 := (inv_le_one_iff₀.mpr (Or.inr (by
          rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith [Real.pi_gt_three]))).trans
          (by norm_num)
  have hint_e (c : ℝ) (hc : 0 < c) :
      Integrable (fun u : ℝ ↦ Real.exp (-(4 * Real.pi ^ 2 * t * u ^ 2)) * gauss1D c u) volume :=
    (integrable_gauss1D hc).mono'
      (by simp_rw [gauss1D_def]; fun_prop : Continuous fun u : ℝ ↦
        Real.exp (-(4 * Real.pi ^ 2 * t * u ^ 2)) * gauss1D c u).aestronglyMeasurable
      (.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (gauss1D_nonneg hc.le _))]
        exact mul_le_of_le_one_left (gauss1D_nonneg hc.le _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  have hint_ae (c : ℝ) (hc : 0 < c) :
      Integrable (fun u : ℝ ↦
        |u| * Real.exp (-(4 * Real.pi ^ 2 * t * u ^ 2)) * gauss1D c u) volume :=
    (integrable_abs_mul_gauss1D hc).mono'
      (by simp_rw [gauss1D_def]; fun_prop : Continuous fun u : ℝ ↦
        |u| * Real.exp (-(4 * Real.pi ^ 2 * t * u ^ 2)) * gauss1D c u).aestronglyMeasurable
      (.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
          (gauss1D_nonneg hc.le _))]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (abs_nonneg _)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) (gauss1D_nonneg hc.le _))
  have hint_shift_plain (k : ℝ) :
      Integrable (fun u : ℝ ↦
        Real.exp (-(4 * Real.pi ^ 2 * t * u ^ 2)) * gauss1D β (u - k)) volume :=
    ((integrable_gauss1D hβ0).comp_sub_right k).mono'
      (by simp_rw [gauss1D_def]; fun_prop : Continuous fun u : ℝ ↦
        Real.exp (-(4 * Real.pi ^ 2 * t * u ^ 2)) * gauss1D β (u - k)).aestronglyMeasurable
      (.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (gauss1D_nonneg hβ0.le _))]
        exact mul_le_of_le_one_left (gauss1D_nonneg hβ0.le _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  have hint_shift_abs (k : ℝ) :
      Integrable (fun u : ℝ ↦
        |u| * Real.exp (-(4 * Real.pi ^ 2 * t * u ^ 2)) * gauss1D β (u - k)) volume := by
    have hdom : Integrable (fun u : ℝ ↦ (|u - k| + |k|) * gauss1D β (u - k)) volume := by
      have h1 := ((integrable_abs_mul_gauss1D hβ0).comp_sub_right k).add
        (((integrable_gauss1D hβ0).comp_sub_right k).const_mul |k|)
      exact h1.congr (.of_forall fun u ↦ by simp [add_mul])
    refine hdom.mono'
      (by simp_rw [gauss1D_def]; fun_prop : Continuous fun u : ℝ ↦
        |u| * Real.exp (-(4 * Real.pi ^ 2 * t * u ^ 2)) * gauss1D β (u - k)).aestronglyMeasurable
      (.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
      (gauss1D_nonneg hβ0.le _))]
    calc |u| * Real.exp (-(4 * Real.pi ^ 2 * t * u ^ 2)) * gauss1D β (u - k)
      _ ≤ |u| * 1 * gauss1D β (u - k) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) (abs_nonneg _))
            (gauss1D_nonneg hβ0.le _)
      _ ≤ (|u - k| + |k|) * gauss1D β (u - k) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right
            (by simpa [sub_add_cancel] using abs_add_le (u - k) k) (gauss1D_nonneg hβ0.le _)
  have hx0_le : ∫ x₀ : ℝ, Real.exp (-(4 * Real.pi ^ 2 * t * x₀ ^ 2)) * gauss1D β x₀ ≤ 1 := by
    calc ∫ x₀ : ℝ, Real.exp (-(4 * Real.pi ^ 2 * t * x₀ ^ 2)) * gauss1D β x₀
      _ ≤ ∫ x₀ : ℝ, gauss1D β x₀ := integral_mono (hint_e β hβ0) (integrable_gauss1D hβ0) fun x₀ ↦
          mul_le_of_le_one_left (gauss1D_nonneg hβ0.le _)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      _ = 1 := integral_gauss1D hβ0
  have hx0_abs_le : ∫ x₀ : ℝ, |x₀| * Real.exp (-(4 * Real.pi ^ 2 * t * x₀ ^ 2)) * gauss1D β x₀ ≤
      2 := by
    have h2 : ∫ x₀ : ℝ, |x₀| * gauss1D β x₀ ≤ 2 := by
      calc ∫ x₀ : ℝ, |x₀| * gauss1D β x₀
        _ = ∫ x₀ in {x₀ : ℝ | (0 : ℝ) ≤ |x₀|}, |x₀| * gauss1D β x₀ := by simp [abs_nonneg]
        _ ≤ 2 * β⁻¹ * Real.exp (-(Real.pi / 4) * (β * 0) ^ 2) :=
            setIntegral_abs_mul_gauss1D_tail_le hβ0 le_rfl
        _ = 2 * β⁻¹ := by simp
        _ ≤ 2 := by
            have : β⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr hβ)
            linarith
    exact (integral_mono (hint_ae β hβ0) (integrable_abs_mul_gauss1D hβ0) fun x₀ ↦
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
        (gauss1D_nonneg hβ0.le _)).trans h2
  have hx1_le : ∫ x₁ : ℝ, Real.exp (-(4 * Real.pi ^ 2 * t * x₁ ^ 2)) * gauss1D 1 x₁ ≤ 1 :=
    (integral_exp_mul_gauss1D_one_le ht).trans (min_le_left _ _)
  have hx1_abs_le :
      ∫ x₁ : ℝ, |x₁| * Real.exp (-(4 * Real.pi ^ 2 * t * x₁ ^ 2)) * gauss1D 1 x₁ ≤ 2 :=
    (integral_abs_mul_exp_mul_gauss1D_one_le ht).trans
      (by have h := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ)
            (2 * Real.sqrt (Real.pi * t))⁻¹) zero_le_two; linarith)
  have hx1_nn : 0 ≤ ∫ x₁ : ℝ, Real.exp (-(4 * Real.pi ^ 2 * t * x₁ ^ 2)) * gauss1D 1 x₁ :=
    integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (gauss1D_nonneg zero_le_one _)
  have hx1_abs_nn :
      0 ≤ ∫ x₁ : ℝ, |x₁| * Real.exp (-(4 * Real.pi ^ 2 * t * x₁ ^ 2)) * gauss1D 1 x₁ :=
    integral_nonneg fun _ ↦
      mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (gauss1D_nonneg zero_le_one _)
  have hint_lhs : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      ‖(Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) *
        inflationFreqSchwartz α₀ γ hβ0 r j ξ‖) volume := by
    refine ((inflationFreqSchwartz α₀ γ hβ0 r j).integrable.norm).mono'
      (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_norm.pow 2)).neg))).mul
        (inflationFreqSchwartz α₀ γ hβ0 r j).continuous).norm).aestronglyMeasurable
      (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hsym_abs (k : ℝ) :
      ∫ x₂ : ℝ, |x₂| * Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ + k) =
        ∫ x₂ : ℝ, |x₂| * Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ - k) := by
    rw [← integral_neg_eq_self (fun x₂ : ℝ ↦
      |x₂| * Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ - k)) volume]
    refine integral_congr_ae (.of_forall fun x₂ ↦ ?_)
    have h1 : gauss1D β (-x₂ - k) = gauss1D β (x₂ + k) := by
      rw [← gauss1D_neg]; congr 1; ring
    simp [h1]
  have hsym_plain (k : ℝ) :
      ∫ x₂ : ℝ, Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ + k) =
        ∫ x₂ : ℝ, Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ - k) := by
    rw [← integral_neg_eq_self (fun x₂ : ℝ ↦
      Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ - k)) volume]
    refine integral_congr_ae (.of_forall fun x₂ ↦ ?_)
    have h1 : gauss1D β (-x₂ - k) = gauss1D β (x₂ + k) := by
      rw [← gauss1D_neg]; congr 1; ring
    simp [h1]
  have hint_m_abs (m : ℕ) : Integrable (fun x₂ : ℝ ↦
      |x₂| * Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ - shellFreq m) +
        |x₂| * Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ + shellFreq m))
      volume :=
    ((hint_shift_abs (shellFreq m)).add (hint_shift_abs (-shellFreq m))).congr
      (.of_forall fun _ ↦ by simp [sub_neg_eq_add])
  have hint_m_plain (m : ℕ) : Integrable (fun x₂ : ℝ ↦
      Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ - shellFreq m) +
        Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ + shellFreq m)) volume :=
    ((hint_shift_plain (shellFreq m)).add (hint_shift_plain (-shellFreq m))).congr
      (.of_forall fun _ ↦ by simp [sub_neg_eq_add])
  have hx2_abs_sum :
      ∫ x₂ : ℝ, ∑ m ∈ Finset.range r,
          (|x₂| * Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ - shellFreq m) +
            |x₂| * Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ + shellFreq m)) ≤
        3 * (∑ m ∈ Finset.range r, shellFreq m * Real.exp (-(Real.pi ^ 2 * t * shellFreq m ^ 2))) +
          8 := by
    rw [integral_finsetSum _ fun m _ ↦ hint_m_abs m]
    calc ∑ m ∈ Finset.range r, ∫ x₂ : ℝ,
          (|x₂| * Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ - shellFreq m) +
            |x₂| * Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ + shellFreq m))
      _ = ∑ m ∈ Finset.range r, 2 * ∫ x₂ : ℝ,
            |x₂| * Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ - shellFreq m) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [integral_add (hint_shift_abs (shellFreq m))
            (by simpa [sub_neg_eq_add] using hint_shift_abs (-shellFreq m)), hsym_abs]; ring
      _ ≤ ∑ m ∈ Finset.range r, 2 * ((3 / 2) * shellFreq m *
            Real.exp (-(Real.pi ^ 2 * t * shellFreq m ^ 2)) + 4 * (β * shellFreq m)⁻¹) :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
            (integral_abs_mul_exp_mul_gauss1D_shift_le hβ (four_le_shellFreq m) ht.le) zero_le_two
      _ = 3 * (∑ m ∈ Finset.range r,
            shellFreq m * Real.exp (-(Real.pi ^ 2 * t * shellFreq m ^ 2))) +
          8 * β⁻¹ * (∑ m ∈ Finset.range r, (shellFreq m)⁻¹) := by
          simp_rw [mul_add, Finset.sum_add_distrib, mul_inv]
          congr 1
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 3 * (∑ m ∈ Finset.range r,
            shellFreq m * Real.exp (-(Real.pi ^ 2 * t * shellFreq m ^ 2))) + 8 := by
          have hβinv : β⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr hβ)
          have hsum_nn : 0 ≤ ∑ m ∈ Finset.range r, (shellFreq m)⁻¹ :=
            Finset.sum_nonneg fun m _ ↦ inv_nonneg.mpr (shellFreq_pos m).le
          have h8 : 8 * β⁻¹ * (∑ m ∈ Finset.range r, (shellFreq m)⁻¹) ≤ 8 := by
            calc 8 * β⁻¹ * (∑ m ∈ Finset.range r, (shellFreq m)⁻¹)
              _ ≤ 8 * 1 * 1 := by gcongr
              _ = 8 := by ring
          linarith
  have hx2_plain_sum :
      ∫ x₂ : ℝ, ∑ m ∈ Finset.range r,
          (Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ - shellFreq m) +
            Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ + shellFreq m)) ≤
        (1 / 2) * (∑ m ∈ Finset.range r,
          shellFreq m * Real.exp (-(Real.pi ^ 2 * t * shellFreq m ^ 2))) + 4 := by
    rw [integral_finsetSum _ fun m _ ↦ hint_m_plain m]
    calc ∑ m ∈ Finset.range r, ∫ x₂ : ℝ,
          (Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ - shellFreq m) +
            Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ + shellFreq m))
      _ = ∑ m ∈ Finset.range r, 2 * ∫ x₂ : ℝ,
            Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ - shellFreq m) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [integral_add (hint_shift_plain (shellFreq m))
            (by simpa [sub_neg_eq_add] using hint_shift_plain (-shellFreq m)), hsym_plain]; ring
      _ ≤ ∑ m ∈ Finset.range r, 2 * (Real.exp (-(Real.pi ^ 2 * t * shellFreq m ^ 2)) +
            2 * (β * shellFreq m)⁻¹) :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
            (integral_exp_mul_gauss1D_shift_le hβ (four_le_shellFreq m) ht.le) zero_le_two
      _ ≤ ∑ m ∈ Finset.range r,
            ((1 / 2) * (shellFreq m * Real.exp (-(Real.pi ^ 2 * t * shellFreq m ^ 2))) +
              4 * β⁻¹ * (shellFreq m)⁻¹) :=
          Finset.sum_le_sum fun m _ ↦ by
            have hk4 := four_le_shellFreq m
            have he := (Real.exp_pos (-(Real.pi ^ 2 * t * shellFreq m ^ 2))).le
            rw [mul_add, mul_inv]; nlinarith
      _ = (1 / 2) * (∑ m ∈ Finset.range r,
            shellFreq m * Real.exp (-(Real.pi ^ 2 * t * shellFreq m ^ 2))) +
          4 * β⁻¹ * (∑ m ∈ Finset.range r, (shellFreq m)⁻¹) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (1 / 2) * (∑ m ∈ Finset.range r,
            shellFreq m * Real.exp (-(Real.pi ^ 2 * t * shellFreq m ^ 2))) + 4 := by
          have hβinv : β⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr hβ)
          have hsum_nn : 0 ≤ ∑ m ∈ Finset.range r, (shellFreq m)⁻¹ :=
            Finset.sum_nonneg fun m _ ↦ inv_nonneg.mpr (shellFreq_pos m).le
          have h4 : 4 * β⁻¹ * (∑ m ∈ Finset.range r, (shellFreq m)⁻¹) ≤ 4 := by
            calc 4 * β⁻¹ * (∑ m ∈ Finset.range r, (shellFreq m)⁻¹)
              _ ≤ 4 * 1 * 1 := by gcongr
              _ = 4 := by ring
          linarith
  have hsum_abs_int : Integrable (fun x₂ : ℝ ↦ ∑ m ∈ Finset.range r,
      (|x₂| * Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ - shellFreq m) +
        |x₂| * Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ + shellFreq m)))
      volume :=
    integrable_finsetSum _ fun m _ ↦ hint_m_abs m
  have hsum_plain_int : Integrable (fun x₂ : ℝ ↦ ∑ m ∈ Finset.range r,
      (Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ - shellFreq m) +
        Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ + shellFreq m))) volume :=
    integrable_finsetSum _ fun m _ ↦ hint_m_plain m
  have hsqrt_sum : Real.sqrt t * (∑ m ∈ Finset.range r,
      shellFreq m * Real.exp (-(Real.pi ^ 2 * t * shellFreq m ^ 2))) ≤ 8 / 3 := by
    rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl fun m _ ↦ by ring).le.trans (sum_lacunary_sqrt_mul_exp_le ht r)
  have hcase01 (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ α₀)
      (hpt : ∀ ξ : EuclideanSpace ℝ (Fin 3),
        ‖(Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) *
            inflationFreqSchwartz α₀ γ hβ0 r j ξ‖ ≤
          c * ((Real.exp (-(4 * Real.pi ^ 2 * t * ξ 0 ^ 2)) * gauss1D β (ξ 0)) *
            (Real.exp (-(4 * Real.pi ^ 2 * t * ξ 1 ^ 2)) * gauss1D 1 (ξ 1)) *
            ∑ m ∈ Finset.range r,
              (|ξ 2| * Real.exp (-(4 * Real.pi ^ 2 * t * ξ 2 ^ 2)) *
                  gauss1D β (ξ 2 - shellFreq m) +
                |ξ 2| * Real.exp (-(4 * Real.pi ^ 2 * t * ξ 2 ^ 2)) *
                  gauss1D β (ξ 2 + shellFreq m)))) :
      Real.sqrt t * ∫ ξ : EuclideanSpace ℝ (Fin 3),
          ‖(Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) *
            inflationFreqSchwartz α₀ γ hβ0 r j ξ‖ ≤ 32 * α₀ := by
    have hdom_int :=
      (integrable_euclideanSpace_fin3_prod (hint_e β hβ0) (hint_e 1 one_pos)
        hsum_abs_int).const_mul c
    have hI := integral_mono hint_lhs hdom_int hpt
    rw [integral_const_mul, integral_euclideanSpace_fin3_prod
      (fun x₀ ↦ Real.exp (-(4 * Real.pi ^ 2 * t * x₀ ^ 2)) * gauss1D β x₀)
      (fun x₁ ↦ Real.exp (-(4 * Real.pi ^ 2 * t * x₁ ^ 2)) * gauss1D 1 x₁)
      (fun x₂ ↦ ∑ m ∈ Finset.range r,
        (|x₂| * Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ - shellFreq m) +
          |x₂| * Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ + shellFreq m)))] at hI
    set S := ∑ m ∈ Finset.range r, shellFreq m * Real.exp (-(Real.pi ^ 2 * t * shellFreq m ^ 2))
    set X1 := ∫ x₁ : ℝ, Real.exp (-(4 * Real.pi ^ 2 * t * x₁ ^ 2)) * gauss1D 1 x₁
    have hS_nn : 0 ≤ S :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (shellFreq_pos m).le (Real.exp_pos _).le
    have hmul : Real.sqrt t * ((∫ x₀ : ℝ, Real.exp (-(4 * Real.pi ^ 2 * t * x₀ ^ 2)) *
          gauss1D β x₀) * X1 * ∫ x₂ : ℝ, ∑ m ∈ Finset.range r,
            (|x₂| * Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ - shellFreq m) +
              |x₂| * Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ + shellFreq m))) ≤
        16 := by
      have h1 : (∫ x₀ : ℝ, Real.exp (-(4 * Real.pi ^ 2 * t * x₀ ^ 2)) * gauss1D β x₀) * X1 *
          (∫ x₂ : ℝ, ∑ m ∈ Finset.range r,
            (|x₂| * Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ - shellFreq m) +
              |x₂| * Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ + shellFreq m))) ≤
          1 * X1 * (3 * S + 8) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hx0_le hx1_nn) hx2_abs_sum
          (integral_nonneg fun x₂ ↦ Finset.sum_nonneg fun m _ ↦
            add_nonneg (mul_nonneg (by positivity) (gauss1D_nonneg hβ0.le _))
              (mul_nonneg (by positivity) (gauss1D_nonneg hβ0.le _)))
          (by positivity)
      calc Real.sqrt t * _
        _ ≤ Real.sqrt t * (X1 * (3 * S + 8)) := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg t)
        _ = 3 * X1 * (Real.sqrt t * S) + 8 * (Real.sqrt t * X1) := by ring
        _ ≤ 3 * 1 * (8 / 3) + 8 * 1 := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left hsqrt_x1 (by norm_num))
            exact mul_le_mul (mul_le_mul_of_nonneg_left hx1_le (by norm_num)) hsqrt_sum
              (mul_nonneg (Real.sqrt_nonneg t) hS_nn) (by norm_num)
        _ = 16 := by norm_num
    calc Real.sqrt t * ∫ ξ : EuclideanSpace ℝ (Fin 3),
            ‖(Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) *
              inflationFreqSchwartz α₀ γ hβ0 r j ξ‖
      _ ≤ c * (Real.sqrt t * ((∫ x₀ : ℝ, Real.exp (-(4 * Real.pi ^ 2 * t * x₀ ^ 2)) *
            gauss1D β x₀) * X1 * ∫ x₂ : ℝ, ∑ m ∈ Finset.range r,
              (|x₂| * Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ - shellFreq m) +
                |x₂| * Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) *
                  gauss1D β (x₂ + shellFreq m)))) := by
          rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hI (Real.sqrt_nonneg t)
      _ ≤ c * 16 := mul_le_mul_of_nonneg_left hmul hc0
      _ ≤ α₀ * 16 := mul_le_mul_of_nonneg_right hc (by norm_num)
      _ ≤ 32 * α₀ := by linarith
  have hsum_abs_diff (x₂ : ℝ) :
      |∑ m ∈ Finset.range r, (gauss1D β (x₂ - shellFreq m) - gauss1D β (x₂ + shellFreq m))| ≤
        ∑ m ∈ Finset.range r, (gauss1D β (x₂ - shellFreq m) + gauss1D β (x₂ + shellFreq m)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦
      (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (gauss1D_nonneg hβ0.le _),
        abs_of_nonneg (gauss1D_nonneg hβ0.le _)]))
  match j with
  | 0 =>
    refine hcase01 α₀ hα₀ le_rfl fun ξ ↦ ?_
    rw [inflationFreqSchwartz_zero_apply, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, hnorm_split,
      abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hα₀,
      abs_of_nonneg (gauss1D_nonneg hβ0.le _), abs_of_nonneg (gauss1D_nonneg zero_le_one _)]
    have hg01 : 0 ≤ gauss1D β (ξ 0) * gauss1D 1 (ξ 1) :=
      mul_nonneg (gauss1D_nonneg hβ0.le _) (gauss1D_nonneg zero_le_one _)
    calc Real.exp (-(4 * Real.pi ^ 2 * t * ξ 0 ^ 2)) * Real.exp (-(4 * Real.pi ^ 2 * t * ξ 1 ^ 2)) *
          Real.exp (-(4 * Real.pi ^ 2 * t * ξ 2 ^ 2)) *
          (α₀ * |ξ 2| * (gauss1D β (ξ 0) * gauss1D 1 (ξ 1) *
            |∑ m ∈ Finset.range r,
              (gauss1D β (ξ 2 - shellFreq m) - gauss1D β (ξ 2 + shellFreq m))|))
      _ ≤ Real.exp (-(4 * Real.pi ^ 2 * t * ξ 0 ^ 2)) *
          Real.exp (-(4 * Real.pi ^ 2 * t * ξ 1 ^ 2)) *
          Real.exp (-(4 * Real.pi ^ 2 * t * ξ 2 ^ 2)) *
          (α₀ * |ξ 2| * (gauss1D β (ξ 0) * gauss1D 1 (ξ 1) *
            ∑ m ∈ Finset.range r,
              (gauss1D β (ξ 2 - shellFreq m) + gauss1D β (ξ 2 + shellFreq m)))) := by
          gcongr; exact hsum_abs_diff (ξ 2)
      _ = _ := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  | 1 =>
    refine hcase01 (α₀ * γ) (mul_nonneg hα₀ hγ0) (mul_le_of_le_one_right hα₀ hγ1) fun ξ ↦ ?_
    rw [inflationFreqSchwartz_one_apply, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, hnorm_split,
      abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hα₀, abs_of_nonneg hγ0,
      abs_of_nonneg (gauss1D_nonneg hβ0.le _), abs_of_nonneg (gauss1D_nonneg zero_le_one _)]
    have hg01 : 0 ≤ gauss1D β (ξ 0) * gauss1D 1 (ξ 1) :=
      mul_nonneg (gauss1D_nonneg hβ0.le _) (gauss1D_nonneg zero_le_one _)
    calc Real.exp (-(4 * Real.pi ^ 2 * t * ξ 0 ^ 2)) * Real.exp (-(4 * Real.pi ^ 2 * t * ξ 1 ^ 2)) *
          Real.exp (-(4 * Real.pi ^ 2 * t * ξ 2 ^ 2)) *
          (α₀ * γ * |ξ 2| * (gauss1D β (ξ 0) * gauss1D 1 (ξ 1) *
            |∑ m ∈ Finset.range r,
              (gauss1D β (ξ 2 - shellFreq m) - gauss1D β (ξ 2 + shellFreq m))|))
      _ ≤ Real.exp (-(4 * Real.pi ^ 2 * t * ξ 0 ^ 2)) *
          Real.exp (-(4 * Real.pi ^ 2 * t * ξ 1 ^ 2)) *
          Real.exp (-(4 * Real.pi ^ 2 * t * ξ 2 ^ 2)) *
          (α₀ * γ * |ξ 2| * (gauss1D β (ξ 0) * gauss1D 1 (ξ 1) *
            ∑ m ∈ Finset.range r,
              (gauss1D β (ξ 2 - shellFreq m) + gauss1D β (ξ 2 + shellFreq m)))) := by
          gcongr; exact hsum_abs_diff (ξ 2)
      _ = _ := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  | 2 =>
    set F0 : EuclideanSpace ℝ (Fin 3) → ℝ := fun ξ ↦
      (|ξ 0| * Real.exp (-(4 * Real.pi ^ 2 * t * ξ 0 ^ 2)) * gauss1D β (ξ 0)) *
        (Real.exp (-(4 * Real.pi ^ 2 * t * ξ 1 ^ 2)) * gauss1D 1 (ξ 1)) *
        ∑ m ∈ Finset.range r,
          (Real.exp (-(4 * Real.pi ^ 2 * t * ξ 2 ^ 2)) * gauss1D β (ξ 2 - shellFreq m) +
            Real.exp (-(4 * Real.pi ^ 2 * t * ξ 2 ^ 2)) * gauss1D β (ξ 2 + shellFreq m))
    set F1 : EuclideanSpace ℝ (Fin 3) → ℝ := fun ξ ↦
      (Real.exp (-(4 * Real.pi ^ 2 * t * ξ 0 ^ 2)) * gauss1D β (ξ 0)) *
        (|ξ 1| * Real.exp (-(4 * Real.pi ^ 2 * t * ξ 1 ^ 2)) * gauss1D 1 (ξ 1)) *
        ∑ m ∈ Finset.range r,
          (Real.exp (-(4 * Real.pi ^ 2 * t * ξ 2 ^ 2)) * gauss1D β (ξ 2 - shellFreq m) +
            Real.exp (-(4 * Real.pi ^ 2 * t * ξ 2 ^ 2)) * gauss1D β (ξ 2 + shellFreq m))
    have hF0_int : Integrable F0 volume :=
      integrable_euclideanSpace_fin3_prod (hint_ae β hβ0) (hint_e 1 one_pos) hsum_plain_int
    have hF1_int : Integrable F1 volume :=
      integrable_euclideanSpace_fin3_prod (hint_e β hβ0) (hint_ae 1 one_pos) hsum_plain_int
    have hpt (ξ : EuclideanSpace ℝ (Fin 3)) :
        ‖(Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) *
            inflationFreqSchwartz α₀ γ hβ0 r 2 ξ‖ ≤
          α₀ * (F0 ξ + F1 ξ) := by
      rw [inflationFreqSchwartz_two_apply, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, hnorm_split,
        abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hα₀,
        abs_of_nonneg (gauss1D_nonneg hβ0.le _), abs_of_nonneg (gauss1D_nonneg zero_le_one _)]
      have hlin : |ξ 0 + γ * ξ 1| ≤ |ξ 0| + |ξ 1| := by
        have hγ : |γ * ξ 1| ≤ |ξ 1| := by
          rw [abs_mul, abs_of_nonneg hγ0]; exact mul_le_of_le_one_left (abs_nonneg _) hγ1
        linarith [abs_add_le (ξ 0) (γ * ξ 1)]
      have hg01 : 0 ≤ gauss1D β (ξ 0) * gauss1D 1 (ξ 1) :=
        mul_nonneg (gauss1D_nonneg hβ0.le _) (gauss1D_nonneg zero_le_one _)
      calc Real.exp (-(4 * Real.pi ^ 2 * t * ξ 0 ^ 2)) *
            Real.exp (-(4 * Real.pi ^ 2 * t * ξ 1 ^ 2)) *
            Real.exp (-(4 * Real.pi ^ 2 * t * ξ 2 ^ 2)) *
            (α₀ * |ξ 0 + γ * ξ 1| * (gauss1D β (ξ 0) * gauss1D 1 (ξ 1) *
              |∑ m ∈ Finset.range r,
                (gauss1D β (ξ 2 - shellFreq m) - gauss1D β (ξ 2 + shellFreq m))|))
        _ ≤ Real.exp (-(4 * Real.pi ^ 2 * t * ξ 0 ^ 2)) *
            Real.exp (-(4 * Real.pi ^ 2 * t * ξ 1 ^ 2)) *
            Real.exp (-(4 * Real.pi ^ 2 * t * ξ 2 ^ 2)) *
            (α₀ * (|ξ 0| + |ξ 1|) * (gauss1D β (ξ 0) * gauss1D 1 (ξ 1) *
              ∑ m ∈ Finset.range r,
                (gauss1D β (ξ 2 - shellFreq m) + gauss1D β (ξ 2 + shellFreq m)))) := by
            gcongr; exact hsum_abs_diff (ξ 2)
        _ = α₀ * (F0 ξ + F1 ξ) := by
            simp only [F0, F1, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hI := integral_mono hint_lhs ((hF0_int.add hF1_int).const_mul α₀) hpt
    rw [integral_const_mul, show ∫ a, (F0 + F1) a = ∫ a, (F0 a + F1 a) from rfl,
      integral_add hF0_int hF1_int] at hI
    set S := ∑ m ∈ Finset.range r, shellFreq m * Real.exp (-(Real.pi ^ 2 * t * shellFreq m ^ 2))
    have hS_nn : 0 ≤ S :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (shellFreq_pos m).le (Real.exp_pos _).le
    have hI0 : Real.sqrt t * ∫ ξ, F0 ξ ≤ 16 := by
      rw [show ∫ ξ, F0 ξ = _ from integral_euclideanSpace_fin3_prod
        (fun x₀ ↦ |x₀| * Real.exp (-(4 * Real.pi ^ 2 * t * x₀ ^ 2)) * gauss1D β x₀)
        (fun x₁ ↦ Real.exp (-(4 * Real.pi ^ 2 * t * x₁ ^ 2)) * gauss1D 1 x₁)
        (fun x₂ ↦ ∑ m ∈ Finset.range r,
          (Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ - shellFreq m) +
            Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ + shellFreq m)))]
      set X1 := ∫ x₁ : ℝ, Real.exp (-(4 * Real.pi ^ 2 * t * x₁ ^ 2)) * gauss1D 1 x₁
      have h1 : (∫ x₀ : ℝ, |x₀| * Real.exp (-(4 * Real.pi ^ 2 * t * x₀ ^ 2)) * gauss1D β x₀) * X1 *
          (∫ x₂ : ℝ, ∑ m ∈ Finset.range r,
            (Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ - shellFreq m) +
              Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ + shellFreq m))) ≤
          2 * X1 * ((1 / 2) * S + 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hx0_abs_le hx1_nn) hx2_plain_sum
          (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦
            add_nonneg (mul_nonneg (Real.exp_pos _).le (gauss1D_nonneg hβ0.le _))
              (mul_nonneg (Real.exp_pos _).le (gauss1D_nonneg hβ0.le _)))
          (by positivity)
      calc Real.sqrt t * _
        _ ≤ Real.sqrt t * (2 * X1 * ((1 / 2) * S + 4)) :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg t)
        _ = X1 * (Real.sqrt t * S) + 8 * (Real.sqrt t * X1) := by ring
        _ ≤ 1 * (8 / 3) + 8 * 1 := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left hsqrt_x1 (by norm_num))
            exact mul_le_mul hx1_le hsqrt_sum (mul_nonneg (Real.sqrt_nonneg t) hS_nn) zero_le_one
        _ ≤ 16 := by norm_num
    have hI1 : Real.sqrt t * ∫ ξ, F1 ξ ≤ 16 := by
      rw [show ∫ ξ, F1 ξ = _ from integral_euclideanSpace_fin3_prod
        (fun x₀ ↦ Real.exp (-(4 * Real.pi ^ 2 * t * x₀ ^ 2)) * gauss1D β x₀)
        (fun x₁ ↦ |x₁| * Real.exp (-(4 * Real.pi ^ 2 * t * x₁ ^ 2)) * gauss1D 1 x₁)
        (fun x₂ ↦ ∑ m ∈ Finset.range r,
          (Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ - shellFreq m) +
            Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ + shellFreq m)))]
      set X1 := ∫ x₁ : ℝ, |x₁| * Real.exp (-(4 * Real.pi ^ 2 * t * x₁ ^ 2)) * gauss1D 1 x₁
      have h1 : (∫ x₀ : ℝ, Real.exp (-(4 * Real.pi ^ 2 * t * x₀ ^ 2)) * gauss1D β x₀) * X1 *
          (∫ x₂ : ℝ, ∑ m ∈ Finset.range r,
            (Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ - shellFreq m) +
              Real.exp (-(4 * Real.pi ^ 2 * t * x₂ ^ 2)) * gauss1D β (x₂ + shellFreq m))) ≤
          1 * X1 * ((1 / 2) * S + 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hx0_le hx1_abs_nn) hx2_plain_sum
          (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦
            add_nonneg (mul_nonneg (Real.exp_pos _).le (gauss1D_nonneg hβ0.le _))
              (mul_nonneg (Real.exp_pos _).le (gauss1D_nonneg hβ0.le _)))
          (by positivity)
      calc Real.sqrt t * _
        _ ≤ Real.sqrt t * (X1 * ((1 / 2) * S + 4)) := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg t)
        _ = (1 / 2) * X1 * (Real.sqrt t * S) + 4 * (Real.sqrt t * X1) := by ring
        _ ≤ (1 / 2) * 2 * (8 / 3) + 4 * 2 := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left hsqrt_abs_x1 (by norm_num))
            exact mul_le_mul (mul_le_mul_of_nonneg_left hx1_abs_le (by norm_num)) hsqrt_sum
              (mul_nonneg (Real.sqrt_nonneg t) hS_nn) (by norm_num)
        _ ≤ 16 := by norm_num
    calc Real.sqrt t * ∫ ξ : EuclideanSpace ℝ (Fin 3),
            ‖(Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) *
              inflationFreqSchwartz α₀ γ hβ0 r 2 ξ‖
      _ ≤ α₀ * ((Real.sqrt t * ∫ ξ, F0 ξ) + (Real.sqrt t * ∫ ξ, F1 ξ)) := by
          rw [← mul_add, mul_left_comm]
          exact mul_le_mul_of_nonneg_left hI (Real.sqrt_nonneg t)
      _ ≤ α₀ * (16 + 16) := mul_le_mul_of_nonneg_left (add_le_add hI0 hI1) hα₀
      _ = 32 * α₀ := by ring

end FubiniAndBesov

end MeasureTheory
